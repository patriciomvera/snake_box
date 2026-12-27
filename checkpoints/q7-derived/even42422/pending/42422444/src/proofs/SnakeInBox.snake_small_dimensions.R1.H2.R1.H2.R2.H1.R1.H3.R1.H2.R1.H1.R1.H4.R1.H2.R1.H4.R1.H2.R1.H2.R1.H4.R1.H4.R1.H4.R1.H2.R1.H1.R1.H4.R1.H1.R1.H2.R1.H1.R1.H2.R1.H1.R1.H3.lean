import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s22730 : Store4 := (node (node (node (node (node (node (lf 1335443) (lf 7600743184681767469072) (lf 1335443) (lf 1335443)) (node (lf 16711622809) (lf 891787497707978760) (lf 16711622809) (lf 16711622809)) (lf 14832853197) (lf 3408193)) (node (node (lf 810733705035423890) (lf 9298239960631389061144) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1515697) (lf 1654926) (lf 1515697) (lf 1515697)) (lf 136905372803241) (lf 3441021)) (node (node (lf 160531650773029) (lf 7379517376979811090472) (lf 160531650773029) (lf 160531650773029)) (node (lf 8707854109071898132676) (lf 738672804811276310) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9445818463007429755056) (lf 756694358199435294)) (node (node (lf 7583703087) (lf 9372081028500401651824) (lf 7583703087) (lf 7583703087)) (node (lf 14564368533) (lf 1044942872669356070) (lf 14564368533) (lf 14564368533)) (lf 1153061709118423230) (lf 1116991674574110772))) (node (node (node (lf 900812294652559497) (lf 7600959357463881646096) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 4094074909) (lf 9530605606) (lf 4094074909) (lf 4094074909)) (lf 6376054815) (lf 3391821)) (node (node (lf 963870386017198226) (lf 8855220867485170778140) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 117661570236615) (lf 108861181182002) (lf 117661570236615) (lf 117661570236615)) (lf 68727060930605) (lf 783715955024183312)) (node (node (lf 57727112241161) (lf 8855392010868080934952) (lf 57727112241161) (lf 57727112241161)) (node (lf 113813078204559) (lf 9224443976037650251798) (lf 113813078204559) (lf 113813078204559)) (lf 8523800631) (lf 783718705078321192)) (node (node (lf 16174686353) (lf 127551268519969) (lf 16174686353) (lf 16174686353)) (node (lf 14967038151) (lf 1071965570347876402) (lf 14967038151) (lf 14967038151)) (lf 3178761) (lf 927843788759089210))) (node (node (node (lf 927837191354318991) (lf 6641539518842936737816) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4228341815) (lf 16778363002) (lf 4228341815) (lf 4228341815)) (lf 1056863) (lf 3375457)) (node (node (lf 7969822190145161560200) (lf 8855401011470265925660) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 119310502125705) (lf 1071984264193359976) (lf 119310502125705) (lf 119310502125705)) (lf 62129856700463) (lf 756694357796782104)) (node (node (lf 1417261) (lf 9298059828740921819182) (lf 1417261) (lf 1417261)) (node (lf 7583965263) (lf 137452107808836) (lf 7583965263) (lf 7583965263)) (lf 140204713140443) (lf 819749701120606252)) (node (node (lf 34638307680295) (lf 1062927586512699400) (lf 34638307680295) (lf 34638307680295)) (lf 14564384981) (lf 3375389) (lf 927853684363739212))) (node (node (node (lf 7674638256168252850316) (lf 7379517368183718068248) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 17114325167) (lf 1071965572361470022) (lf 17114325167) (lf 17114325167)) (lf 15705358498) (lf 3482023)) (node (node (lf 122608365592719) (lf 7896017198347805163550) (lf 122608365592719) (lf 122608365592719)) (node (lf 128657491869899) (lf 882786895388786708) (lf 128657491869899) (lf 128657491869899)) (lf 111225898279995991730552880) (lf 734173611149213724)) (node (node (lf 1062952877965025420) (lf 9298086864632337252424) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14027399313) (lf 90167872634916) (lf 14027399313) (lf 14027399313)) (lf 16980599021) (lf 918829992434565166)) (node (node (lf 8120639543) (lf 909809597227909128) (lf 8120639543) (lf 8120639543)) (lf 16846151899) (lf 3211559) (lf 981902377450422358)))) (node (node (node (node (lf 40133852274697) (lf 7822122127965194256400) (lf 40133852274697) (lf 40133852274697)) (node (lf 8254873651) (lf 74774709846024) (lf 8254873651) (lf 8254873651)) (lf 16980353237) (lf 3522881)) (node (node (lf 1237015) (lf 7822131141761518780444) (lf 1237015) (lf 1237015)) (node (lf 178125984563269) (lf 90169483247652) (lf 178125984563269) (lf 178125984563269)) (lf 1117024664621465768) (lf 3359103)) (node (node (lf 94569275629730) (lf 9297978760649094119464) (lf 94569275629730) (lf 94569275629730)) (node (lf 8707854109071898083468) (lf 1044917583901671446) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16980582613) (lf 819744752982736926)) (node (node (lf 3288670225) (lf 90169349013537) (lf 3288670225) (lf 3288670225)) (node (lf 14564368581) (lf 13556957222) (lf 14564368581) (lf 14564368581)) (lf 1056893) (lf 900819991971561526))) (node (node (node (lf 112711552966797) (lf 9298059812248247402512) (lf 112711552966797) (lf 112711552966797)) (node (lf 8389107741) (lf 9530605686) (lf 8389107741) (lf 8389107741)) (lf 14967070935) (lf 3457359)) (node (node (lf 84628054252200188107210772) (lf 9297978754052024352796) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1646665) (lf 9530425394) (lf 1646665) (lf 1646665)) (lf 1639378441399271468) (lf 900809545336029200)) (node (node (lf 128104984289445) (lf 9298122875837170237480) (lf 128104984289445) (lf 128104984289445)) (node (lf 131406606491847) (lf 409638) (lf 131406606491847) (lf 131406606491847)) (lf 13872528070710259286072) (lf 900812295390167080)) (node (node (lf 1482805) (lf 76974941061128) (lf 1482805) (lf 1482805)) (node (lf 999917878962077846) (lf 130849803452466) (lf 999917878962077846) (lf 999917878962077846)) (lf 3440913) (lf 1080966176089964602))) (node (node (node (lf 1225023082331373585) (lf 9371657641756916432920) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 8523341879) (lf 1044925282899525668) (lf 8523341879) (lf 8523341879)) (lf 663585) (lf 3490145)) (node (node (lf 10478164998020239958036) (lf 9372026939125384740892) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 128107132035209) (lf 137448483930230) (lf 128107132035209) (lf 128107132035209)) (lf 140203907735759) (lf 819744752580083736)) (node (node (lf 7315234853) (lf 9298113871936450363438) (lf 7315234853) (lf 7315234853)) (node (lf 5436448785) (lf 1654902) (lf 5436448785) (lf 5436448785)) (lf 138004481663163) (lf 927836092177694764)) (node (node (lf 65424633258007) (lf 6051198663690790535176) (lf 65424633258007) (lf 65424633258007)) (lf 14564368585) (lf 3490077) (lf 1117004868713644108))) (node (node (node (lf 1220755) (lf 9297978751853001097240) (lf 1220755) (lf 1220755)) (node (lf 466993) (lf 129751768285292) (lf 466993) (lf 466993)) (lf 130857454854342) (lf 3375481)) (node (node (lf 999903581619609742) (lf 7896107270340352737310) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 114912724082885) (lf 882786895388885012) (lf 114912724082885) (lf 114912724082885)) (lf 132507192107185) (lf 810737553593761820)) (node (node (lf 7449468967) (lf 8855401035659521736776) (lf 7449468967) (lf 7449468967)) (node (lf 14698602643) (lf 8560172045895129923620) (lf 14698602643) (lf 14698602643)) (lf 16980484285) (lf 1080959579020197934)) (node (node (lf 3825541145) (lf 108860778528776) (lf 3825541145) (lf 3825541145)) (lf 1810525) (lf 3424553) (lf 1144031964036055126)))) (node (node (node (node (lf 92919001391241) (lf 7379409277394614468624) (lf 92919001391241) (lf 92919001391241)) (node (lf 16778756283) (lf 74774709944328) (lf 16778756283) (lf 16778756283)) (lf 16980353181) (lf 3162439)) (node (node (lf 47832447049751) (lf 7600815248872875294748) (lf 47832447049751) (lf 47832447049751)) (node (lf 14228717765) (lf 1071946880798015524) (lf 14228717765) (lf 14228717765)) (lf 16040960235) (lf 3473791)) (node (node (lf 1324087980348211239) (lf 8855337967672552390696) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 12322920488879407095878) (lf 82471291338774) (lf 12322920488879407095878) (lf 12322920488879407095878)) (lf 16913465556) (lf 927831144039825438)) (node (node (lf 11879702697) (lf 1318962) (lf 11879702697) (lf 11879702697)) (node (lf 14295802005) (lf 130849803452454) (lf 14295802005) (lf 14295802005)) (lf 2105597) (lf 963870386754863158))) (node (node (node (lf 112161730035853) (lf 9298122862643030704144) (lf 112161730035853) (lf 112161730035853)) (node (lf 16980091067) (lf 1062930885316018196) (lf 16980091067) (lf 16980091067)) (lf 14967038159) (lf 3424597)) (node (node (lf 119307280507029) (lf 7822338307344378200092) (lf 119307280507029) (lf 119307280507029)) (node (lf 57729259986953) (lf 107761669947460) (lf 57729259986953) (lf 57729259986953)) (lf 139104127393965) (lf 963859940119330832)) (node (node (lf 128105521160329) (lf 9372080988917983051816) (lf 128105521160329) (lf 128105521160329)) (node (lf 8781650092566125297862) (lf 13153894450) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16712016057) (lf 963862690173468712)) (node (node (lf 12416622757) (lf 1062926487001071624) (lf 12416622757) (lf 12416622757)) (node (lf 8120901719) (lf 1044943973120802886) (lf 8120901719) (lf 8120901719)) (lf 3277079) (lf 918844286085726280))) (node (node (node (lf 97316511015053) (lf 8855193843688383250456) (lf 97316511015053) (lf 97316511015053)) (node (lf 12819325111) (lf 9395650598) (lf 12819325111) (lf 12819325111)) (lf 1827025) (lf 3211625)) (node (node (lf 990895282853224596) (lf 7379454321087469649950) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 8560226109437932765320) (lf 8559964871516177481748) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 140203773255855) (lf 927831143637172248)) (node (node (lf 130304007577741) (lf 7896026217641687826484) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448525) (lf 137454792163436) (lf 14027448525) (lf 14027448525)) (lf 1135045110511911098) (lf 1080958479508570156)) (node (node (lf 12752191671) (lf 7305577260705321746440) (lf 12752191671) (lf 12752191671)) (lf 14564270233) (lf 3473695) (lf 1117005968225271886))) (node (node (node (lf 46731190542357) (lf 8855337958876459368472) (lf 46731190542357) (lf 46731190542357)) (node (lf 96718788214909369626001440) (lf 10067492886) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 62129453998121) (lf 3473785)) (node (node (lf 270361) (lf 8855392005370522796062) (lf 270361) (lf 270361)) (node (lf 130305886871749) (lf 8781532965983954173972) (lf 130305886871749) (lf 130305886871749)) (lf 132507057856721) (lf 918823944650850332)) (node (node (lf 104465417232526) (lf 7896161339924160348238) (lf 104465417232526) (lf 104465417232526)) (node (lf 14631469202) (lf 8707908128071660404772) (lf 14631469202) (lf 14631469202)) (lf 115457138711704186634616894) (lf 819754099167117364)) (node (node (lf 12416639145) (lf 738665109035188232) (lf 12416639145) (lf 12416639145)) (lf 6241869853) (lf 3522863) (lf 1135039058432458864)))) (node (node (node (node (lf 92369178460297) (lf 7822203192758487072784) (lf 92369178460297) (lf 92369178460297)) (node (lf 4094124077) (lf 8781695088973470040072) (lf 4094124077) (lf 4094124077)) (lf 8523604059) (lf 3424585)) (node (node (lf 118209782161559) (lf 9371702679952213475356) (lf 118209782161559) (lf 118209782161559)) (node (lf 179225630408775) (lf 108861181181990) (lf 179225630408775) (lf 179225630408775)) (lf 16040943819) (lf 734172510832263184)) (node (node (lf 1384489) (lf 8855364989270316662824) (lf 1384489) (lf 1384489)) (node (lf 114912858267791) (lf 111060741701654) (lf 114912858267791) (lf 114912858267791)) (lf 8121147447) (lf 1116982328389730334)) (node (node (lf 11879686289) (lf 17247944754) (lf 11879686289) (lf 11879686289)) (node (lf 12618104422856315822102) (lf 107760058925106) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 3449251) (lf 1135007172595253302))) (node (node (node (lf 113811198828687) (lf 7822122132363240767512) (lf 113811198828687) (lf 113811198828687)) (node (lf 12684992669) (lf 1146930) (lf 12684992669) (lf 12684992669)) (lf 14966972575) (lf 3359063)) (node (node (lf 101715094446217) (lf 8855364982673246896156) (lf 101715094446217) (lf 101715094446217)) (node (lf 119310502125765) (lf 129755929231468) (lf 119310502125765) (lf 119310502125765)) (lf 1135037413930401964) (lf 1134996725959720976)) (node (node (lf 1044936279962452104) (lf 7379517380278345973806) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8781650092016033906830) (lf 15838576690) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 69827377979483) (lf 1134999476013858856)) (node (node (lf 12148056213) (lf 78074452688904) (lf 12148056213) (lf 12148056213)) (node (lf 5973385241) (lf 1126030756914577518) (lf 5973385241) (lf 5973385241)) (lf 3424537) (lf 1080973872671359048))) (node (node (node (lf 114910844559503) (lf 8855220865286147522584) (lf 114910844559503) (lf 114910844559503)) (node (lf 12819292335) (lf 129751768203314) (lf 12819292335) (lf 12819292335)) (lf 9445732885817342951584) (lf 3375473)) (node (node (lf 1288081174635479071) (lf 8855193846986918133790) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 120410416455883) (lf 7231862348601457147924) (lf 120410416455883) (lf 120410416455883)) (lf 9372022478413690945710) (lf 1080953530968047640)) (node (node (lf 130304812884109) (lf 8855392018564662329398) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027432137) (lf 90163309232164) (lf 14027432137) (lf 14027432137)) (lf 14020102025499227553852) (lf 810743601377476654)) (node (node (lf 1515577) (lf 675614713446580232) (lf 1515577) (lf 1515577)) (lf 14832853195) (lf 3195173) (lf 1080980469741125716))) (node (node (node (lf 99516339658901) (lf 7896161310237346398232) (lf 99516339658901) (lf 99516339658901)) (node (lf 2105535) (lf 1071939184216621078) (lf 2105535) (lf 2105535)) (lf 136905372803303) (lf 3219847)) (node (node (lf 1319065) (lf 7379481348182792060968) (lf 1319065) (lf 1319065)) (node (lf 130305886871693) (lf 10066640918) (lf 130305886871693) (lf 130305886871693)) (lf 9445818464107210014928) (lf 981874339434151964)) (node (node (lf 1450033) (lf 9371909876321398472788) (lf 1450033) (lf 1450033)) (node (lf 1531274456747122708) (lf 107756703334438) (lf 1531274456747122708) (lf 1531274456747122708)) (lf 140204578824383) (lf 954862087988478004)) (node (node (lf 12416622745) (lf 8781388844198808289288) (lf 12416622745) (lf 12416622745)) (lf 8389369933) (lf 3522871) (lf 5756068777307456864272))))) (node (node (node (node (node (lf 1327250) (lf 7822104113566684741648) (lf 1327250) (lf 1327250)) (node (lf 9150418326558640242840) (lf 111059801522184) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 16980353243) (lf 3440961)) (node (node (lf 954848893111279762) (lf 9372062965723380514840) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 9445588753034933305504) (lf 15973073006) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 132506789159081) (lf 3473789)) (node (node (lf 160532187643941) (lf 7822239234749645635624) (lf 160532187643941) (lf 160532187643941)) (node (lf 8117504253868195217548) (lf 8560027923010472411158) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1007735) (lf 774708756708950046)) (node (node (lf 3288703017) (lf 76974941806600) (lf 3288703017) (lf 3288703017)) (node (lf 1810645) (lf 107760058925094) (lf 1810645) (lf 1810645)) (lf 9445881521099197104318) (lf 1135006073083625524))) (node (node (node (lf 95118293082253) (lf 7822320286348798918672) (lf 95118293082253) (lf 95118293082253)) (node (lf 8389107765) (lf 9530605618) (lf 8389107765) (lf 8389107765)) (lf 8523604047) (lf 3440973)) (node (node (lf 963870386419859607) (lf 9297942725255005323292) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 126457663258823) (lf 13557153842) (lf 126457663258823) (lf 126457663258823)) (lf 62129722466349) (lf 810737552788455440)) (node (node (lf 26940786647049) (lf 9298113868637915480104) (lf 26940786647049) (lf 26940786647049)) (node (lf 131406606491851) (lf 1125982378402955286) (lf 131406606491851) (lf 131406606491851)) (lf 7986667575) (lf 810740302842593320)) (node (node (lf 32439284441139) (lf 141304022384758) (lf 32439284441139) (lf 32439284441139)) (node (lf 14967038103) (lf 1071984262045827122) (lf 14967038103) (lf 14967038103)) (lf 3293449) (lf 954865386523361338))) (node (node (node (lf 113261375897743) (lf 7379409281792660979736) (lf 113261375897743) (lf 113261375897743)) (node (lf 4228341791) (lf 90169349128228) (lf 4228341791) (lf 4228341791)) (lf 778273) (lf 3408225)) (node (node (lf 1286173) (lf 9298122869240100470812) (lf 1286173) (lf 1286173)) (node (lf 128106595147913) (lf 127552879247464) (lf 128106595147913) (lf 128106595147913)) (lf 69826438094895) (lf 774708756306296856)) (node (node (lf 3288703013) (lf 9298086850338686091310) (lf 3288703013) (lf 3288703013)) (node (lf 5436465169) (lf 127556637229126) (lf 5436465169) (lf 5436465169)) (lf 140204713140411) (lf 837764099630121004)) (node (node (lf 65425170161715) (lf 1071934785767456776) (lf 65425170161715) (lf 65425170161715)) (lf 14564384969) (lf 3391773) (lf 963882481382768716))) (node (node (node (lf 7674638256168252850312) (lf 7600878297068635340824) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 17114325151) (lf 129755929215084) (lf 17114325151) (lf 17114325151)) (lf 16040927463) (lf 3506545)) (node (node (lf 855771900802154638) (lf 7379517371482252951582) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1679437) (lf 1044916484390043668) (lf 1679437) (lf 1679437)) (lf 111225898279994892218925104) (lf 756694358065217564)) (node (node (lf 1062952877763625100) (lf 7896161336625625464904) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16174948497) (lf 891802890870865956) (lf 16174948497) (lf 16174948497)) (lf 16980598973) (lf 927837191689322542)) (node (node (lf 3825639465) (lf 8559964864919107715080) (lf 3825639465) (lf 3825639465)) (lf 138003676356811) (lf 3260711) (lf 1080981569252753494)))) (node (node (node (node (lf 40134926016521) (lf 8855139796094808195088) (lf 40134926016521) (lf 40134926016521)) (node (lf 11585104751533025091634) (lf 882780298319118344) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 14832803997) (lf 3547567)) (node (node (lf 30238650343447) (lf 7895918118056491204636) (lf 30238650343447) (lf 30238650343447)) (node (lf 178126521434181) (lf 111061681422372) (lf 178126521434181) (lf 178126521434181)) (lf 1080992019110232232) (lf 3383707)) (node (node (lf 98967322140834) (lf 9371765736944066543656) (lf 98967322140834) (lf 98967322140834)) (node (lf 1695823) (lf 82471291240470) (lf 1695823) (lf 1695823)) (lf 16980582581) (lf 837759151492251678)) (node (node (lf 7583703081) (lf 129751768203297) (lf 7583703081) (lf 7583703081)) (node (lf 14564368533) (lf 1062977062656868390) (lf 14564368533) (lf 14564368533)) (lf 1056889) (lf 918834390481076278))) (node (node (node (lf 94568470151309) (lf 9298086833846011674640) (lf 94568470151309) (lf 94568470151309)) (node (lf 12685107381) (lf 738671712144752660) (lf 12685107381) (lf 12685107381)) (lf 14967070927) (lf 3539279)) (node (node (lf 84628054252200188107210760) (lf 7896107269240841109532) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 48933166964805) (lf 137448483930162) (lf 48933166964805) (lf 48933166964805)) (lf 139104396091597) (lf 918823943845543952)) (node (node (lf 101716168319113) (lf 9371909852132142661672) (lf 101716168319113) (lf 101716168319113)) (node (lf 122609439662223) (lf 15972810790) (lf 122609439662223) (lf 122609439662223)) (lf 113643749955258445145505848) (lf 918826693899681832)) (node (node (lf 33538661834789) (lf 76974941159432) (lf 33538661834789) (lf 33538661834789)) (node (lf 1777753) (lf 1126030756914511922) (lf 1777753) (lf 1777753)) (lf 3457297) (lf 1116994973108994106))) (node (node (node (lf 10035389090458612408328) (lf 6715371531134182948888) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 4228243487) (lf 1062939681409040420) (lf 4228243487) (lf 4228243487)) (lf 106390194915959185433296928) (lf 3514795)) (node (node (lf 103914386137229) (lf 9372080982320913285148) (lf 103914386137229) (lf 103914386137229)) (node (lf 128107668906121) (lf 675621310516346900) (lf 128107668906121) (lf 128107668906121)) (lf 140203907735727) (lf 837759151089598488)) (node (node (lf 7315365933) (lf 9298122879135705120814) (lf 7315365933) (lf 7315365933)) (node (lf 7583965257) (lf 16778870906) (lf 7583965257) (lf 7583965257)) (lf 1144052860663447770) (lf 954857689941966892)) (node (node (lf 65424633159703) (lf 666607514191822856) (lf 65424633159703) (lf 65424633159703)) (lf 16711885013) (lf 3359007) (lf 1135019267223158860))) (node (node (node (lf 1237139) (lf 9371765728147973521432) (lf 1237139) (lf 1237139)) (node (lf 1056825) (lf 130851279913070) (lf 1056825) (lf 1056825)) (lf 1908841) (lf 3408249)) (node (node (lf 8191210140627843072142) (lf 8855337962174994251806) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 130306155323595) (lf 1071938082557018132) (lf 130306155323595) (lf 130306155323595)) (lf 132507192074449) (lf 819744752848519196)) (node (node (lf 11142328850567662002214) (lf 9298122893429356281928) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14631485652) (lf 882795694837497892) (lf 14631485652) (lf 14631485652)) (lf 9445872513899808129212) (lf 1116988376039227438)) (node (node (lf 8120639529) (lf 127552476479496) (lf 8120639529) (lf 8120639529)) (lf 6241869909) (lf 3522857) (lf 1080983768276009050)))) (node (node (node (node (lf 110511187435657) (lf 7600815242275805528080) (lf 110511187435657) (lf 110511187435657)) (node (lf 16778772667) (lf 8560172030501967134728) (lf 16778772667) (lf 16778772667)) (lf 9298154428528259072156) (lf 3211591)) (node (node (lf 1252047979033116695) (lf 7822176177757792567324) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 14228750533) (lf 90169483903012) (lf 14228750533) (lf 14228750533)) (lf 16846266603) (lf 3506559)) (node (node (lf 161631296618535) (lf 9298059825442386935848) (lf 161631296618535) (lf 161631296618535)) (node (lf 131405666967755) (lf 7305793441184017317910) (lf 131405666967755) (lf 131405666967755)) (lf 16913465524) (lf 954852741804097566)) (node (node (lf 11879702673) (lf 1319030) (lf 11879702673) (lf 11879702673)) (node (lf 1761367) (lf 137447141720102) (lf 1761367) (lf 1761367)) (lf 2105593) (lf 981884785264377910))) (node (node (node (lf 96217938927759) (lf 9298239956233342550032) (lf 96217938927759) (lf 96217938927759)) (node (lf 12685058221) (lf 1071938084570775572) (lf 12685058221) (lf 12685058221)) (lf 17114587351) (lf 3473749)) (node (node (lf 101715094462601) (lf 9298077833243826683932) (lf 101715094462601) (lf 101715094462601)) (node (lf 57729259970569) (lf 1044943974731415622) (lf 57729259970569) (lf 57729259970569)) (lf 1135039063399416012) (lf 981874338628845584)) (node (node (lf 828759099802157192) (lf 6862999537914772619308) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 8191291231262545068174) (lf 13288128562) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16711884985) (lf 981877088682983464)) (node (node (lf 12416622741) (lf 76974941716488) (lf 12416622741) (lf 12416622741)) (node (lf 5973401625) (lf 1071965570885075014) (lf 5973401625) (lf 5973401625)) (lf 3326231) (lf 927851485340483656))) (node (node (node (lf 114908697059469) (lf 9297915701458217795608) (lf 114908697059469) (lf 114908697059469)) (node (lf 12819325103) (lf 127552744914982) (lf 12819325103) (lf 12819325103)) (lf 1810649) (lf 3309929)) (node (node (lf 990895282853224588) (lf 7600815249972386922526) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8560262138234951729288) (lf 675621315885056020) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 9372026984762366017742) (lf 954852741401444376)) (node (node (lf 103915460010125) (lf 7896107283534492270646) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448521) (lf 15972876398) (lf 14027448521) (lf 14027448521)) (lf 1144052309766652090) (lf 1116987276527599660)) (node (node (lf 104465954168982) (lf 8559955857719852957704) (lf 104465954168982) (lf 104465954168982)) (lf 16711884953) (lf 3490079) (lf 1135020366734786638))) (node (node (node (lf 46732801155093) (lf 9298059816646293913624) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564861) (lf 82472901853206) (lf 1564861) (lf 1564861)) (lf 66527500509225) (lf 3506553)) (node (node (lf 270353) (lf 9298122870339612098590) (lf 270353) (lf 270353)) (node (lf 112713566560397) (lf 8781541973183208931348) (lf 112713566560397) (lf 112713566560397)) (lf 132507057856689) (lf 927831143905607708)) (node (node (lf 130854635831471) (lf 8855392031758801862734) (lf 130854635831471) (lf 130854635831471)) (node (lf 14631485586) (lf 8781695104366632828964) (lf 14631485586) (lf 14631485586)) (lf 115457138711704186097745982) (lf 837768497676632116)) (node (node (lf 12416639129) (lf 7231862342004387381256) (lf 12416639129) (lf 12416639129)) (lf 6241820749) (lf 3391797) (lf 1144046257687216240)))) (node (node (node (node (lf 109961364504713) (lf 8855220860888101011472) (lf 109961364504713) (lf 109961364504713)) (node (lf 4094124061) (lf 1044909888260341768) (lf 4094124061) (lf 4094124061)) (lf 6376087583) (lf 3457353)) (node (node (lf 118209782210711) (lf 7895981168451274506268) (lf 118209782210711) (lf 118209782210711)) (node (lf 179226167279687) (lf 13557153830) (lf 179226167279687) (lf 179226167279687)) (lf 16846250187) (lf 734173610343907344)) (node (node (lf 26940786663461) (lf 9298086847040151207976) (lf 26940786663461) (lf 26940786663461)) (node (lf 131405666967695) (lf 1044917584841736214) (lf 131405666967695) (lf 131405666967695)) (lf 69827109511255) (lf 1134996726899245086)) (node (node (lf 16174686381) (lf 141304022384690) (lf 16174686381) (lf 16174686381)) (node (lf 14564384967) (lf 111063962533938) (lf 14564384967) (lf 14564384967)) (lf 3482023) (lf 1144014371850010678))) (node (node (node (lf 95668115996815) (lf 7895909108658213191704) (lf 95668115996815) (lf 95668115996815)) (node (lf 16980091053) (lf 13154484292) (lf 16980091053) (lf 16980091053)) (lf 17114587295) (lf 3424599)) (node (node (lf 6789122479188201341064) (lf 7896161312436369653788) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 128107132035271) (lf 130855440859246) (lf 128107132035271) (lf 128107132035271)) (lf 1957999) (lf 1144003925214478352)) (node (node (lf 1044936280432255112) (lf 7822239238048180518958) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1712209) (lf 15972810802) (lf 1712209) (lf 1712209)) (lf 69827377979451) (lf 1144006675268616232)) (node (node (lf 846777897163456660) (lf 78074452787208) (lf 846777897163456660) (lf 846777897163456660)) (lf 8120901705) (lf 3473689) (lf 1117002669690388552))) (node (node (node (lf 114908697043081) (lf 9297942723055982067736) (lf 114908697043081) (lf 114908697043081)) (node (lf 12819292319) (lf 1062957273595084868) (lf 12819292319) (lf 12819292319)) (lf 1925351) (lf 3408241)) (node (node (lf 10551960982613844549654) (lf 9297915704756752678942) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 119860593524939) (lf 8560027921910960783380) (lf 119860593524939) (lf 119860593524939)) (lf 1974385) (lf 1116982327987077144)) (node (node (lf 846773498580074636) (lf 9298113876334496874550) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16174948557) (lf 882795691481808932) (lf 16174948557) (lf 16174948557)) (lf 14020102025499227422780) (lf 819750800632234030)) (node (node (lf 3825655861) (lf 675614714251886600) (lf 3825655861) (lf 3825655861)) (lf 16846135515) (lf 3227941) (lf 1117009266760155220))) (node (node (node (lf 117108525703317) (lf 8855401009271242670104) (lf 117108525703317) (lf 117108525703317)) (node (lf 1548473) (lf 82472902508566) (lf 1548473) (lf 1548473)) (lf 136904835915977) (lf 3375485)) (node (node (lf 1319057) (lf 7822203205952626606120) (lf 1319057) (lf 1319057)) (node (lf 130306155323533) (lf 10066739222) (lf 130306155323533) (lf 130306155323533)) (lf 9445818464107210014896) (lf 1080953531236483100)) (node (node (lf 3288719405) (lf 9298239993616737894484) (lf 3288719405) (lf 3288719405)) (node (lf 12544200349672429617172) (lf 108856349179942) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 140204578693311) (lf 963869287243235380)) (node (node (lf 16711622837) (lf 738665113598590984) (lf 16711622837) (lf 16711622837)) (lf 6241755165) (lf 3391803) (lf 6420151563962208682000))))) (node (node (node (node (node (lf 1122313) (lf 7895891089861657165840) (lf 1122313) (lf 1122313)) (node (lf 1531963) (lf 1044909887320277000) (lf 1531963) (lf 1531963)) (lf 14832853149) (lf 3473729)) (node (node (lf 954862087250813074) (lf 9372080980121890029592) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1613893) (lf 1163382) (lf 1613893) (lf 1613893)) (lf 136904835670185) (lf 3506557)) (node (node (lf 160532187676709) (lf 7896026211044618059816) (lf 160532187676709) (lf 160532187676709)) (node (lf 8707800064226900869260) (lf 738672810179985430) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 974899) (lf 783715955963707422)) (node (node (lf 3288702993) (lf 74775448043528) (lf 3288702993) (lf 3288702993)) (node (lf 1745093) (lf 1071965570347876390) (lf 1745093) (lf 1745093)) (lf 1153061708313116862) (lf 1144013272338382900))) (node (node (node (lf 112710479126669) (lf 7896107262643771342864) (lf 112710479126669) (lf 112710479126669)) (node (lf 4094009373) (lf 129751902683244) (lf 4094009373) (lf 4094009373)) (lf 6375989279) (lf 3457357)) (node (node (lf 963870386419851410) (lf 7896026204447548293148) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 126458200129735) (lf 127552879132722) (lf 126458200129735) (lf 126458200129735)) (lf 68726792233005) (lf 819744752043212816)) (node (node (lf 57727112224777) (lf 9371900844932887904296) (lf 57727112224777) (lf 57727112224777)) (node (lf 122609439694991) (lf 11006263332) (lf 122609439694991) (lf 122609439694991)) (lf 69826975031351) (lf 819747502097350696)) (node (node (lf 3691421747) (lf 666609719791747080) (lf 3691421747) (lf 3691421747)) (node (lf 14430036119) (lf 127551268519986) (lf 14430036119) (lf 14430036119)) (lf 3375377) (lf 963872585778118714))) (node (node (node (lf 1187857) (lf 7600770210677578252312) (lf 1187857) (lf 1187857)) (node (lf 4228309039) (lf 891802895568650276) (lf 4228309039) (lf 4228309039)) (lf 761945) (lf 3440993)) (node (node (lf 10478164998020239958036) (lf 9371909845535072895004) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 128107668906181) (lf 1071986463216615532) (lf 128107668906181) (lf 128107668906181)) (lf 140203907735783) (lf 783715955561054232)) (node (node (lf 7315267629) (lf 7896161322331974303790) (lf 7315267629) (lf 7315267629)) (node (lf 5436448841) (lf 13288521798) (lf 5436448841) (lf 5436448841)) (lf 139105067032763) (lf 900814494413422636)) (node (node (lf 30239992635415) (lf 78074453344264) (lf 30239992635415) (lf 30239992635415)) (lf 16711885015) (lf 3440925) (lf 981896879892283468))) (node (node (node (lf 7674638256168252833928) (lf 7896026202248525037592) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9371806279240076607646) (lf 127552745029736) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 15638257863) (lf 3539313)) (node (node (lf 999887088878010510) (lf 7600878300367170224158) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 12249124504285802504260) (lf 1071938082556919828) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 132507192107241) (lf 774708756574732316)) (node (node (lf 1433647) (lf 8855392028460266979400) (lf 1433647) (lf 1433647)) (node (lf 8855378520966094717072) (lf 1044925280483164196) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 139105067180221) (lf 954858789453594670)) (node (node (lf 3825639449) (lf 675614718815289352) (lf 3825639449) (lf 3825639449)) (lf 16846119115) (lf 3309863) (lf 1117010366271782998)))) (node (node (node (node (lf 40134926082057) (lf 9297861653864642740240) (lf 40134926082057) (lf 40134926082057)) (node (lf 12752224443) (lf 891787497708077064) (lf 12752224443) (lf 12752224443)) (lf 16980353229) (lf 3178821)) (node (node (lf 47830836387863) (lf 8855148809891132719132) (lf 47830836387863) (lf 47830836387863)) (node (lf 117111747322053) (lf 1044925283033743396) (lf 117111747322053) (lf 117111747322053)) (lf 1117020816129196200) (lf 3408255)) (node (node (lf 98967590576290) (lf 7600959370658021179432) (lf 98967590576290) (lf 98967590576290)) (node (lf 1504253957957607494) (lf 1125982378402299926) (lf 1504253957957607494) (lf 1504253957957607494)) (lf 16711852213) (lf 900809546275553310)) (node (node (lf 7583703057) (lf 82471291199510) (lf 7583703057) (lf 7583703057)) (node (lf 14832804037) (lf 1071984262045827110) (lf 14832804037) (lf 14832804037)) (lf 1056881) (lf 927841589735833654))) (node (node (node (lf 112160656195725) (lf 8855391997673941401616) (lf 112160656195725) (lf 112160656195725)) (node (lf 12685107373) (lf 81373256106004) (lf 12685107373) (lf 12685107373)) (lf 17114587355) (lf 3375445)) (node (node (lf 84628054252200188107194376) (lf 8855337961075482624028) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 57729259987013) (lf 1044942875219787844) (lf 57729259987013) (lf 57729259987013)) (lf 139104396091565) (lf 927831143100301328)) (node (node (lf 128105521160357) (lf 9298239969427482083368) (lf 128105521160357) (lf 128105521160357)) (node (lf 131405532684431) (lf 966694) (lf 131405532684431) (lf 131405532684431)) (lf 13872528070709319761976) (lf 927833893154439208)) (node (node (lf 29140480991253) (lf 111060070760456) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973401685) (lf 1071964471373447236) (lf 5973401685) (lf 5973401685)) (lf 3490065) (lf 1135009371618508858))) (node (node (node (lf 10035389090458612408328) (lf 7822176175558769311768) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 8523341871) (lf 1071946880663797796) (lf 8523341871) (lf 8523341871)) (lf 1827037) (lf 3539297)) (node (node (lf 121506572181645) (lf 6420223629252828135454) (lf 121506572181645) (lf 121506572181645)) (node (lf 8560262142083443769540) (lf 675621311321653268) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 132507191861423) (lf 900809545872900120)) (node (node (lf 97318390243469) (lf 9298239972726016966702) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416017) (lf 15570223208) (lf 5436416017) (lf 5436416017)) (lf 1144052860663447738) (lf 963864889196724268)) (node (node (lf 93696104730989123407757334) (lf 666607514997129224) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 14564368537) (lf 3408159) (lf 1144026466477916236))) (node (node (node (lf 1220629) (lf 7822320290746845429784) (lf 1220629) (lf 1220629)) (node (lf 401441) (lf 81373390323732) (lf 401441) (lf 401441)) (lf 66528037642313) (lf 3424633)) (node (node (lf 270367) (lf 9298059819944828796958) (lf 270367) (lf 270367)) (node (lf 114912724082829) (lf 7305793440084505690132) (lf 114912724082829) (lf 114912724082829)) (lf 132507192074417) (lf 837759151358033948)) (node (node (lf 131403519221903) (lf 9298239987019668127816) (lf 131403519221903) (lf 131403519221903)) (node (lf 119861130461330) (lf 8560181053094384680996) (lf 119861130461330) (lf 119861130461330)) (lf 2089087) (lf 1135002774548742190)) (node (node (lf 8120639513) (lf 137448081276936) (lf 8120639513) (lf 8120639513)) (lf 6241869901) (lf 3195179) (lf 1135026963804553306)))) (node (node (node (node (lf 110512261177481) (lf 8855193839290336739344) (lf 110512261177481) (lf 110512261177481)) (node (lf 1548349) (lf 8560181037701221892104) (lf 1548349) (lf 1548349)) (lf 1826911) (lf 3293511)) (node (node (lf 100615985504407) (lf 7895963154052764991516) (lf 100615985504407) (lf 100615985504407)) (node (lf 1630279) (lf 9529868326) (lf 1630279) (lf 1630279)) (lf 15906726091) (lf 3539327)) (node (node (lf 161631833489447) (lf 7822347321140702724136) (lf 161631833489447) (lf 161631833489447)) (node (lf 114912858300559) (lf 882787998256103446) (lf 114912858300559) (lf 114912858300559)) (lf 16644735156) (lf 963859941058854942)) (node (node (lf 16174686383) (lf 17248632882) (lf 16174686383) (lf 16174686383)) (node (lf 65426780905495) (lf 891820483057057842) (lf 65426780905495) (lf 65426780905495)) (lf 2105585) (lf 1080963977066709046))) (node (node (node (lf 113810124972175) (lf 5829873772398985314328) (lf 113810124972175) (lf 113810124972175)) (node (lf 12685058205) (lf 1044917586318131222) (lf 12685058205) (lf 12685058205)) (lf 14967038111) (lf 3490133)) (node (node (lf 119307280507017) (lf 7822347314543632957468) (lf 119307280507017) (lf 119307280507017)) (node (lf 99135164195684672269221896) (lf 1071965572495687750) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1135039063399415980) (lf 1080953530431176720)) (node (node (lf 1044936280432255140) (lf 7896161321232462676012) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 8781587041621250719886) (lf 1654834) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1153058409375531192) (lf 1080956280485314600)) (node (node (lf 12685058213) (lf 675618018558132232) (lf 12685058213) (lf 12685058213)) (node (lf 5973385289) (lf 130855440662638) (lf 5973385289) (lf 5973385289)) (lf 3375385) (lf 963880282359513160))) (node (node (node (lf 97316511015049) (lf 7895981166252251250712) (lf 97316511015049) (lf 97316511015049)) (node (lf 12819325087) (lf 129751768203302) (lf 12819325087) (lf 12819325087)) (lf 1810641) (lf 3244397)) (node (node (lf 8117414157133615890572) (lf 7822176178857304195102) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8560262142083443769480) (lf 130851816718356) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 9372026984762366017710) (lf 963859940656201752)) (node (node (lf 130304812884133) (lf 9298086854736732602422) (lf 130304812884133) (lf 130304812884133)) (node (lf 16174948559) (lf 137454926381166) (lf 16174948559) (lf 16174948559)) (lf 2072701) (lf 1135001675037114412)) (node (node (lf 12349530262) (lf 666607519560531976) (lf 12349530262) (lf 12349530262)) (lf 1794139) (lf 3522847) (lf 1144027565989544014))) (node (node (node (lf 46732801187861) (lf 7896134288639582126104) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564857) (lf 82472901951510) (lf 1564857) (lf 1564857)) (lf 1621357445551554600) (lf 3539321)) (node (node (lf 1319071) (lf 9298239963929923944478) (lf 1319071) (lf 1319071)) (node (lf 130306960629963) (lf 8781695095570539806740) (lf 130306960629963) (lf 130306960629963)) (lf 132507057660081) (lf 954852741669879836)) (node (node (lf 130853696299150) (lf 9298239990318203011150) (lf 130853696299150) (lf 130853696299150)) (node (lf 1744981) (lf 1044925281423130660) (lf 1744981) (lf 1744981)) (lf 115457138711701987074490430) (lf 900818892459933748)) (node (node (lf 16711622839) (lf 7305649318299359805448) (lf 16711622839) (lf 16711622839)) (lf 8389369941) (lf 3424565) (lf 1144050655733727352)))) (node (node (node (node (lf 109962438246537) (lf 9297942718657935556624) (lf 109962438246537) (lf 109962438246537)) (node (lf 8389107771) (lf 82472902688790) (lf 8389107771) (lf 8389107771)) (lf 6376054863) (lf 3490121)) (node (node (lf 819742003801809042) (lf 7822203199355556839452) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 179226167328839) (lf 127552879132710) (lf 179226167328839) (lf 179226167328839)) (lf 1941613) (lf 756694357259911184)) (node (node (lf 22542605918217) (lf 9371873823335123632168) (lf 22542605918217) (lf 22542605918217)) (node (lf 122609439695047) (lf 1062931983351250966) (lf 122609439695047) (lf 122609439695047)) (lf 69827109511223) (lf 1144003926154002462)) (node (node (lf 11879653521) (lf 107760058925089) (lf 11879653521) (lf 11879653521)) (node (lf 14564384919) (lf 1044943972181000242) (lf 14564384919) (lf 14564384919)) (lf 3514795) (lf 900822190994817082))) (node (node (node (lf 113260302041231) (lf 8855139800492854706200) (lf 113260302041231) (lf 113260302041231)) (node (lf 16980091037) (lf 15838838892) (lf 16980091037) (lf 16980091037)) (lf 778333) (lf 3391835)) (node (node (lf 7969822190145161576596) (lf 8855392004271011168284) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 114912455614601) (lf 13557153910) (lf 114912455614601) (lf 114912455614601)) (lf 69826572574799) (lf 734172511369134104)) (node (node (lf 3959808045) (lf 7822320302841473335342) (lf 3959808045) (lf 3959808045)) (node (lf 5436465229) (lf 966706) (lf 5436465229) (lf 5436465229)) (lf 68727731871803) (lf 783720904101576748)) (node (node (lf 1499191) (lf 111060204978184) (lf 1499191) (lf 1499191)) (lf 5973286937) (lf 3490073) (lf 1135017068199903304))) (node (node (node (lf 114910844559497) (lf 6715425574329711493144) (lf 114910844559497) (lf 114910844559497)) (node (lf 17114325175) (lf 107761535729732) (lf 17114325175) (lf 17114325175)) (lf 1892515) (lf 3441009)) (node (node (lf 105014031999119) (lf 7822203200455068467230) (lf 105014031999119) (lf 105014031999119)) (node (lf 128656686547147) (lf 8781388850795878055956) (lf 128656686547147) (lf 128656686547147)) (lf 62129856946281) (lf 1134996726496591896)) (node (node (lf 1062952877965025444) (lf 9298239977124063477814) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14027432081) (lf 1044925280483065892) (lf 14027432081) (lf 14027432081)) (lf 114852675792889672121417788) (lf 837765199141748782)) (node (node (lf 3825655849) (lf 7231799291609604079624) (lf 3825655849) (lf 3825655849)) (lf 138003542139083) (lf 3309861) (lf 1135023665269669972))) (node (node (node (lf 117110136316053) (lf 9298122867041077215256) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548465) (lf 1163302) (lf 1548465) (lf 1548465)) (lf 136904835915945) (lf 3391869)) (node (node (lf 1351843) (lf 9297942731852075089960) (lf 1351843) (lf 1351843)) (node (lf 130305886822541) (lf 10067296278) (lf 130305886822541) (lf 130305886822541)) (lf 9445818464107209818288) (lf 1134996726765027356)) (node (node (lf 3288719401) (lf 9298239994716249522262) (lf 3288719401) (lf 3288719401)) (node (lf 14564368581) (lf 127550328553510) (lf 14564368581) (lf 14564368581)) (lf 1153061709118554334) (lf 981883685752750132)) (node (node (lf 12416524441) (lf 74770146443272) (lf 12416524441) (lf 12416524441)) (lf 8389369885) (lf 3350935) (lf 6715299469142098378768))))) (node (node (node (node (node (lf 22541666230281) (lf 9297843639466133225488) (lf 22541666230281) (lf 22541666230281)) (node (lf 4228341811) (lf 1071931485487153160) (lf 4228341811) (lf 4228341811)) (lf 14832804045) (lf 3506497)) (node (node (lf 954862087519248530) (lf 6715326497336932417564) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 46734412161093) (lf 16778379386) (lf 46734412161093) (lf 46734412161093)) (lf 1117024664621465800) (lf 3539325)) (node (node (lf 99517413531813) (lf 8855256902879259574312) (lf 99517413531813) (lf 99517413531813)) (node (lf 8707854107422429315212) (lf 882787994900414486) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1007667) (lf 810737553727979550)) (node (node (lf 7583703085) (lf 81373256753172) (lf 7583703085) (lf 7583703085)) (node (lf 1745045) (lf 108859570569254) (lf 1745045) (lf 1745045)) (lf 1056895) (lf 837769597188259894))) (node (node (node (lf 112711552868493) (lf 8855337954478412857360) (lf 112711552868493) (lf 112711552868493)) (node (lf 8389107757) (lf 130851414311022) (lf 8389107757) (lf 8389107757)) (lf 8523603999) (lf 3359055)) (node (node (lf 1253401) (lf 8855256896282189807644) (lf 1253401) (lf 1253401)) (node (lf 126458200178887) (lf 130851414065202) (lf 126458200178887) (lf 126458200178887)) (lf 1639371844329504812) (lf 837759150552727568)) (node (node (lf 89464347826477860678582280) (lf 8855401018067335692328) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 131405532717199) (lf 137449960325156) (lf 131405532717199) (lf 131405532717199)) (lf 13872528070710259417144) (lf 837761900606865448)) (node (node (lf 3959873587) (lf 738667313829806088) (lf 3959873587) (lf 3959873587)) (node (lf 122609976533143) (lf 1126027458379579442) (lf 122609976533143) (lf 122609976533143)) (lf 3408145) (lf 981886984287633466))) (node (node (node (lf 1225023081257508872) (lf 9297870665461944008728) (lf 1225023081257508872) (lf 1225023081257508872)) (node (lf 4228309023) (lf 111061681405988) (lf 4228309023) (lf 4228309023)) (lf 729169) (lf 3473761)) (node (node (lf 1279072875734892573) (lf 9298239962830412316700) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 128106595131529) (lf 130851414130798) (lf 128106595131529) (lf 128106595131529)) (lf 132507192058063) (lf 810737553325326360)) (node (node (lf 4094009381) (lf 8855392014166615818286) (lf 4094009381) (lf 4094009381)) (node (lf 7583965261) (lf 137452242026566) (lf 7583965261) (lf 7583965261)) (lf 140204578660539) (lf 918828892922937388)) (node (node (lf 65424633258023) (lf 81372987424776) (lf 65424633258023) (lf 65424633258023)) (lf 14564384921) (lf 3473693) (lf 1080976071694614604))) (node (node (node (lf 10134659219) (lf 8855256894083166552088) (lf 10134659219) (lf 10134659219)) (node (lf 516129) (lf 1071986463082397804) (lf 516129) (lf 516129)) (lf 16040911047) (lf 3252619)) (node (node (lf 999903581619609750) (lf 9297978755151535980574) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12249124504285802504260) (lf 81371779612692) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 132507192107217) (lf 783715955829489692)) (node (node (lf 3288719399) (lf 9298113886230101524552) (lf 3288719399) (lf 3288719399)) (node (lf 14698602709) (lf 90167872733220) (lf 14698602709) (lf 14698602709)) (lf 16980484317) (lf 963865988708352046)) (node (node (lf 8120639541) (lf 9127116808) (lf 8120639541) (lf 8120639541)) (lf 1126021967399051466) (lf 3326247) (lf 1135024764781297750)))) (node (node (node (node (lf 1188989886728896521) (lf 6198817656675055681552) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 137451705696443) (lf 1044909887320375304) (lf 137451705696443) (lf 137451705696443)) (lf 14832738461) (lf 3293509)) (node (node (lf 47832447000599) (lf 6715371533333206204444) (lf 47832447000599) (lf 47832447000599)) (node (lf 13691846853) (lf 1062939681543258148) (lf 13691846853) (lf 13691846853)) (lf 1117024664621220008) (lf 3441023)) (node (node (lf 30239724216359) (lf 7896107275837910876200) (lf 30239724216359) (lf 30239724216359)) (node (lf 1504262754990161999) (lf 891795194289471510) (lf 1504262754990161999) (lf 1504262754990161999)) (lf 16980287669) (lf 918823944785068062)) (node (node (lf 11879702701) (lf 82472030093334) (lf 11879702701) (lf 11879702701)) (node (lf 14832803989) (lf 127551268519974) (lf 14832803989) (lf 14832803989)) (lf 2105599) (lf 954863187500105782))) (node (node (node (lf 112161729937549) (lf 9298113855443775946768) (lf 112161729937549) (lf 112161729937549)) (node (lf 12685107357) (lf 891794099475628052) (lf 12685107357) (lf 12685107357)) (lf 14967070879) (lf 3391829)) (node (node (lf 84122774184073) (lf 9298059818845317169180) (lf 84122774184073) (lf 84122774184073)) (node (lf 40136939708425) (lf 1071964472984059972) (lf 40136939708425) (lf 40136939708425)) (lf 132507057627309) (lf 954852740864573456)) (node (node (lf 128104984289417) (lf 9372026945722454507560) (lf 128104984289417) (lf 128104984289417)) (node (lf 131406606491791) (lf 16778215462) (lf 131406606491791) (lf 131406606491791)) (lf 16712016089) (lf 954855490918711336)) (node (node (lf 11363464596172608667668) (lf 1044912088491556872) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 5973401673) (lf 8707908146763358076998) (lf 5973401673) (lf 5973401673)) (lf 3522833) (lf 1144016570873266234))) (node (node (node (lf 79724190736521) (lf 7895963151853741735960) (lf 79724190736521) (lf 79724190736521)) (node (lf 8523341855) (lf 90169349685284) (lf 8523341855) (lf 8523341855)) (lf 1827033) (lf 3178857)) (node (node (lf 990879889489035404) (lf 6715371534432717832222) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 7969930299079227113608) (lf 909809598033215508) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 140203773452495) (lf 918823944382414872)) (node (node (lf 130304007577765) (lf 9372026949020989390894) (lf 130304007577765) (lf 130304007577765)) (node (lf 7583965201) (lf 137454523727976) (lf 7583965201) (lf 7583965201)) (lf 1144052860663316666) (lf 981879287706239020)) (node (node (lf 104465954168982) (lf 7231790284410349322248) (lf 104465954168982) (lf 104465954168982)) (lf 16711885001) (lf 3440927) (lf 1080977171206242382))) (node (node (node (lf 29139004497941) (lf 7896107267041817853976) (lf 29139004497941) (lf 29139004497941)) (node (lf 1056817) (lf 1071938084704993300) (lf 1056817) (lf 1056817)) (lf 66528037642281) (lf 3449251)) (node (node (lf 270365) (lf 7896161313535881281566) (lf 270365) (lf 270365)) (node (lf 121509793849541) (lf 8560172037099036901396) (lf 121509793849541) (lf 121509793849541)) (lf 132507191877809) (lf 900809546141335580)) (node (node (lf 131404458745999) (lf 9298113888429124780108) (lf 131404458745999) (lf 131404458745999)) (node (lf 14363033746) (lf 891802894092255268) (lf 14363033746) (lf 14363033746)) (lf 115457138711704186634747966) (lf 1144009973803499566)) (node (node (lf 12416639157) (lf 738665108229881864) (lf 12416639157) (lf 12416639157)) (lf 8389369947) (lf 3457327) (lf 1117024659922944112)))) (node (node (node (node (lf 110512261243017) (lf 7379481334988652527632) (lf 110512261243017) (lf 110512261243017)) (node (lf 4094124085) (lf 8707908112678497615880) (lf 4094124085) (lf 4094124085)) (lf 6376087631) (lf 3342663)) (node (node (lf 118208171548823) (lf 9297915703657241051164) (lf 118208171548823) (lf 118208171548823)) (node (lf 47834058006599) (lf 107761669537830) (lf 47834058006599) (lf 47834058006599)) (lf 16846282987) (lf 734170311808974864)) (node (node (lf 161631833538599) (lf 7896134297435675148328) (lf 161631833538599) (lf 161631833538599)) (node (lf 131405666967751) (lf 8560181045397803286550) (lf 131405666967751) (lf 131405666967751)) (lf 16913170612) (lf 1080953531370700830)) (node (node (lf 11879686313) (lf 7919255585) (lf 11879686313) (lf 11879686313)) (node (lf 12617996333166656798742) (lf 1044942872669356082) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 3350935) (lf 1116992774085738550))) (node (node (node (lf 113811198713999) (lf 6715317487938654404632) (lf 113811198713999) (lf 113811198713999)) (node (lf 16980091061) (lf 11007000612) (lf 16980091061) (lf 16980091061)) (lf 17114587343) (lf 3539285)) (node (node (lf 119309428007063) (lf 7896134290838605381660) (lf 119309428007063) (lf 119309428007063)) (node (lf 99135754527527676485877768) (lf 108861181575238) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1080994218401956012) (lf 1116982327450206224)) (node (node (lf 1044931881915941000) (lf 9298122878036193493036) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8781650092566125265038) (lf 15570108466) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2056315) (lf 1116985077504344104)) (node (node (lf 12685058197) (lf 738668413341433864) (lf 12685058197) (lf 12685058197)) (node (lf 8120901717) (lf 1071984262582747240) (lf 8120901717) (lf 8120901717)) (lf 3408153) (lf 981894680869027912))) (node (node (node (lf 114908697059465) (lf 7822203197156533583896) (lf 114908697059465) (lf 114908697059465)) (node (lf 17114325179) (lf 9396207654) (lf 17114325179) (lf 17114325179)) (lf 1777873) (lf 3285391)) (node (node (lf 1302559) (lf 7895963155152276619294) (lf 1302559) (lf 1302559)) (node (lf 8560262142083443753096) (lf 738671705299648532) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 8855513644349823500462) (lf 981874339165716504)) (node (node (lf 130303739076749) (lf 7896161326730020814902) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448465) (lf 16778215542) (lf 14027448465) (lf 14027448465)) (lf 14020102025499227553884) (lf 1144008874291871788)) (node (node (lf 12752183446) (lf 6051207670890045292552) (lf 12752183446) (lf 12752183446)) (lf 1558312547588472923) (lf 3178789) (lf 963886879429279828))) (node (node (node (lf 99516339626131) (lf 8855364980474223640600) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564849) (lf 111060741898262) (lf 1564849) (lf 1564849)) (lf 1621361843598065704) (lf 3187075)) (node (node (lf 1319069) (lf 6715398561528040243240) (lf 1319069) (lf 1319069)) (node (lf 121509793849485) (lf 1071938083094380564) (lf 121509793849485) (lf 121509793849485)) (lf 132506789224625) (lf 963859940924637212)) (node (node (lf 130854635823246) (lf 9298122900026426048596) (lf 130854635823246) (lf 130854635823246)) (node (lf 12544200349672429617172) (lf 1071946879187402788) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 140204578824415) (lf 927840490224205876)) (node (node (lf 12416622761) (lf 8560027915313891016712) (lf 12416622761) (lf 12416622761)) (lf 6241820701) (lf 3359031) (lf 1144052854756982908)))) (node (node (node (node (lf 109962438312073) (lf 9297978747454954586128) (lf 109962438312073) (lf 109962438312073)) (node (lf 4094074925) (lf 90169484083236) (lf 4094074925) (lf 4094074925)) (lf 8523604055) (lf 3539273)) (node (node (lf 963857191877664914) (lf 7895990175650529263644) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 127008023109831) (lf 130851414065190) (lf 127008023109831) (lf 127008023109831)) (lf 68727060930637) (lf 774708755769425936)) (node (node (lf 57727112241189) (lf 7896161319033439420456) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405532717255) (lf 1071939182606008342) (lf 131405532717255) (lf 131405532717255)) (lf 66528440148023) (lf 774711505823563816)) (node (node (lf 16174686377) (lf 17248632950) (lf 16174686377) (lf 16174686377)) (node (lf 119311441649815) (lf 1062958370958917682) (lf 119311441649815) (lf 119311441649815)) (lf 3547567) (lf 918836589504331834))) (node (node (node (lf 113261375783055) (lf 6198817661073102192664) (lf 113261375783055) (lf 113261375783055)) (node (lf 1564735) (lf 1146998) (lf 1564735) (lf 1564735)) (lf 778329) (lf 3318163)) (node (node (lf 7969822190145161576584) (lf 9298113862040845713436) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 128107668906183) (lf 1062977064938602600) (lf 128107668906183) (lf 128107668906183)) (lf 69826572574767) (lf 734173610880778264)) (node (node (lf 163831125229612) (lf 8855337970971087274030) (lf 163831125229612) (lf 163831125229612)) (node (lf 5436465225) (lf 16778215474) (lf 5436465225) (lf 5436465225)) (lf 69827243499579) (lf 810742501865848876)) (node (node (lf 31339772796967) (lf 1044913188003184648) (lf 31339772796967) (lf 31339772796967)) (lf 8120901657) (lf 3522841) (lf 1144024267454660680))) (node (node (node (lf 7674566190327676371080) (lf 7896017195049270280216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12819226783) (lf 1062958373106712646) (lf 12819226783) (lf 12819226783)) (lf 1925283) (lf 3457393)) (node (node (lf 122606218043535) (lf 6715425577628246376478) (lf 122606218043535) (lf 122606218043535)) (node (lf 128657491853515) (lf 81367216209940) (lf 128657491853515) (lf 128657491853515)) (lf 111225898279995991998988336) (lf 1144003925751349272)) (node (node (lf 1062946280693858444) (lf 8855365006862502707272) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16174948553) (lf 1071946878649942052) (lf 16174948553) (lf 16174948553)) (lf 14020102025498287898684) (lf 900815593925050414)) (node (node (lf 3825655833) (lf 7305586267904576503816) (lf 3825655833) (lf 3825655833)) (lf 14967070923) (lf 3162407) (lf 1144030864524427348))) (node (node (node (lf 117110136348821) (lf 9371909843336049639448) (lf 117110136348821) (lf 117110136348821)) (node (lf 2105533) (lf 1163314) (lf 2105533) (lf 2105533)) (lf 136905372803273) (lf 3416479)) (node (node (lf 29140078370853) (lf 9371729708147047514152) (lf 29140078370853) (lf 29140078370853)) (node (lf 130306960629901) (lf 137449020801046) (lf 130306960629901) (lf 130306960629901)) (lf 9445818464106941382832) (lf 1144003926019784732)) (node (node (lf 3288719377) (lf 9372081014206750490710) (lf 3288719377) (lf 3288719377)) (node (lf 1777877) (lf 7919255590) (lf 1777877) (lf 1777877)) (lf 1153061709118554302) (lf 1080962877555081268)) (node (node (lf 16711622825) (lf 882780298319020040) (lf 16711622825) (lf 16711622825)) (lf 14832853205) (lf 3375425) (lf 7379382255796850196496))))))
set_option maxRecDepth 524288 in
private def p22730 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11d2623c23d0aa131161638290987b085c3044c39832605ca619c5d304e130be314844a98570a4414783c1080e1162612c15d0ead30860e88c0d83e6027a4f4c2b313d1302e24b85530aa215e42b1828298130f4c042466b8cd619f42ad4bfd824a04025eec6490d25242e07e84608cff197c2254679831630aa33bc0ef121517d611085f48cdf162460446678b163092330c1f117f9170e1fb85c28b1f163c62240c581de031232ac58d188d19462c58c2e856b0d1415a464b87e630f22eac5890ba918fe2c58c0a8c3b1634610460b83ee2f72296c58b0a5914ae2c5852a8a4f162c29340c781de031a064c0ef019115c62c385708ae7161c2b9456f8b0e15ba023c0f3008d14a62c585288ab316242ac404981e60122271c58d09c502b607880ac815303c405440ab81e202aa2adc5890ab5157e2c4855e8aaf16242ab455d8b12157226fc58d09bd17c630585f08bfb192c30e45d38c96174a2d9c5fd0b65168e31f85a28c53198431446258cc218922f7c6610bdd18ee337863a8c6319bc31846198cde186231ec67f0c79188633f86208bf719fc2fd464f8cce1952323c6790ca1191633b864e8897191c22546438c8a112a303c643089509c630382708c0b181413840d981da0362025c0f30095036e07680da97cb0d2c62845e18b1e17822c9c59317c916462c88c4a97bf03ec6274bd584462f525ddc0f3186516562c68c0c81ef07dc5ef406581f6019202fc0fb00bd018e07d806280c303ec03040cf81ee033a069c0f701a503ae07a80ea81cf03d407344ff8b2a13fa27ec59509f913ee2ca84fa89f3165427c40f98b1a2eea060c0f9018102f607c80bc8b0b163c2c245358b2614d2084c0fd0211043607e810c81d303d407445838b1e160a2c0c58f0b0115fe2c7857e8afb163c2be456b8b2215aa169c0fb05a52fa607c8c3880ef101403b464d84722fa22f4c66f0bd11826138844b0c9a182219cc2710c16182219ac04f007505de19c8451066905d60ba827702ed184e30985d89823304414c4bc5978a045a4d1c0150079266e5e58116933326644d185051335266628185071331314e156828898a316340c5847109c5313e0cc80608bc310b42c2413f8bc204fa626c0b901090b4e1b181a100c50b46168845705a5312e11e856a98930d64200845889c316342704c478302137a06ac0f701a91756114855c8a7b0fbc2c4841b01da087429e82430baa1572622c43b04c6161261cc09903e630e2621c3c308620d4c22c4c418922136261fc47f0902007261ec287068a0b9a320c44b0c82036a15ac3b5050e0ad261dc0ef044a03225eac58907ea157a034c06917a916ae22585ab015130e61e380bc986f179c08a461f88c612222d7c5af0c16187a61ac6630b5b192c2d64c33831a0d3c0244c3180d2000a617c0f103da0efc0548c230a5903161fe82290abe031434285c98c961722616c46505ad17b603585ec8bab1a1c06c859f8b3e1752615c46f03d6195e32b84e28b870edc07781ed00e2170a60fc3fd01de307a614c1e701de0efc03780a8984f03c42e1460384e202ac30185b98cde16e2345c60304e1013607880ad009a18d62dc866f0b5116762ce86348bf3167c2fc45f78d1617da612c1ed0a5202b4611c6730b7b192c2de4c218302138a60fc22901913076034836e8c83172c32045ab8b7219bc322459b8b3616aa60dc6590b971a2c2e54c05980a18c22e1c0ad0b86032260cc0af00ce0282085c0fd0215305e03f85108bbb17740814c158b3e16ba2fac0ef0be9304e0e08bce8b87170c33f85b68cbf166c32f461b8ce2198430d45eb8b3e17aa608c28b181f18343084c0d831a0d3c2714c0b8446157a604c22907fa14b42af8c078cd619f633f867c8bbb1774307c63f0c1d301633786808b7f167c2df4107820e04d25e4c467054d168600785df0cee16822f3c5e717920a6a601c58f086e11625efc19717bd242e48580c881a3112c5e886890c8101de11a80f700ee03425fac0f7080a2fd2600c22f17ff03dc0684bfd84b2073a5fdc29106052fe613a820c97ef08ac1064bf588561162280c5950a012fce1ff840105251806300827097e30f0c1b74bef878e0f341b745ff8bfe09c25f6c28117d709d40b84ae781fa04ca072c0f501c9220e0e28ae68cdb161c2c588828c9b167c32645998b3219b2485c44b0b8619fc32148f79216093447b4be981ee103c01480d286ef112c1bb86430c5f19fc31746498b3a19242254be7889e0cca2ffc5ff0d131a2c34445f38cfe17ca5f2c3cf0a692f8e24984b897c3065c119810702b52f7e08381328beb03240d785c50cde17d25eec233032e0a0a05dc0f901752f6e1ac828d05ad2f66249846097af03f400140bf81f202fa071c0f504aa038a2bac587083e15d25eac38706e12f4e2c384230ae92f462c38574979f1634270865784e2197c33086048c731a2c31c46278cb2178e34586268b63178c32b85b0978b2f1414c46158c7e18525e6c5d70bbd165e2cb85e69797179c14e8bc98b2e185a5e3c3a501492f1630a863f0bc92f0e106854c97830bcc1494bbf80ce000a13cc5910b1e09e42a645d78cee175a5dec04f007d183633b860c933f0e14149499586ce144213fc99f0a0a265213cc27904fe0832309c6790c2517b61d283728bc317b433c85e097770d2c0c5847109c1) (ReplayFast.packedGroup 6 0x27da2edcb6502422d62253c5db094d2ac62828ab0959314145614aa995522aae282850715912aa65558503155102ee05d80189ab7013c5de842f00792ef60278bbd007a356612f80e6817702ec05e83d10039355e015802f081e2ffa17fc2ff04fd35562158c80996b066c0d0802e8c9f08cc0ae44a981da32d2082c1050952176e32785da9aa701dc0184d5184a2084a17bc2ed05ed353e157829a99ab0af400d495184ea03aa470c2e117fa335246fc25f09b121764a888df011a217242fc42f01c9210642088e10116217a420c091011e21026a6c02d047200ba6a5c19300c53526130858282b305640a8821297930f1c00f431f863e0b845e482dc9a8f0ffc20382de9a870ab414d4d3d86260bb416e4cd787ca312466b82e08bbb0abc08e85dc85ef0bdc13f4d3b832a05c265ac587196930ce0788c328cff163433f460381e2180a32bc0f30cad264e079899299970f1c66546798b1619e269cc2411a7917de0ee85f69a0703cc6814601842e1802605c9911815199e07886669a1f06346a14c43830234ea062c5890189137e1df8d3887230d3c26f437d87fa343a09cc391052104de09c8281026d0b16162837c892312446214c49893631222eac3fd0ba9026e12d809a99cf08e4673416388ca058a68cc2631a3133061b18cc0997b080465e4cf384ae33ca2c8c4110b21351613b8281039d350e1a78049186a137a6a0c3bb08da14aa69fc18f02e134f610b81db0c0934ee26084e098cb0a0413e81ba8bef09341d9808f0a4a043c05581cd0bee16d232ec4e118ca197269cc1ed0a5518be056837b0c5e16da301c3bf03da180a69bc3fd0abd195e0c6834f0cad19fe1a7867f0b2931c62488c709a2f0c9c68b4d358a3a266a26fc18d09bd34c624a82f905bd32c6658804a932707a46984991932614144c84cb7884e32da335c66b0a5934ce24d84609a63001c0c4868b8d1602b2321c6431a5f18ec1cc4d2d867219d42944d2b8b361812619c08b03be30cc06d4d29880a2ffa668c40519a1349e1e680c09a4b160424b85848137026c21a80e699cf00a4673438d833201921c4c389071a09fa5e4cbc919c2119a691c2a506a60a9a690c2330375347e11d818f02b52ff616f835105c1191e24985610aa11766159812517fa11d432385d89a3b131c68dc35509fd346621d8580985b113c22882a7185a0a8266bc35118560dcc66b837086fb0df41484d1789320b8268ac42b05bd03ee0e8809c81eb03ec07a83210079344e5e681008b83032406d85cb0b811a2e2dc868a9a23109c12780d89a1f08a42ad460d8c1a175c145807302050b0e0ab810c82c70b0c151415f82be09f40b14d0d803e00641e1836104fd342e0c6834f09c1342612f843b09961612683c1ed077e18d605586350095341612580da9a070d241f986429a03038c12a80e9074633fe217837282ab0bcc147415387920f04152414f82aa053c109414d829a054c1094cfd86420b7267dcb9709fe0d8c00e4cf989320c9c16e4cf784c610ec0744cf5880615aa679c42d0a8e1602678c3cf07960a42644c261191133be26984d919db06542804ceb85460a9c670c42919c133a621a8c7e99cf103c06a4b9786be13fa183cb9d055e2e5a182c30708aa0c12672c4370b050a261578288991310dc6444ce3885610c41b94ce18786266266fc4390876136266ec197045a084a66dc355099a065427f4653855a11d414c86150ca5336622d84b9096a0d6c27f45b3886a039214ec093053a16cc30b4cd787823356218827e99a7095421780e699a308e45ff4ccf89a600dc26a4ccd878a14d2665c3870179125e24b8c708c0309040ed86009993079c2944cc78866331612e858099870f4c10080c0998306840324cbf87860f440504cbd87a602f2635c45d091131261f282de9887118c27284d698571004203837084f309e46354c0b84f2302a5fac27918550f8613c83e0933309e4624460b84f2310a22cc27917e90a0e13c860a84ff09e422c421384f20a0a108c21104e6084a05ac0b5196509e613f8999093609e22eec5dd051532ee19082e099731ce439a84a10e3d32de1278572996b109c1278608910f222c045883a906f221c04688369787117c5e14cb3809e006a658c59b0b8d32be11483fd018f031c2e486850ab532b61ca81cb186d32ae2d782b699530bcc16e4ca780120132652c6690d1215c2651c1c71335328608f8112993f12442304c9d823e045264dc7350e7612fc3904c998ede12f43b44c978cfa181a64ac595186a2eea649c65f0d21156619c86870ab13246249890a991f125417c82dc991b18a43484c8b855a0a246078298991313442c24c8783ea14d2642c0f30896190c2cd85b9009609a40564c83819e034c11a80848817102c11780d299030ffc1f34c7f84be03a215cc2b9052131f6035836e98f709640f981d098f3064c0324c778cfa18021eac3d506e131d612a820c98e70dd41b74c7188c61182637c20d0aa531b6073804298d708cc0c7828288cf119c1514c698a1e1542633c35b0a0131962cc852c98c70abc4f54c6186aa0a8a62fc4d7034200fa096c12d036306c40854c5d88ca0a8a62dc5510a9a09742f041d78f2207560eb827503a931661c2829098af071c4ed43e187b60f8422c41b38366145262ac35b09f931461aa84fc989f185414d4c4b89ba)) (q (ReplayFast.packedGroup 6 0x30e07e80c3081a10442b38c1886f7122c29a40cd8016012a061c3ff00020f5406180cd081e100437c40cd81fa08cc1ff851103f606ec03683e90002117c1498cd5019a2c6c01680830dea1bc424e84b308aa0dec37740c381fa08cc1ff851103f606ec03683e90002117c06180830b8e1fb43ee840117e61f2c66a8b1b005a127425984550f7a0dee1da82870c960dec318862288ab1154229801308fe0b5a66ac45f01fa33540af45c7818603f40628c1f093a171c0af864f0b362c6c0cc819b08021acc5dd87ea99ab12cc0cd815a98cb00140554c1982be2c6e07e802d1aea00c21ffc3ff076f00041db4b1581fa31922ecc25517ed0ae607e845d08a6113c0a982b9078a0f0c1e3839f0ea61d1436181d50e823064686801b033a361c09a42b988ba054c15c800101fa1d3415283cf05820f443a981370d861c7c28a8cd5197e1d0458d851f011e11bc58a89e50bb22c1266ac45d054a0f4400081ef1b3e075258dc3d10d860f3c3a9874d000232fc3a0851f011e2c6a60cc0fd026e1c7c239800d17af281450d81c7141d14ae0f5846f0a552efe0c6804a931310ac61645b1885609fa22cc09f014a0f346ea4093838a045c2d88092847b104411e8bfe871f0dbc6aa837280cf10e401a83571b7203a463f827504ee096c12a806318320d5c0318061071e0d5c030806700c602bc044806d066e0ccc24c8ddb177e2f5c6d580830c22033422c8d0d078a04d423589890e1619443d549899bba262409e86510ea50e3e057806719aa03341c780829bbb1b14328876a9bb7351c16f80250105369e3c6800299ab02bc033839f000609fc15ec45d057a369c66a499193220dba6eccbcb02251ec63d884609b3308ac1094991932236625fac99117e936de4c88db69b6b26446da4d479322351a470c99111c12f364c88bcc9b5726446d54d519322354217fc99105fd35864c88d609abf26446af4cd79322335a17bc99105ed0c7e4c8831e82b326440ac438993220e220a6c9910299053e4c8814e9a1b26446864ce19322338266ec99119b909e64c8827887c326441f0499993222662305c9910c15300e4c88c0285072644141427f932209fa109c9910425375e013838c9bab07cc0604dd384b20102443c8871149374624d83e505c130c607e8c309b9f11e429a45a1823a168408a45e78bce045a4a9cc59060515262a4846091d323a44a9808d11c523a6047808b11d137362498d6c9b9700344014dc9882203526e3c197027537165f780bc9b870f2c1b74dbd99ea0edc2b5407d879a01f2592c209164936de1e0840904fd32ae13a82730375324e12d80a101c9304605080e6980f0eec00584731956012a15bc297056d112614b831084cf11241368267088612f42708c930ae52f7e2b0851293171c2c4c4c989000517ae09385eb0ce9074e12d81d28cab19544c541d383e6074a4c4c6c3027a1b12385c6cb000519c60cc815a8cab05244c446538e16000a31fc19302e1185e117820c8c23008c5ef4597804a36f228cc63f180e14b20e9c09503a511de1b18db6876f0e0c1b84347823e0ab464586531b860a6460883470c22185c322859708ee045408981e1076e195433885190a51195632f81690ca9370e64584a30ca536b612580d89aa307bc6a84c0982d2044a42ec38706e20dbc2148c0907512106420885c979b0ffc216827e820704740818bcd022501f603e80bc9a8f351c6d64dc188020b641f34c9d8076327401f4dbf86c613fa2fcc5f90d2936f620780d29b7701e45ff4db9887200d407245f18be21a526dbc1a100c136d612c8195042536ce28b8511079e36c60fd85349b5f0e141b74dad878223826d5c3ff078210a413f4da997c2122a6d3c357054536962888237037536666cc82909813302428a4da3891a121c0cf8ae69b4314cc1e980a11b3f027c6cec25b03a1366e21985529b330a4c67083709b2f10b41b94d9588ba07dc0fd848c9b271dd43bb82970ef5364623284609b1f08244f64c33848e30ca33fc0f30cfd195e2c6865697532eac5d44cd78936335a621c341188534f624c8d3c9b1b08b41064d8b8ac2152a07ac0f508ba000a6c4c321054d2f8e2b08be28597139424340b5859602d26c3c1f70a2936162b084b4986f0ab408f8c36827f042c0868119028204fc0894d83833e13f26a9c56109650b0e69882f902ae354c1614d81886615f266cc5610c8e153466c82770bc135fe272848a9afb07c40e84d7b84c616126bcc01f0036067409a4d6d8ac235b43234d778ac2145a5ecc00117b135d60cc864e894f052425381009ae710cc2c14d638392358a6b8c49b05c135be5e880db1773167c34a4bab8a0a141c5dc4ba78a0e2bfa5d1cba30a0a2eda597c209165d2d5e5d585050a0e2d5a281cba70a062e926b6c54b1ad7095c2c24d69881a0c226b3c5170a2235960fd8ccc863f126418f4d6395fa07145964bab967a140c59f4ba99752140c5d54b49966a14145a444d184c21344672461b8a56186c15b42ff85f60bfa6b0c27f07c20e0c1b54d5f86560c6413f4d13965214145964ceb84ee0572611c25902e103d667e832101ea33ac17044df89be308c0554c9d8872039a2ebcc9d023e177c2eb8d5e9943047c6898ca08b7f16fc3434665824e17ac3324d5b9ab60b826afc1ad020535761bf836a993b071464e4b59855a) (q (ReplayFast.packedGroup 6 0x1c35286a30d5a18d44e686ab005e0cf40ae849d0d5e142435c84b305cf088c1fc835f0abe0b5c34182850c4a0b9a357c6a301e2145c357856108aa0ee41f9820f0d6a1a9c2c6818b1407090461e49cd8002272e1ac82d7051a264231ac6a301fa056c34f80ff0bb6068c10686a6870b28341f8800103f608042eb8dfb0a6214cc0ff81fb03ea076413d8281070a142431a87250e461cbc4ea8073139918d607e89330c6a27544e5878f00e6274c08f89c88c6b24cc3b886a30eee2c5c3bc8343031228241dc81c90c691be62cd804a870b030c22f80fd0a2e0e146fe835906be0b74259815d005e03545fc89330df22c5c50146f993aa1e2c3cc86eb0df21e525fcc7230e721cac39a86e30df3127c37c49d581fa272c0e389d513f5272e07e89ef035a272a499c0fd1265283662c8a0c962f03f43b8872317ae071c08f89fa941b117415183f11bf614c407e81ff03f607d458b89f117f22f34392869d001227d45eb8a0b035a27544e54a0b94160ab450649d5835a071c4ea4bf981fa1dc439185f50a7b14f44fa8a0119262812500c11f13fe0ab45004bcd81fa17d429e89f5035a274c5acc11f139527d64fa8b5913e527c66fd853101fa07fc0fd81f50f121ca43ba85f5179a1e740d18933926627c25e6c27b17f12c5e00081fb0402175a566c0010bad18263968729052e1cc22fac007001a1aa21f8c00103f608041f885d7870e02121f8cdfb0a6214cc000845d03fe07ec0fa820104f609d458b82a318b20fc436686c90d8e1b0429e81a3041a1c2a2e0c4330a9514f6569830712650fc629985311bf6030c00080fd03fe07ec0fa820103b209ec14082750c1205740ad8023191e009c6d2820f07e214246dc83e706e10fc624e8b1718b2117415180c30002117c28b84b306c613fc13f83f11b562f3421780a11bfe13640b2853d0b821dd46c985d68b8317d40378799159a1eb229ec45d05461bbc3f685d687e300041b9843507e2170429e86f980de031229ec6ed0df214f43704da58186117c2b084b306c613fc13f83e10aee152a304c27b04ea08343044c93838e286a183c30705620acc5ca4ad381fa27c45b182b116c927f64fd81c713dd24ce4fe811f141d182629985311bf62c5c06180fd03fe07ec0fa827b17fe182437786e90dc61bac37686e5001a068c07f89f08c1303c429985311bf62c5c0ff81fb03ea08040ec893315a601bc03887710e461ddc3b987750e7e1de40c18241077a0cfc28487830b120ff43044b1781860d846d282d495a731646498ad30e461dd400689c695a7000458b8ad317da00cc04e8e0701fe1c943938e050e01381e3a087430e0638160d1808b15f52c5e58b80ff0e821d0c3a2810f034600344fe4b178e3e04f43934ad38e4203fc39e4ad1838a071c56949d18e4a00343c445f587fa01bc2fa80c515962b440a48ca08baf03f458b8e05001a280450689d113ea175c50a4e058e4a023c3984e038e920a5c3a64dff9bfe1e4404587149627000404e845d05460a3c36486cd0d9e1b4c36a86d10d7e0a1c14b8091162537fe046808f0e112c5e5898b170566277a566c1a315991fb637786f7052e1bca37ec07300de1bd22e0c77d0e0e14f43b943f18f321e0c36e87ed0e361eb437e83f1048e022c10d806f0b8137ee298853303fe080400c801f06c237ec6ff83850599380601b8bec9bff030c00f801906c236966d2827e9bfb030c13f8da5059937ee29980c3040207fc00f801906c237e66dc827e9bef1b0408786c49be71cf401186e69267086c11282211265081e10384271be509760f8825c9beb067c06180fd078e07f413f84eb026937ce1048bb981b62ee42b84df18842109c3f4407981fa01e40dd4def80020dca6f6cd3b09a5365e2198d969bd70e1c1b74de980020e041b74de781861174152839f1abd379658a80fd195605ca6f1c1f304bb09740e84de1873a039a6efc37f06dd37763c882970f11119e061845d054a119c2188dd5862e09fa63dc001013e31ec0524db980020dbc21483709b4b000422e83a1054e10ac1b94bf180020f245f845a781fa120c09b434986920fe4024855d0cfa169a6cfc0fd000a047409b872280eb01d403986bc9b0f117c17682dd06ae00b2520ca410e7d35d607e81f91b49355622e835906b6121a649c0fd15ae2b644e48adb0566048439442d181fa0b446158d5513e627d41568c929aab03f4615812116b60acc649c7bb08de1ee2615c7350e6e11b43944c19832e2b9a5f9c0fd0c9e057411d8512964f324c0744b258f5e130c3ae43e981fa0fa2523c0fd164a03f45934a3781fa057c1168a3694831d2c03a86e487bb0f7416f4a37805a06640ae466f877207b4337451981fa065c28c462381fa1466116815a895b07f4018802d032e0044573440980e602b2201c1e70a31030e00080c3080610241b84455847603f425683e9833605721edc33d061d0ede0c781728187030c1c185168187000461580c2818f2ce41048b508187030c1db86230eaa1154372822907b61d0c01883e90de214dc06346f19482082451c462388be030c1db84b908aa00c420745c781fa104e0a48a46881f03f41ffc40f146d0f6e10883b707fe11541ed841288ab0ffc20284548acf03f45a88149164d0ede20183b688ab00041b844118dea0a1c378440f829228f21eac01715cd) (ReplayFast.packedGroup 6 0x9cc2c2432b8a5e09fa167c2cf065630b24f7c4ab09f9275e28d857093ab05fc02549cd81da0d0c4e5c4250c81186610083d3017d0ad66818619056926d621d80e69327101c482c35904fd233e1ae8dd6909714942b8483f907e233c42780911095233e045808d120920fe46b883f011e233a224c41d0891262e1a78bbe930f2914204c14914bd07960f28408930b0e8403585ed085e027a441c22b04a6084a420c4631afd1ede1e7835304fd157e2fa855f0d2d1df60e488828b6f16dc49946af8d5e315c4f247778ec61f3c25f87d48eeb00044c546d78002027421a80a08d5f16dc0e58a108d1737dc364467788be11741408275007e00f40b9843b09a5195e26581728c6b306c06d45f380320d8400f45db88ba13ac2454531971a04945af44b982d21d6a221c795192a1a92107c45f08ba13ac26b41ff88be117427584d2835f0064360872500020274380803d011626d2091c0c3000207fc10085330246083c36081af08860d5c1a982d78d3a07d60048728835f07fc100820f0d8206bc0918dfb0a66030c0fa84b904fe0cec1ab82d706a60ef439444b98d821c940008439086202746ff87310a4a279216bc20f03fe1a740fd872304021b040918dfb08be03f40ec827b05020d541a88735031a0b540ae84b30a120134039872e85ab1cac39a845f005e1c7c25b84a31361083e0d781231bf614c4299800103fe07ec0fa820103b20a0416b82d506760d5c1a98355041e17d42ed85d70971176e2fa893301fa1a943c4879503120ef423889f7035a01322dbc1c9038a282216ac0c3000209fc21c8431013a0b5436486bf0daa024417e42d5818609fc21884391bfe0bf4233800713a21a9416a832b00c5119e07e846713c50bf607e82fd17ae119e4eb811f13b10bf607e82e705fa2c041f8c12516110bf608e82fc85af030c00080fd0ee21b1c16b827f087210c404e88410ef614945858b051b3e279216bc35706a60d542fa877507e21dfa0d7c1231bf614c429981ff03f607d410081d904ea0b5c233835706a60d5410781af0bea1dd43bf83f10ee1119e06180010887338c13f41af84ea076410081f503f607fc29985311bf6048c16b845106ae0d4c1aa820f0bea06bc23385850f7e1fcc3cd83f188e22f5a0d7c5311bf609d40ec820103ea07ec0ff853302460b5c1ab8353041e17d44998351051e0fc40d581af0f7e1e6c5008bd687e303f44fd89ef13ea071c3c4420f82460d441ab833b0402083c36741af84ea11442c284bb024632241a98351051e0d541ab8dfb0a6207d40ec85f507e206bc03684b9179a1e221f8c12306a60d5c1de89f0835f17d405685b70b7617cc32f81af07e21e2407c879487e317d45eb8a01023e1aa43af8985048a264a16bc0c301fa1c9436087230e7603c46018437191216141ab8353062e0d541a887210d3a1ca439a828f048a05fc1de800913ea16345eb8a0b035a06ac345412383fe07ec13a82d7082a048c3968423083a105c39d873108861cca091c2d7082a07ec13a81230eee108c20e84170f0a1dec221877c824709d40ec820103ea07ec0ff85311bf60b5c09185330186105413f827b07e218d421185da8c6b24cc3c681a3041a1e822edc2d7082e10740fa81ff0a6214cc061841504fe09d40ec820103f637ec09183f10bb62b3425c45db8f261e6c3c884438b021504220c3670a2d0fc607e800d000e0b9c1f58423082e0fc41b089d10f7e1edc0d18cf30f390fc635286bb0d66068c67986a687d71ecc1b086ac85fb04840e38b7485cf176c08e812516f9048e2218441087a105400080fd0d921b1c36086d10846105c36f86d70b0233cc2a085370e161b740d18241042e24cc2ad85db0d0e048c19c42d79bf614c4299800101fa07fc0fd81f5040209ec14083f105ce1b2436386c10d2e1b441a1820f0d9e0fac361815d02b600a417e82fb01020b5c25c855f80161b321f5c20105ce0fc436886970686083c36781ff0d8207ec36381f50d9237ec298853301fa117407f83eb0a2e2f6c15186cd001627f456943eb83fe080417386c103f61b1c1f886d10d2e0d0c10786cf03ea1b246fd85310a660004284808507d612e64ea893287d7030c00586cd06b237e21c2cad702422b6a107c2010d2e07fc36081fb0d8e07d43648dfb0a62030c00080fd03b209ec140827505c60e1428480850da6083c361802f01fe035403a8a2a841f000407e815d08aa12742b086d9041e1c2c0d18241042e24cc32b81250bb50e1634b818901fa09ec14086dd04460fe41c286c302ba12742af86830b3601221c2c2e308be03f40a080ff094a00bc25c8a4a85cf0fc46fd85310a6603f40ff81fb03ea08040ec827b050228341c287250e461cb434e83430c6a056c38f821f030a0fac39586770a121ce417384a514aa29640e38a688cef1c8c0618001010a1cbc06a83b900e60fcc37189870ced0fae061845d06b209fc16b82d5051a0a9c3978ce1086a10cc1dc87330e021cec1f584a88c6b07fc1c2872d07e21a741a18a0d1bf614c429980010c6a272c395463583fe1a740fd872303ea1c940788dfb0a6214cc07e81d904f60a0413a82e3005e057417385090ac21154397820f0e6a0ee41f987270b1a063450142e7893a0b8c22f84b305ce1ce21c2c385141a0fc46fd85310a66117c07e81fb03ea076413d828104ea)))) (q (q (ReplayFast.packedGroup 6 0x144423c84450aa22d6c2a64445819a0e4c60e8444898b0eac1e785c8888b2f8c6bb85610a22124c25a84f3080230042a3822b08f203341c9835b03f6127429b81bb088a113c1d583d3079e33c426284e9098e084c5f582550146042409d83e506062ef42e48b190a0a29d22e4c5c90122023c4228843106a164c42345c9906e1724210808d0bf2218443188690b0e0cfc50145c991ca238c4738593883a0cfc2c48a02898b0d6c5ea44459aee15842888493096a11e46d840cd97c6124c2b084b506b614446bb81fb088a13cc20080cd04fe10b42a6822b1b9e12a2066cbe30926158425a835b0a2235dc29b83ab0a5e0f4c1e280cd04fa08d411584ff0a9a131423087d715c61b5403886f6819b35dc2b08511092612d422284f303f60334254cc91037503362b08511078a0f3c1e9852f07562f8c2008493096a0d6c6bb81fb093a14dc5ad854d180203341098d1d17d6220c27f82550976164c4bb8979126a25144b18879117625c44ab88ef045205ec1fe84a88b27312c4bf857711862314455883b1136227c45b88a51116089c0bd84a9867e077c254457781de01c4437887f10fa21d42c38557141a1a12066c179033e06540d08577189603344b5893710fa24a446181e9001a08940388c26819b16242ab86810d061a1c318859b06f2033441d889b112a227c078822703d20ce412688c4819b01c44378805109e0d34066457792ee22cc4bc8935123e251443c88bb0b12089c0f4824d18ee1752279c1fb092630f432382570456084c27984e90a6a113c6b644458926158425a85111aee07ec0db85770756111461e864704ae084c2798534888f030c23044458aee0eac6bb81b700da2f8c2498561096a0d6c28881fb093a100413f8429088a1f5c5a1444586b60eac200827f0852111c22281fb0a6e0ed41dc8b590aae1a0c342859b0b92307c2c98dbb0b2e215440281850091164e2c988aa96b307ec2c9896a8aef35dc0db806d0aee2f8c2498561096a0d6c2888b59080209fc1e28c1c98970fdc1fa88c292ff0de4479c62d0b3a1a24342855711e632dc4bf4bd589fe09dc1064b5b8926158425a8cf3098a33625accd77036e124c2b084b50a2207ec61e864704ae084c27485848aef2f8c2498561096a0d6c2888d7703f6113c5ac8c3d0af615dc279821296b3113c2498561096a14446bb81fb0a6e10a45718b439b9e1182571c7d70fce1d3411383f50ab52b3600689ff91fe284c08f89fe80fb07e403e4a6387c20daa161c0fd0586000a4f9c04f1939278e1568c4a860b117422f80c305220c141818d770ac2115c1ad8511024612d46d4853492df312424d83e505c60b841858c8a90d700f46ac803e909304740928ae28bf321ac0488848839b149412481df011e15d42fc81cc8aeb14942ba48bf869a181a2dfc297156d07960f285bf17a922ce07980ef101122c645f88b107ea0fdc45948b1917e22c41fe896e917f0fcc1fc83fb117d277e0198ce88aef15dc29a828109fd27761258acc93a703fc15949c987960f14000836e85af01bc0388778835f029c16b81ae927b067c09a4625867e161c2118624856723fc4fa82b3055e2db20f2c3b903c924ee0be8007009523fe4f98b6902422d6a47bc9d316b2272246ec28707e618ba1bbc9a7135e047c4d44345868a0fcc1bb486d883a107c48e484d876a0ef4426420187a6080429a485791ee092412288fe8c4b0fcc1da844b0c4a192a411c8571b96208a42bc00b000e21b240cc021127a23ec42b893b11ba2064005808b13be278c15689dc8a6328642988a069433047408f8a188aeb09242ba499d96860e62209c41314c5034620f8587049214944ce80d098c7161c20f852501a1315e127857098a70f0c1e282ca981f10cc61e4bc198a6303c6a1438986b609fa174c2e904fd055624d8ca902aa2f041a98388988710ac21780428ad315a42884c3d8926362a2a2c02d19a200ba220c545088118be1dc862e98770d4c1b0803c986b0c5416e432986523752203c40704fd30b622e80c3054a348c65f827e977f0d5c5df4c05873609fa4d9c9b30a0a26aa5f3c5b306e5180621483e6892f115c5f34271842e068c30085fb0415087e280849709f9060e0c1821f04e102a60ef808f0151156e2ad8c0506f12b5e0c283fd15ad306e1298cdc97d708ac6a84be588560d4413f436d8afa10b4219836c97b710c45fa438989360e2414683e305bd2f36139827d02e106ce299838b03652efe01b8d4a971b06445f58132968718ec34749e993d20ab463149e993d22d0a144cd4f181e0a225becc8301052c5e1e38082936b015c01e454f84c626d2202c23d17fe10142a749d7883e275a425c41f10952c2604a80ea95b7067c0f8821295af32c461d416182c232440ad43dd89360f72569c67d06f92b461a689d488930cfc22445ab81e20fdc03885aa8bd711bc2f5852a8ccb2f9400584710cc92b3621384c31add17c65e885f102d518d60fe81328c4f310c125863486230d042608c430c4e0c42565c247084a036a52fc00903be0ef4055477d95a21df45654a4584c21602474c4b31a3e12da137cd0b186a262a135cc8504d609bc02643918722198c2de80a9015a00244744a11845234da506c423067e1922501c0ef07fa325c2ea4377876a0a1c1bb459388fe164a0f3c1e70a5927f6235853493e3) (q (ReplayFast.packedGroup 6 0x16245018863075e25922d5c35d0332009c030827f0426038402142b79aee158428881fb019a09e424980e302ae1184638881108f612cc297826d04ce00a409c849d062216ac13f8415056d16ae24e8561092612cc28880e30a5e09b41338d77019a00a409c815708c211ec0fd8c71102209e41888d9108d60cec2288d6d102e151c020849112fa25344ae88f51302024429289dc8923062c2d584e30cc617f424885af898217e41378a9f03720474548431192c225544a1882b0aee25d215bc0e30ac21444249815708c211ec259852f04da099c6bb80cd005204e4235831112da20cc4be897b076a0cfc0058189056e16bc02543118ac235dc249851103f6038c0ab846118e2204423d8d91096614bc1368267019a00a409c846b093a0c442d545f9898229ba2d5c8291062207c40e8297021e13045c24311831611f433185fd0cb2178c1a08311092325244a58941075a002c15b43118682130418741578ac2124c259851101c614bc13682671aee0334014813908d608cc0fd849d08ba055c245835904fe10542748279092216ac01f881106221f4c3f887990eda043c2608a9e8b5703f4013867089d31544216854c862314dc18886830cbe13a435685950f9d13a629b83110d06197c32684e9031611f2274c6fb0fc61ad43ec80ef0686218a23ec34109c50c464278a110c9a1bd2014c46b0ac2124c259823303f6127423e846109522f84036802700520c440628699192a1bea188c7f1192a1ae2136c0c318e21a12133c35117ca300c61e41398ac21444071852f08d6124c2598d77019a08cc0fd849d0a6e04e40ab84611b2231c423d88110d0a09b42a68c3d04f21934279842906760d741d4808904ce025c12a821302f20c4427489231262244c484889710a6161c1da81df1236108c2d544e9909e284444943118d021a0c2dc865f09c62444428881514be241a136c46b093a14dc2c785c9086609fc1d4833b06ba0224326826784ce10f4136865b0cfa155c48d842511b509b613684251026165448c426d91b21874466426784ce224448688131232245448d83fd076a19fa133c26d04ce24b447e862711b509b646a88fb0c4e2482133c801109e181c33d83b50b96234468288f882af158424984b308ba030c245835919c2303c13f413981c611ac2b085110926127429b813908f6118439687310e721cbc39a8341083a218c427826d0d06197c271413982ae15846bb84930a2207ec0718841102211ac25980cd093a14dc40b813906760d7413385c910020c4448b88d7121e247c494842509d10c46188841d0842234a188c5f910c6246c496891311fa0a5c18845f99206235447d89150bf22482400c0ed01e6203a133c1390676038c42088170ac235dc249851103f6204423584b3019a127429b854d04f2193442b826710da21244008589104a1494447890110c2240a412c86f1249099e48b892b121e247c494892704ce108c274c3b50c0d04e60718841102e04e42748561092612cc3428d770a2207ec408852f019a127429b827f082a10b42a6864d04f2215c4248303004e0104410c505154520064988525121104e62b08d77092614440fd80e31082204425980cd188a04e4467880089d3038c42088170ac2124c25986851aee14440fd8811019a30f43238d6d04ae1144274815903320c0c62281391003330c41f88008d0b124c34248178ac2124c2c7854d187a31f4669481198b6201e12881d084f3094c13c48018146055c01e8a7682af038c2b085110a5e124c2598d77019a08cc17582f504fe0f8c61e86470af60832071c561092612cc6bb851103f614d46b28db301c637440ab47ff81e2107430388c707ee01c413547f984c6010a320c3f700e21904413896912da257c49f88eb0b12092c04689cc8c8316343fc8817104220441a0824b104a03c420e808d0c811fe60c581e9000e0d3c026459390e601c44b344cf901601c441643918baa01c44bd4305900a1fe440087ff0b26201a141c41d0cfa20d2071c5611b6635dc2888d6503f614d424984b301c6154416c81579aee033411985610a2207ec148884502ae30740dd40e390ea15842888d7703f614d41d5844f1b663594100849309660334119849d04ae0a0c0ac82130b0a066425d84cf193e00845ec84a9060a01b40e88da1064e038c1c8855f10f216dc6ff86c887231c9434e87350d82077c1c848798abe119a43ac5610a2235dc0fd853508ae114c6d98d65092612cc0668c3d10ea21e416c895290f335dc2b0851103f6033424984b31aca14d46d98875052237444224875983a20ea2bbc18d0aed212643a891f12062354048884890eb21bc2b8868d0d2619f42e9884f1252242446d891b01222b2a437c92b126224744978899075a16241a08a029093249446a88fb13ba24521c2c8f710920e12431c3ad0c0d21861da8a0290ab035c1c98dff01221b22427c3f50aad181e2c483f50c0d211622984570605210e0cd84fe907708cc0ab81ba906f109c1a246078c0e19f42ab483581e60ebc45f4685889a10046b645f98122189a2e4c26104f115de0ee810f0cc90cae19584fe89e71004214827e859b0f3c16644e9987a191c2bd8d98835f37fc0d7855f13b614144f244c7910e20dc048808f1069111e6258576888b111c13f40cd888a03341c98bd906dd11162498561096a) (ReplayFast.packedGroup 6 0x12943f840d181fa1cd43dc875113a61dfa066c777018b326426184c10fe5028e18d827e80f316342c587ee808303f41598041024a04745c0404181fa055c509402988be0cdc68a8176804314dc24e85611aee124c28881fb019a08cc01484af0336084c11f807700f2095c61e825517d60084215835500822f6464884610952058414980c3065609fc3db84bb09ca0f4c1e28da1026a020c00f82a50046028c3c487290f6a1b3404782fc81470344062868d01461cbc40c87d70f1e1b4c41185f681a31cec3cd855f0a7903162b98cb7083e1c52051c67d0c42213c32587ca808311e468e40219aee0334014819b0ac214440fd8233042601e45f58255008200841b180a308f208046b28107183a20ec00f838c814700a46bb80cd0336158428881fb0466084c03c8beb04aa010401083630522095c61e849300ee12bc24e8461095231040b080c300da008c19588b10852028c37786f50dce1bcc37f86eb0dee104419f83b509860342051c0ef018a1f743de87d30f9618943fb40418ac21444014847f1b65008606680291aee08cc2b0851103f6066c109849300ee008402081af04023594083883f0146307441d8a1c829f053c23041af9aee033411985610a2207ec014819b042601e412b8c3d095e127423c84810a9220040a7c72b0e5a1cbc39486250e7501e624985610a9a13a42bc81270a5e11e4278844480ef0984129854c8043033401484af1aee08cc2b0851103f6066c1098493093a14dc0208079097613942bc854d187a310422e85350402359422983ab0146307441d8c0111620084411814f098a01dc479844706f1053e5398121146900862b0802900f2139408c8511040200840208139938a14144dd40798ac214446bb81fb019a08cc01484af027211740008cd5054600b403c809d029e0f146dc83a882af28044fa414f8002027408c801d035e2c4a09cc0cd005235dc2b0851103f6066c249846108f2049e27f80e388ae14d203bc4c700ee000a014cd77019a08cc2b0851103f6124c24e85370966038c235852f04da099c014813902ae11846c88c7108f6204409385510a9a13a42c785c90bc209fc2d5823f0676053c1d480890c9a10f423e80ef037201b4038836904520c142ea826903ba1a0c13c87fc84530c44423888104d6216a0dcc3f703720c4411483790c5a18cc2e5865f0c0e23d4565895c845310fc1da88ed12da189c4a041b987ee03bc18282290baa07742ad867b087e0ed42e588e31a0a24e20a7c5611aee124c28881fb01c6055c2308c71102212cc136852f024e13a413f8551067615342f08277047e033411982670b9216ac17f858f08f63644014813908d6127429b814f06d206e40ad414f808219340a780f103d20adc18283110b3a0ee403886410922003441987ff12f90c162c482290baa1a0c343865f0672181c0be818910350ade263843c829f0adc0a7818904f21a0c4278a1110710ade1888847110221a443e885b012209ae2128626829f0c1440283ad1005049e2b08d770a2207ec066826b00da049c12b814e84f3166c32f804b0c0e002c4384127856e35dc2b0851103f60334135806d1076124c259823301c614bc136826704f216ac0ab846118e2204423d8029027211ac61e8369024e0cec13f83e317f5049e0368ce703f609e424e8537024e062c2714127824e06240be84cf0ff50da600e8cc2839b10bc12a80e8824f0da409385571141049e0ee810f024e230445c88c9107a130c0e6412787221a042f48127104601c443d888110ee10742fc436990ce256403888a6856f038c0ab8c71056e30f41b48002829f053c6904557928e01c442c4245848a09244a743918722284444044e38b1a138c30380ef0cc6196c33e8a11062216742c983b900e20fdc506888488fb16742ea867b0d06172c32f86070aad10f62fe843d115e203446388a30aee22a215bc4331ad509ae071815718e2124c15b826b187a10cc6b6426b856e15842888d7703f6033411984930966038c297826d04ce09e42d5815708c231c4408847b1b2200a409c846b093a14dc27984290a8e193419d83a9011209ac2d683110b3a0fdc23e809707720de431b8633182a197c3038833129a24ec44043b987720ed4439447d808211f22cec96712f6256c4178577129111f607783f70c3a062c23e86630b3a0de41da89410b5e20a230ec8f512da25344c0824b076a161c4e545ad811212741fe85d50cf61a0434185cb0c62197c1fa86070aae0de421f83b5127e3414475455792e623c4565895887eb09546c6426b8112155c04b8255042605e427188b9118e2324456880b117a20f421183b500160fd413544e389c61964331865b0d1216b433e8671109e187418846719012208c025461d919622a41248423097a15ca2abc0410bfa10f4188880d118e16bc451443d8aae213c21e88bd116a227431388888bfb19ec34185cb0cbe17f4303c18b09c517f645c88a71596223215bc5610a2235dc0fd80cd0466124c25980e30a5e09b413382790b56055c2308c71102211ec01485fd05d6205c32682b706de3074035801d0c32131c56742b78ac2124c259851101c614bc13682671aee07ec066823304f216ac15b849d018917f62b085fd01c6144429783e08bfb158424984b30a22038c297826d04fe30f42bd8d77019a08cc10645f981de))) (q (ReplayFast.packedGroup 6 0x1f40ea82b701fe07f405f8005002e05f4048878903260d542df878c83271e243cb845d090e1e542368ac282fb0e4422e87090e321c340f0817d090e1c5c2368193171d05f619d80fd06aa24f4388846b052e186a07fc1d504ce0ee410b800501fe1c2438c81e107620f84382810f02fa17ac5c7871708e60d7c38643e183c209840ba8171099605e438b846f0bd6064e0e28ba481ff001413380910f2e0ec407f83e10eb609840ba81710976132c0c987950d4a11bc13743e1800a11440b283e1042a01742c2827719f61e542378ac280bb117c22e8579042613bc02e84d706a600721f0c17d049607ac2c580ed0676181419c859b0cea275429586a506c61e5207fc0ed08a203f413a828104f607e45f685850ee203fc3ad421783aa0ee4133845708a203f405f8275050209ec0fc8bed0b0a0f8407680910eb61e5c3b880ff8496085c3a080ff1525085e19d845f01fa11740b0815d093a0bec27384b30f2a150c33c82170f0d0f8607e87090e0a16dc0878b61024a2e3a1ebc3b304d211741958d2308ae11440a1807d08be03f461d83ad04c2161418d816d0996075401e8487056e015c1ae8053017e04dc14788e904f605741dc83e101221c3438883d70e050f8607e878d0f121d041ebc29708120aca1dcc72501221c021d9c26906f22bf21d6c03b06ae010a134c07d000209a21cbc5290f550e461d883af0f750de603e800104d211741958d23028601f400083730a8e0de41ca850516650de62918378871b117c1a8835509650de60ea878706f21e346448357007629c21bcc709048629c438484211876036c3c485cf075e0a5c31d839686d300045f7433582d22c7a195c00106e60dbc1bf83e0862305a453c430582e605d40c9803c85fb03f46bc42938a820dca136c467052609b215bc8551bfe1afa135c26b09190a4e08e83f084f31c1404686c484db03f42338b0102422c0a135c3c90a2907ee05883cd03f5050e03e8001028609a60528de3013d099e22e848d06be31aa123c0fd048e04840928a88848f03f4546811d153908b654a8169154d089e0e281c91659050e0ea8791044e358c0a1422981fa08d460b81ba844f07543c8814304172be40e38afc835f05f40c587670cae1f8a0a1cb3d15f6072c59440d98b96036203ec1430a0a01f20b3c76f0a361daa054c7af0a361eaa03ec143035e01f40548001013e02940f9880703a209cc13b816708be154c2a680fd0ac205741058001013e08a41b78bef07c237ac1138a588453000404f80fd0292290c1b78bef07c237ac113cd5700b61162105c7570a361d4a0b3c45f0a9a0004284836e81530e5457d407d835e050c054800102ce075403e82070402075c1b942078a36147c3cd42018fea14943cb407d83aa0004587820110aa1e6c28d836f0f2e01f442e8cbc82cf000422f80fd18f6029404f81f3100e07442a6855304e609dc0b38b63040e15845cf815d02921cf2103cb7b08be11740b48ba1154213641938b9a84032c3c0e58b7a83af117415283cf04d106be3f481430002075c0d7809f01620f341e981fb9aea14520ebc1fb04021fa40a180a91be214dc3b3824f152a05a465b86930ba6036c04481cb03ad080605487e9049e050c6f8845f0a6e34442e685d10ba617ec2cd86930ae612ec1008c7b03aa1e4428e87e5040e05cc12980770f4a142c10582170ef5081e0c981950d622eec3f1420181521fa41278df10a6e34442e986930ae612ec2e6863d0186117c021803b0ece0d5c25f827f0fc610ac0d08c510a961f8425587c307da0f5a0fdc7e9028631ec0d7c1d50a421e420d2c36309a5050e0a18b3c82cf11740b341438002050c1b74167854a0f441344143815237c4000845f0a6e050c0b3854d034a02943cd879118ae1a3c2cc8787040e215403e87710a121e5c1d88cc8834b117c0b3854d0152000429b81d50112027c0f981d10a1208fc6f881af01b61fa43fa85cf076234ba0b3c00102ce07ec0524167828602a46f8853703aa1e6c62b86930ba634420a1c0a901da00040de8247014a059c3f48091161606fc0d282290eae03f458281490286263c29b82010fee089c2ac4229961603f41168d8d04ea09dc129815b0ede043c39d8a7b066a2b9a100c0fd160a08c42b0820d163a09dc0a48c24834b117c2a687af0346143c3c241678a6e06bc04580910daa01f40d2877a815303f429b87150e3a08a40ea870904921494425868f0b72099c13581670d7e37fc1d981df015202ac5858b0500da04740d687010e0e07dc11581ba82cf1c7410087130452099c13587150a6e0754384824910961a54292858700fa1c1c13681d50e12076c07e898d16162c140d5833902ce050c08d87050e061c040fe8c1a84db1c540ea87090a4a03f40e28b61035a0e1c3be426b8e2a075438485251679099e38a85370e3a08a40ea87090492212c34a852504021c4c2c3800108be03f42a6865304ce37fc35f807d0e0e085c0ed81a3132e2dfc5b3833902f2050c08d87030e02115431a80110e2e063434d42698186117469185b1054d099e000865303aa1c2458881a30a1e1c1a114c2010e261c7438a841f0002117c29b808918f6029404f870503e60934403854d0a121c6428d83b1133a275a100c00118e507ee606880683730c4c18a8174810f142404341af9be2093c5dc41078946) (q (ReplayFast.packedGroup 6 0x62c6358bb7023e1a7439a8c2b0e3e0d64141872a840f00fc5634201840e08043f2411b86ae0b44066811b03fa004208dc36108ba121c08d84791745046e22e8487077103ae22e80471a46005c22f80eb06c20d741ab8487051e134c08d85f305a203340fc83b98e761cdc3988c2b0a362eda168c25f187107e607e853101fa0b445b9411b88a2000407e81e9033a04dc050813500ae2542075c45d008e114400b800108be03f408d81e901420ee400d82c906a6134c0c581f901d609d413b81348773114422f80fd08ba04dc243835309a6062c0fc80eb04ea09dc0994207840e1fa428e879083d3096c6be418b84be0ee208dc45d008e117c2f9811b06a60d6426982dd08b2062c39d87350e621cb428d84bd1769062e02385f302360d4c22c8c6b01fa062c3f987e30d6a1b6428d8189000e119c4fd811f1411062e02385f302360d4c22c845f08ba134c1548c6b031611bc1f584670dbe07a423d86d088cf001c23343eb8d761ac41f5851b08f712f45db445988be11742698c6b0fea1fbc35b86db0e6e1f4400384bd0721046e2f9804708b2046c23cc3950fde11c43dd439588de11cc3dc411b808e17cc22c855f18d6286c08d81e98daa1b7c28d86da823703f44fb8a05023611746918a1514360cec23387e50d6e0e540f444679436011c23386bb0a361ac2233ca1b17ae0cec233879103aa0224683446788ba348c50a833b072a341a22ccc6b0e761cdc34e87310d8230ac394851b0012286a1c8c0fd13f2286450341f981fa117401f8353090e07e20f4c1e90312012c68385a90fca16e41c880aa80fb03f436a86cd00fa1b0a225ce030e89111e0038d06888b1b9439f806f0d8510fe39a84a30e3d09c63a887410dca1d0c34f873f0b1a063412080ef04e110f651581491461108607e8654883b1a940d186a688131e543d4877f03462a8a1fcc0c300020d4401f817304fa0fde5ff807b06dd07ae238849f175e0abc50b4107820e07aa1f8c0fd14aa292c08e89b0828703f40af81430fa50f8634f80090d85004607e819d002204ca1edc04b031a05fc3b443b381fa1b943f68986828703f43f3875500fa1ef2097c36306aa00fc1ad835f08be0b7422e8d23196a066c27a819f09ee04bc05f83790016050c3a2400b81fa002c1bb437d8292285a1bcc0fd0e621c7c396807d0e510a4e0ca81728507128c687421781fa07f40fcc01b026d07ae3a8849f0ea9050e2e38a24825f03f4358869f0d5a1aa403ec297130d011e0008293008e048c228801704c6000428981ef03f23042023c451002e35ec25d8263000214dc0e8814309d607ac67b8c11063605f4109807d0ac6011c1b282c91bd6330a023c46b08ba348c19d80fd06b2122c0998005025e193411a822f042e09bc02387e30f9e1ee42d285e30891085e22f84b50d621a9435a86b90d5a1a9c354869f0d460a5c25081a3173d04be09782170d6a1a6435c86ad0d52163407783fd06fa10741d78c96842f09bc37d87f10f9e1ee41fe837d0b120a0a10ac18f032e083c1a985da83d7117c22e8357035e00cc26b4143802e050c67b41c388e62e3a0d7c45f08ba0d5c31f84d68287115c29a8143002e098c0e884511af612ec22e8d23067603f418d817d026a084c10a81b71a1200cc0f587910fca1cc43f186b103c206bc23783b301e6070a0f5c079042e07ac3cb87ef0d6e148c1bc41c3979e09bc0e182e686f3117c1bc84710f760d6416e8b8901e6062c0ee80fd023e04845b3898b07330704695437981fa0de20f5c33b03d60e643c683e10f9d07ae0f586a50d6a147c237818b13422e3c6098ba487330cec1cc835907b61e243dc83e18a3e0eca1edc189052e301a1d9c0fd07b50e6607e83990f160f843e3439981e610741d8833b0a6e09a41f885410732147c3ca83b30f310e661d8864307320fe431c87f10cd214aa1f8c0fd0f261fac1f0c51f07b711bc1bccb8f16ea0cae08e826e842f01e419d85370e4a1cdc39687350d3a0ec428f841d01e6085c1ac872b07661ce413485410e6509a61ed83ed185d085e3948c2b052e2ec20dbc31b08be117401f836309ad05f618d817c8287114400b8263028505f60b68059007d050e04480e6825f1f8c35887e71a161bdc569865a80fb13ac07e845d0c3e121c1648132802f117403e81430656115c691837904d2005c09181d50a6a0f8415b8619197a001410b82c909160044097817d04c232241eb417d80da0cec22f80fd0a6e0eb40be8579041e084c1a882150ac606dc259851700f600b40af83f10d361c6c3708ad70e050fc6076842101221e543c4878b0f320ebc1d943e187c20eb453d43e188a2117c1308c890b0a0f5c2ed835905ba2c621ebc0fd032204cc4da8170877306440b943b387f2163424f8c970ab90c461888a728327048c07e8192842f0d8c09180fd017e30fc49e4193890224f20bec17d0e0a1c3434d871703261c4426082971569064e0bf833b0002117c29b835102ee1c3c5fe85410a8e1c6c32983f9093e08742ae86f90d0505f619d845f01da1084048875b0f2a1e24352858d075e2b442d2859b0bc6112c0be878d06a205dc3c58bfd07f215043cc417d8982112207fc45f0e121c1408780ff06a60d6416e8a9a81ff1c5c22e870d091611c454e40bf86c60d7c00e401787ae0ecc134837908ba0cac69184570286) (ReplayFast.packedGroup 6 0x1d5a122c0fd02be091216bc2d704ee005c22f80c30c1610d41e1827f06be11742c284d702fa31fa16bc0fd0246124400b846f012e117c061860b086a0f0c13f835905ba0d7c1648ae70926098c109856305ae145c1c380cf17f20fc423389b28927005c21a80c3078609fc1af860b08be1174269844b007e03345134467824603f40618017086a11bc04b82c915ce057c22f860b078609fc1ac82dd06be098c109856308ce0b5a248c01708de025c22f80c30c1610d41e1827f06b20b741af80fd094a048c28584b3097200bc2488b1505922b9c4d982d7147a119e65c810708cd0b261e1827f1a1a0b2409a4491802e10d406183c304fe0d6430584a506be117c28584b3097200bc237809708ba1244249857909a512e607e84b8894b005c21a80c3078609fc1ac835f040e005c21a80c3078609fc1ac860b01fa129401784b987ee193c254c37901d1129600b845f0186182c21a83c304fe0d7c22e849109a6098c252851106ce2fdc63444a5802e10d406183c304fe117c305845d06be124426980010a1e12862a083708927005c061800108be124a248c01708de025c22f80c30c160004248803f01ba3794249cb7d045e0d9c6344491802e11bc04b80c30c1610d400080fd01d233dc139827501d6034c0dd84818a1e020a16bc0fd02be1b0c23d86c080eb01d416b86e888fb03f41c283b90e3d11ee2e383f088df005c21a80c30c1621ac22c4467800e1aaa22cc5b3002d112e12f8172887f026c00b431988ba0c64151443d88be11742a788df01cd08be000820d045e08ac040441f81fa11745738137033e121a1fec2b10e51011e22a8206802f005c02380c304fe0fee0008dde87f31e343ad84c30f350fd607e81bb0ac614421b4c36904fd0e4607980f10d2d0de60cc818f007d0d1e22f845d02da317a16bc07505ae1b1a00bc017000233fa0fac55f0d3a07d4360430781fa0c1c173872882871e0436387830ef219bc374412f86fe09fa08dc43f0e55038e09181d90dea1f743ed83fd0cd501d603a86fd0da5021e015873f0e461dfc3c184a107e1011e00b800108a2038c1aa835b06c60d7c08d8087008e09d413d812307d200bc0608adb1821030600d845d1a4603f413383790abe0dda023c0e306c60d7c043801b0182046c1ad845f06aa0b7422e8d2315ce011c22a802f00fa0de42fa89ac808f038c1b1835f02360d6c22f8355008e117469180170a6e153412a86171b1a00b41d98caf0285021e1a380e306aa0d8c0238017000203f404380eb03fe0dbc49e8deb017e349a043c34701c6030408d836306b6011c00b84550ac6021c017839481830654097408786b60d8c1f4802f08be0d5422e821304b6097c26c803f09f6021c24082011451021e22b8001017e099c060850b010d0d1e08d80e306be0d8c1ad8355008e117469180fd050209ec09181f303fa05741008267005e0de45278a57023e29920e0c27b04ea2f0a08dc0e306aa0d8c023801709ce1584075c45f0a9a09540e040e388ba114400b800101fa03ac091811b06c2038c2458011033a04cc02b8b2680fb01f436840e381d6048c07142838a620e445af812116e5046e075812308ae27f408d42459466091452041c188be15342a581cd18ea00fc13e81728237005c023845f0382046c6c2845f09620fd42a6411b83820d641a88017008e03ac08d812308ba0a0c1a3802b07ee0fe41db848b019a00fc56043f988be33740cb854d0476084a1fbc0fd04e633aa1a3c35108a2005c0618001068e00fc0748b2704e60fda1a3c017008e03ac08d80c30002097c0b9827d1bd62ffa141c01708ba348c02380eb023607041a8835901fa057c141818b019a2984122844a850703f40af845d091600741bc8a49135e0474529424581fa0fe20e0c017008e03ac08d812308ae03f429b81c10a6a081c1a3815f072a0a0c12283f9949a0524533424581fa057c141833b07d603341a983f9087a1fcc3f186b50f721f1c3ca82450df6161c20f80f3075e212c1fd8bdc887b128c3e684bf0ec10fe65348a5514b2071c25c43eb88be03f416882dd08250a0e3ab874d0ea21d042928a6b050612f41688748877303f421e43958186117c0698563045e15321a3c45101fa1174017802d0472057413b8197031e03a42458353007d081e22f8d528383005c07581231b39046e091845d08ae117c26a84d30636097c1a9817103220dea075c04708ba114400b845f01d61354269831b18fd03ae023801701d6074c100845f0a6e046c10381c1019a097c1db818b18d60d1c1ac82dd005e299422f84b7005e29a426e85c70ea10d1e00b804701d6074c100811b040e14dc0e080cd031631ac12f83b702ea0d941fc802b068e299461583950fea12f43f7434780561ecc3e887cf08da29920e0c45d03a6080408d82071a460c2c1a8835303820b4601c817483831174243828f040207045c78b83170e0ab43df87b9053312fc3af41c1851e080407e81c105322dac5b782ad02d21d7a0e0c45d090e08045d281690ede1d9c3b587690eb61d7c20f81e1038232946a0429988ba121c147845f01fa047c61581fd026a065c01784b70506261c1a38a5c85071d5c3a884bf0e79081e22e8d2301fa2ddc5d98b910506081c185835106a60a3c2438bad176e0ab41a3811f0532184c0804283972203f45bb825f076e))))) (q (q (q (ReplayFast.packedGroup 6 0xf141e0843f000201640d08cc109fe1234119841f010a070411e845513de00c202cc45d08be136415180fd090e033409b81f90e4a1cdc615873b0a3a2eda026c02b006600d421f8017086a030c000845f04fe0d841ae836300b2014c02b8319036e0a3c02680cd00fe048c1ca80eb0426095406e854d0c32142c284808102fb01d456a40eb802e117c2b1854d0a9608ac220407f81fa1174243813703f21cec392873718561474532404d8056005c21a80c304fe00cc0db8d7a8057005c21a80c301d600ac04b83c704fe013400b802b012e1162026c319075100ae00b84350186117c015804d046a01fc1178123078a142c13f85d90a9a098c2c28cf702fa084a03fc235018601fc5ff422f81d6006c07e804d046604dc0fa802b087e08bc13b826300420e541fb802f18ce0bec3928c2b17ad08be075801b009a08cc0158235087e005c21a80c308be0b5c2ec80d30a9a08bc6f0827e845f0a4400d80fd026e07d413e837906ee1ca4426822e86f30d6c22a802e86ef006c07e813703ea0bee23c89ea85af00041b885410a2109f607e813708ba24cc507872918563184505423388ba36546d1422f81fa04dc36087250e6e30ac0f682c91409080e5108a23038e28a20a8c01b0406157c23c8bd70885013602680010056175c11e404d805603ac00d8017086a030c22f80fd0a2e0f0413f8513024601342a6826319ee16140be85350266176a026c0c304aa08bc600402b81d6006c00b8435009a00b401581510466145c00b80c308ba0f0413f835b0a26048c60c837a84670544026802b005a03ac21f8017086a03f422a823b09620fdc0ae8179032e08cc6db8351095108ce22e848b0002020400d80fd00ea0e1436087250e6a1ca434e884d03be0d2c6534151809a00ac016800102a2142c2588bf309022c520a8c017086a030c22f85d90a9a154467b815104fe36ac0b0c3c50a21054607e82fb06a20de4327404d82c203ac00d8377009a050400b84350002117c22e81dd0466142c2878151091a020c58a8c670a020d54120ca3d05ba171a119c017086a05842ec80eb00360ddc22f854d0aa2098c67b8233132a030c1e2858504fe132c0db423388ba122c6b2815082c3005c119816101d6006c07e845d02a2048c099848b199908ce00b84350186117c11983c104fe0d541b382410a26158c63a855319ee342401f4241802e117c21a80c3078209fc1aa8367000214242a8854b04aa34042c284cb007d08ce0008081009a01d401083b882c3005c21a80c304ee03a40b08195007e0d5413f81db87820f1428a416184fa31d400b843504ee03a40008081009a050407580c308be07740a883c504fe05f42c2854d0a1201d41dc404d802e10d407e804d02be058413b819b01d20de40ed8225878200820edc0c304fe0d44103404d83b603ac00d843f0e821d1434f86e507c2077c1de834d044a0ddc38f8189046601b402642338e3e1d1422e89c700e21d2c286848d0ea611cc4d742258002020422289c683bb005c061845f0ac200845f184b507820e220b0c0eb0036005c21a845f01fa11740af822502c2188c139827b0aca04cc2a68551002e2f7c01083c50b0a36ac2ed853483b703ac00d8391087e03f422e85370d921b3434b86bd03ba1b0c0af849d044a1b1c0ed822104660584311827b0aca1b2c09986dd04821b042c485d5031231da119c179032e063c0cd86c10d16199436c422581fa057c00b8435018608cc63a815b04ee063c58a819b01d200843238207007e0e2c5f241dd8d9a1a5c1a686bd00360e4416b83770d82157c0ee822486ef030c00080fd03ee107c0998b150a1a2df216bc697030a0504366834d00360e4400080810d8e0b5c2af86c106ee2b9c13d812318ea1b6c365858b0092166c69c437784fa064463a8774844b260c11242d781fa26ac4d381ad13490b260e281c709bd09c60e28650844b08940c2804b13520e644d542458f2e11cc3c44203803603f422e8487026e1c9439486c10d3a30ac39a80090b2a28145078663038a16f452f4151803603f422e8487026e054439486c10d3a30ac00489ae82a31174243801b0abe03f41bb40eb848a080c0a88017086a030c1e1827f06be03ac248846f012e117c3058359087e03f429b82c918ea15442a98cf7007e23a468f83ff04e10b260008081086a030c1e1827f06b20d7c305845f01fa09cc13e827b01d20b2401f8ae711d2099c0af847d081e1112122c20302a2005c23780970186117c12280d30816311a122c0c30002320a101c0eb0922005c1b3851482a3124400b846f012e117c0618435078609fc1ac835f000200b40178239048a12cc0a8823d18ea02141b3855282a3005c21a80c3078609fc1ac802f048a05441af845f09661274016823901d601e4248846f012e0e4419d860b087e098c2a08213040603a401f818b09760b5c20b8d0f0fde1b643e783eb0f8d105e1c886b70d2e1ab435583eb877e105c13442d78d66343c3f54245802e10d406183c304fe0d64017802d0472182c07e824481d7030c00b860b086a0f0c13f835906be03f4075802d005e08e4103824587ee12a40ae40eb802e030c21a83c304fe0d641af82070922005c237809708be030c3058435078609fc1ac835f000203f422e815f05ae134c07583950a12020412280cd07d6119e3a48751097a) (ReplayFast.packedGroup 6 0x49c0404139805601740b2803b002e00b41e183c700360f141e0845d009212340fa89bf024e1154288405d802e00b41e183c70036115c1e283c1005603f422e805d0272065c09b8c1901ee121c13a845509fa0a4c3b6849d0d421d7c3b286c50eb200240f2413988ba12340bc8139031e0edc27f83f704b212740a8417988ba123405c818f09fe049e23c8c2a80bb005c01683c3078e006c1e2802b0092049c0bc805d017211e4266803d01fd05e600b802d07860f1c00d804903ea0f1422e848d141e141450d413988ba12340fa801b007626fa093c017005a0f0c1e2845d078e006c024848d00560c2c01e80ff0e4202e402640ff88be117469f80770af2115426940b98ebe1dac239872080bb1cb439084cd185501261e183c501fa117409b8c1918a6121c13d83e8805b03f402e8455047600b402481390186117c07e845d09ae13546018351042a081c0ae407b82d22a22024c01700ba1154016845d018601ec30580fd04760124245407b805a11ac02e823b08aa00ac07e803d02ea01ec0668a91153e2a9c05c83f702ba0a040cb81d1158e071c352879506561c9205cc56100b901ee02e8455002e030c219827f00f60d9425883f70b0901ee061801700ba10cc13f845506b2005c21981c10b0900b602e823b01fa00b4024c197024d00b602e817d031a012402e823b08aa0084015801708be0edc0e680eb003a00640fc802d19c231ba016c18d076e017422a8049039a008411d802b01d6007400c81f9002e030c22f802d04fe10a46c68552805b117c16e8021005a0edc02e84550476007400c81f9019a0014015803b002e03f429b833b017201ec5f480ff040e05741408ccb011208742d283db0d421a940878a9a81730cec22f82dd005a033400c8005005600ec06180010a6e0dc410685451b7602e40578213039e05e407f840901da163411183db0b4a166c3448cb70f361e1469c87ae84471a8c20e8aa2843b1a242e58cb70f362b2c3ea41f9802e030c00084330a8209fc1ac802d17fe01ec1b841cd805600ec00b80c30c1610c400e827f00b20d440e68247051e00ec07e804d08f214240fc87170d6a1f1c3dc87f30fb2109c0ab8587076a0a5415a41f988e20a643df41cd802e10c42c2418d8092017422a802b002e030c000845f08ba06340518d3f09ae13543058541003a0dc428481cc814700f419780a2831b01740bec56107ed058665b856f0e321474384404980ba08ec22a80fd0d3a012409cc18f024f15840ae40498e6a0d3c0c6802b0e0214dc39080490b4a1a242e581270a821ccc20d8dac824f326c65b873a81032a740b48ac080bb008401580c301fa14dc0cd827f00ba0d6c65a835506be00b401e823902ba127427384f102ea020413a821719f603ac106869d0e421ce4395872702fe08741a4408180ba0084061819b04fe0d6c0168239010200ac1aa803d01fa32d40ae84e702ea13c424e8537045204d467d80eb0d3a1c8439c872b0e4605fc111834881d700f412381388103030c0cd827f01fa00841ad8cb502ba13c42738123024d0176061819b04fe0084015845f08ba02041fb805d06a200f469f84d70b0a36342a6405d8042066c04083f7005a01742c2845f0c2e153202ec02b01fa00840cd8081005a08e40ae818f0076065c1408179018609fc00b845f08ba14dc10a84d709aa182c02e8ccd0452073434e87390e561cd43918223093e0d22040c45f05fe12ca010c02b0186117c07e845d02be008425784b1033603ac0b0808104fe0e3401e84d700ee34fa0b0c08102c103ae01080fd02be12c4075801702fa07e44678bc902c107e60be802101fa057c25880eb0336005c061845f04560d440fc82d90a9635ac2a8422b805600f40ba802101fa057c25880eb095e005c22e848b006208960918ccc81d7005c1e180ea806300c400e8c6b00760734390873509821cb20fccbf50605073623c804c8337005c22f84290b8105f607e815f004212c422f8519032e13a42a689f102b5058607e815f004212c4061845f03320d7431184e904fd03ae00b80c308be0d6467085c104fd020607e815f044a005a010c0fd02be020422a819b0c46117c2a8801706ce0082040c0fd040e057a02cc0fd0505013612389be80631174245801d01fa00c423c853116e500c622e848b007630ac560402b82c200ac00b804d0062020422f80c3086a117423b800101fa16cc4ef80e919ee0d9c04b84d704e609d40668c8316fa06ec0be403182c2013404081cd005610fc00b84350186000422f80eb04fe0d841ae836300b60a3c0fc80310b66277c0748cf706ce025c139854d00b21014285808483f300ac00b8435018603ac13f835d06c6013407481c1840e0fda075c017009a03aa0b0c04d0056005c21a80c306ae09fc075c39d0b65015602a827e80bf09fc1e3806100be06746864081809a005c21a845f01d233dc12a855280ff08cc28a405587820582026c017009a10d402a82631bc10156015803508ba005c02683c3054610d422b8bf5078e0f141e080330726030c000845f01fa136403f8d0d009e015424380cd05fa09ec0fb81c1189a372403a8af515ee2bac5728add15e62bc40e38c3680ab00ac03f8055002e013401a845f0066117426c84570782008427e407f805600d422f803308ba136400b804d078610d422b8bf5078e)) (q (ReplayFast.packedGroup 6 0x1f1c38787b10f8a1f2c4c384210b1a03e4212804107de198c1558648819300ac03b804302de030c051836304fe00b4071820c80ef012c00b80c308be1174064827f005a03fc03b82531a7503260108be308be03f422e80c909a6135c2bc8bed0c7e07440178143015f02bc50f40c988ba02fc1af836309d60a8c147802f029e01fc057c149144901fe07e871f0e8a0134123815680bb00bc390847b0e79015602580210056005c061845f08ba05940ae804300aa01dc26b827f03ba02fc1b1835b005e0b740ac4055805605940ae8043002e030c22f805504fe10a421988e101aa005c02dc433085230f407184fd04ee032202ac02b02ca057402180550096008400b839308ba11440ee805b06b60d641ae848b003a03ac38f872d0e6a02bc26082f7144d016e02a845f01fa117416e8173005e016c1b0836305460a3c03f8ac5029201720aec16500960084015801701860004218827f075a0d5c1a8802f02ba335c0b9415d8186005c305835106ae0074010802f00560eb421881dd062605660a78ab90042052438f89bd023a2a6a0a7c0fd143d01de218843309b1012e01580170186117c0a7804b02ca01dc2288431085210cc02188e1187a360c06ac0cd157501de0008cd70056012c0b280c304fe0eb4010814f00ee0d5c1a8817880ef01dc015804b02ca030c13f83ad004207740a780d502ca0eb43a484c1157501de015804b02ca030c13f83ad004207740a7807702ba05641b18179805e05ce5138169153505660b283ad02b105760b283ad06b605663a880d5815e015203bc00119ad012e0008cd7005601dc38280210e7a053c00b853701aa114420a8431085210cc3b18c3d0ede093c6c18769019a061c1a085730d22166c32f84e108d603f409b800501c6012c350819d026a09d406440d5804201dc01580c304fe077406a41518ec21da425180fd015e2a3a06ac3ad0e7a03f454580af82922ae203bc14f0232008401580170726030c22f80fd08ba05d40c8807b02e609cc13a826104a601dc09a802d0aa6158413f8c3b0632015c00d803d061631445f28487075200bc284850b015e03540ae8dd914a2141452b414f8056005c061845f08ba053c0a8843104fe04e41ab8351004200bc0ac415d81fa261c5208a2e82b328a42828a2282a3053c01580c302a209fc077c0ef0059054622f845d09a6136406180fd027207fc5f6893c829f00ac00b80c3000210cc2bc825d04fe053c0c88c8902e20f5c61d831903fa02741d4414f8186005c219827f08be03f422e814f09ae083c1af8363042e24f20a7c02b0186005c219827f075a00840ee825d01fa0d5c1a88313005e104c0a1c2030e81050639f86c300e61d2a078c0ed01e21afa09cc31b034a028a077c01708be117421880e301de0322090c3c1162d040607e826d0b6e022c17386db0d9a07240e281c281ff10c421984d281ef007405f8057035d03be12984d881c7066c118802c819308340164083884e036a040c03702e901ee07e8191026609d40b9405581fa01ec548404787860d8413f402d802e117c2148d9a8043005c061845f004200b40138023008e0f0c1b08080808f00b40cc80fd008e015404180c905fa007c13d81f717be0572064c021005a008c013804700b60154041804f002e030c22f845d078e12b413f84310866066c064845509ae03340938ba28107089400b4055804200b4023805b004e008c00b80c308be117402a8487078a020613f84290866066c2a98561146d0156010802d008e016c00b80c308aa066c02a404781fa11740238083026e3064040827504f6048c14982cb07d1020e010802d008e2efc0648053002e030c22e80830916123422a83c5033609fa041c04708be020c1db83f70ac201da041c021005a011c5df80c900a6009c1478023002e030c000845f08ba038c37187290e5603bc667843304fe0f041e283c701061cbc09386c100e20a1c57740ef804200b4011804701c61b8c0778bbf0192014c0138199002e117c22e84550a02132c24e854b1b56053a071c02d177e03240b7802100a6066400b845f01c6115428084cb02b2152c0918dab0a21038e010802d00a6008c01380170186000422f80fd08ba333c219827f07820f1c041838500ea081c58d40c981fe05d2023c021005a005c1c98101004200b40118027033200ac00b80c3000203f422e8537075a010c218827f07820f141e380830242032424680e3070a01d428880471635038e0008083051e1b8c39786c10e521cac038828715de273c07182b1065a2bb2064c001078e0f0404183c507560a3c07e8137183203dc024808108d601d422a84fd116212740a180e301921eec20187bc81c704e457040c99162104411080c901c61714143859903ce1f2209cc16915e1048601180010106009c147814101fa37cc3b0875f0eca1dac362828700e22b6457089cf15d200343908ca1183209c40f8875a8203009c14780230332050422f80fd08ba0b4c03183571b0e0a8c26b805d00fe1d7c54d80810e42122c026812102ad020607e845d026e3064091848680ff1174151815100fe02041578169152d02060b48a9880ff1ee426087b280bb270c5488a9f155e2ad408e81010c26353a016c02b002e00b422b83c1078a0f1c1e1801b00ba04e403f808082a305a44dc408182ca00ec07e81371086) (q (ReplayFast.packedGroup 6 0x33f42008cba81a3119469180d10549038e4ff88ff01c604945c0406d87be01b207cc2f505d609fa078cb4101df082459840eb99de29142c084d704ee319a071c11d11fd035615182a7074e2412068c2bf04fd03260da8212815707b405540b9886a025c07340a3878e13ca041c3c500ff0d742794079875e318a02dc1f100b501de192827e80db0f6413f405d88722c9a02dc1910265014e00b828d00a5015612685f080a71144167404d844e082a025c1e3030501061278082805b0d6c4f7402b84b62c22012c463059500862158dc0802f0f244c9400d84be096404e400b81fa030c00b83930016113c1e083c5078e0f0c28a8041061600340b280211bca2c5465583f5099a05c40fb8e011b2a049c1968d0d03ea286c5028a0f19462852010c00d0082005c00583c507821454010844f03ba0f0c22b83c7036600ac5df841f03ea0092015c45d00360bf404084cd090d0096119841f00590036020801700160f141e085110ac61454010844f03ba0f0c22b8bf5078e0eac061800108be03f4012873d0ed61b143af81ed00561d84180830905b200340dd806d1bb61a841a68185194d00363af86c5018603f40fb8d951a1a1c8405c800d00b900ae00b800b078600943af83c70d8a0f043b283c50a2a113c22b8bf5018603f4143802b07ea07dc6ca8d0d159a1c82015c01700160f04012876507e60f0c3af8287078e1b141e2876b03da01b40d9862f000a003420f8720804b010400b800b078a0f04288856300560f1c07885150042113c0ee83c308ae2fd41d580c3000203f422e8537009607dc0dd841f00da0484002801b05fa0674235848718a2084c25d84c9047e0094029804d04a201543a3870f0f921f343cf817b196e162c03b405580aa1efc3fa805b0fbd01562c380550e1a1d143dd879d196e05ec03bc1ed043217fa02ac0550e321c4c02dc1ed11b901562c38427196e0d1434787db0b3207b4296405381e21afc36686d30cda1b7c41b86ce804b0094184404d809a02b42da85bd0d1219cc0b0852d0fe901360ef81ed0f2d012e015801700160f1c07883c3078a0eac2278021018603f422e848d1a1a01341cf82b903aa05ec0298079024e015402587010e6e1b04392824b03da14b404586751606051c19c404b81fa0084005844f03ba01740bd801707860f1c1e2802b00b2016c006804a80bb0df44fb405b83aa1afc08086c880ab014c0058017073e0f1c22780c31a1a0f141e0851100420f0c1d5802b08be117425d84d50a861dd402a81270e521cdc39a81ed0696197202ac1d508ba123417d800d13a2040438640538016005c1cf81d500420f141e1845d091a0f1c22780c31a1a077422b8bf509f2140418f81a1060207d401789a913d61abc1228724809b005c00583c50786117424680410042113c0ee84570056000402680530a02068401d8cd7092d014e00b800b078a0f04288800108be117425084d4809b00040058457089e010466b83308097005c00583c500f200ac1e380f1078214441e183ab0e1a1ee43dd86cd049612fc0f6852d0f7e19d42a1833904321e72020c01700560084005844f03ba0f141e085150a2215542b1804b0786117422b83c70002117c0208487091a36540cf8d83042615e426c816f19ae2a02020c1a917ea0e4c06180411a1a07dc17e404188ba0a8c07e8137009a010c0b28ced00f2049c0208a171716040c5b8404181fa04dc22e82a300a61c7c3a2874b00820acc143810480a703f422e82a302922db44fb8b5d16d2052c0a282af0e1a1ecc36685e7084a30ca026c0fd026e0b4c03f8127157e0524546404b87861174151844f08ae2fd41e383c501fa00f400d8233026e07d403f89c1029226da016cced024e27aa005c0550096008400b80c301fa1174016860b086209fc0ee835706aa0d44017801d09160a3c0058317063602bc03f400b88ba0d542458357003a002c0ba87210ed21d7c238804c80170d4422e835509160d5c00e802f01860c546af80530e3e1d14005869e80a7007401780fd130e014c1f887350e521a7416a82b11929014e00e802f08f6046a016c055004200ac00b807700b6014c2148433005a30f402e804304a60c1202ec0fd02ea1cf40668a9102922b12029c0550096008401580c308ba09fc0ee805306b20d7400e848b007a03ac0ba872080a7117402e8043007a30ec182805700a6122c13080a30e3e119c02c40a388be090202ec45f05ba05d40a8873c80b701dc02a804b004200ac061845f00b609fc0ee8363017e0d6c01e82dd02ea017202dc077002e114402d4077802e030c03b80a306b609fc21980ee814701dc171804b0056005c1c980c308be117407f84d304fe15e41ac835d054603dc24580a3044a316409389bf15660a2455640778976012c010802b002e030c22f80fd08ba2f8c03b83470146032407f84d304fe011c19d831900ae014c147848b01aa0894071854101a20ffc3a340e3802e117c4ca855081a3117424584bb004200ac000845f181615441b8806902460dd4287807901a203e425180e281f31c0c3a487450e9e1d4c0768425077609a206ac45d09160a3c0108be3005600042a1854706e201a41ba80d5020e038c38f87450ea21d540f5804081c7008407e89871366296423e8a4b14b629540d685dc81ab1174245828f08be03f43a3872b0f82) (ReplayFast.packedGroup 6 0x122c043806f08f9012622f82e105ba0f7c01780c305ee00041c38b7c806303f40af835d0036355409b80c0805f117c17083df05ba002c061800101fa117422b8bf102f203940178de902420e045be8085078a032c2cb82f9003636f4119822901d604dc27c8bed006100be22f82e107be05e40728bf108ae0b74005800101fa11741bf836f078a14542888b15046e33d40dd8c8f095607dc5f6806109ae00c2014cddd0f190096005821100021c2c00b800b042200041bf836f0f460f140ea85110f0e08f43be80710dd9005e061800108be117459a8187002e05940128029045a00bc16e84d709b20d6c2168ddf04fd00be00b8029045a00940c38b35001600040108ddf02a100a601280c3166a00a41fd80768053009400081870186005c0b28c4306de2cd422f82dd007e0d740974025802e05940c38b350016000422f80fd08ba10a41b3802505b200a4021803f1a320d7403f84d901460e74073827304ea165c09081bb029100a659a8187004a0b6400b800b0852020c1b381650002117c07e845d045a135c26c835b014613cc2c0827304ea00a40dd8511024212ac2c84029830e00040244025830e030c21483670002264400b8b3508be0b7430580c704fe2fbc1cd802919f20094017810505fa09ec0fb8049810a34a4077402f8186343418389ba804b2cd40148cf9030e030c2148001002e031c13f8bef08be0b74305808306ce1174243848d09da0094119804900c6021401780cf01dd00960058211166a061c061842906ce000400b80c704fe0e740ea8165005233e4072845f05ba11743058083090e132413284ed004a12345f781310036084c02f81730c22032c11a8a6d0282059409e87750f4601cc3b941738002048458d80ef80ea29b2014cb35030e030c005842906ce000400b80c704fe0e740ea839b17de117c16e860b01060594108845d0052360407781011a3613f42468107006a09940b981310ad2084a0b9cb35030e005c06184290106117c16e860b08ba03bc0b280c704fe0e741cd80290202346c246800117de0d9c07e82330266021413d8d29029301d456f816915d5041e07e8c9d0036041a080c27703423272077cb35030e030c005842906ce000400b80c71b02117c16e827f073600a41ce81d517de182c04181650422117424380ef006a099459b8127020a27cc17e8b7d190607dc03a8a2c81df117424380fd003604dc09381f5141d031e22f82dd186a0c4c11640838852030c22f83c504fe020c0a88c350459020e0618429078a09fc0b2845f08ba0b64041835b007e135c1164017830e2cd4005821108be03f40638017085203bc16e8149078a040417b81848293031c0058211030e005c59a845f01de0b74670879d085203f43d58173020213cc17b835b1aaa057c3d4874308da05245b24173830e005c00584290422031c3ae839d148a07543d787870a3a2cf2077c00b0422031c0c38017018610a41b387a3000226441c9875d166a0c2c01084d10c1606e43cf87af0f3a09fc143839b078a2de45ca8b991a6a1eaa00bc00b0422031c3ae8187166a030c00080ef002e10ac0dc8dc304fd005e0058211018e005c3d7818701de075c59a845f08ba0b743d0817306b2063c166847f0f52134c25e8b3a831f03f417982f1030b057c3a18a430293052452c4173818e002c10887a10f4a061c07781d70f3a0a5c5994017830e03bc0eb800b0422031c3d2875d166a000422f80fd085a134416e87a106de005c1e5879d01f20bdc14b898702cf057c3a140ef8016084406387a50eba061c59a800108be11743d580ef085a13446a484cb05ba0a9c3d087a906de005c3ce8487052e11b45ce40ef8016084406387a501522cf2063c0c701de061c59a845f05ba0f7c0c740ef818e06140b9800106de03bc3b7853b0eda14240638767030a059c59e40ef830e2cd4215800101860dbc0dc812e818f06140c38b3502e6002c0618001072610a41b3899101de031c18580210c16065c0dc827f17de0e6c1ce83c5028607540cc8b3719b60ab423c87bf0f121eec6ec851d16fd066622e8487091a133403d80810035031e005845d030e2cd422f82dd19c20a8c0a182e302e600041b3899101de0e4c5e080c3030e10a459a817b0016117c16e8ce1033209fc1e2845d05c62cdc243848d09b604640cd82f9094e031a0cdc45d0186061c214827f078a338459b848700020d9c4c88309095614420ccc45f05ba115c0c64185830e002c2168a4502e6061c0058001030a0d9c4c880ef033234640218a7e8333030c00583670042134430581978ec21d94143875e830b061c005842d166a000422f818f05ba13440c2819717de05442be41978ece000413c809f15f5063e59a83fb031b002c17b86f0830f05c459a418584c633dc1938ce48307002c2be41718002117c0b8417d8016030c21583e682f7002c523417980022fbc1ce8b27013d05ce0058b3e82e30dc46a3837282c330f421b8dcc80ef0c5403b415d86c600fa0acc06b178d054624c82dd05be0c4c0364145828a33f2092c515024a14420a7c27f078a370a0a5c03318fd051e65d814588b636220a1cb3304122d1a092c2370ad5046e15d806d05b60bdc032404790d6011c151410784ea04ca082c0fd026d0196435806518f209dc636410385de0ba2080c49505ea0bac27988e081ff)))) (q (q (ReplayFast.packedGroup 6 0x1042e986930ba218a42e785990b9a1884218802b0eba0c1413b84510f42016425e87a909fa127427f846b04b21e1c2c3824f01da10a43d38415002e071c0df85710a721eb4016879f0a4e0cf41f687ab061a0b944e5847f05561e7202cc00b042200ac3ae802f086210d418282590f0e10cc3d780010ca6093c2148415002e01f45958693038a174c020402f80160844015875d001a030c22e8d490f5e00bc13f80670f4202041b1836100ae1ea403d84bd0e4e122c02c40818016084403387a100561d746a487af001a030c000886b007a1a9c06e818b012e0a4c68687270e161ea400384bd04de11ac02c4067818600bc13f800b042200ac3ae8d490f5e00041ab835505a21a9c3d48653049e109c5dd80d90b4900be005821100561d7400b800101fa0eac1e383c507861c2c3d5879d03da00bc3c3839d00ce020416881990d4e006c3298cdb001204dc045812705922762033c00b042200041e3802b0eba0e741e0800d0186117c435814b06e20c141f38273004a0b742cb8120805f002c108802b0eba0964017402b801a0594015809b00ba0e740ea402f878a0f0403881d080570594006800b0422030c01786cb078e00ac02e8435017209fc131806680bb030c02183ad086209fa015c00b042200bc365878702ca003400b81c5021e00ac393809703fa004401d402f801608443c38165001a005c0618001014e00bc04e86d701ba35cc1ce827f00ba019c0e38169176900be00582110f0e005c01781c5039201ce2838b9280cf002c10887af02ca2cac59284bf0f420d543d4405d88be30d418a835d007d00be00b800b0056141c586402b82d2005c0058507164100360058211000200ac02e80670b6601cc3858653017a1e1c045800d02ea0c443ae400d801608440398067018600bc218800d062609fc1e087a30c162f6c01580010e1601742d98653017a1e1c045879d002e29ec0b881c700422c1c143879e817b01740ea4067805e0124015800b0422000459380bd00ce002c02e8ba7002d02f6000802b164e0174046c06f0107075402f406780020234385405f9bfe0adc36a405d805600bc000805d005600bc21880c300ce3434305845d00be0d5c1aa81f5091608940414067805e10c40158001017a0274074827704ea09cc061860b01fa04cc00d835700ce09fc0dd81da817b00bc061860b0056017c22b835706aa006c05e81f115ce09dc6be40bd8036117424581f5190e020e09389be80bf00bc21880c302f209fa026cbcb02290036015804d017a114463f800d005e00ac05e835306ae006c02680fd171a07d44f3845118fe005c02f8083017e0e4c018400d97da000400680fa817f00bc0268175017a0c5c1a9835702ca00ac18580170016084402f8083038a1e1c4cd8142809b013405e405d80ba027a05ec02f0016030c0008049071e301419940af80020e3a051c1d50f0d02363d2808d0ca501c60f78514809b00bc015800b018600042288457009a028c038832907520e3a041c01b00160844000806f13c21c2c3ce80090d4d01c6026845103050136017835502fa005c005821108be117426a81770bda075402680710f0d00ae017800108be117405e843919ee31fc072802b012e30b4057808302ee0d5426a40af817a00bc21c8c7f015d02f605e8a81005e005c00580c308ba05d426881b9099a0c8c13f83c707a20f4c2438c7b00be01343cb82010f2a1e242368b4c817b2a04057c02f002e002c1088a8714fa08243ae816915060c4c0318170810b005c0058b2e8107030c22e827f06660f1c1e882a480c710ac03a40498002338a017c00b005e01c400b402f805e002c108845f01fa012416e808300ea0bb4175806302cd020e024845f00ff0f7c170407581860da2031c45f05ba03f417682eb015d0126005821101860004024865300ea0f9c031842d0f4a1ebc03f80850f0e02940488525163101fe03a80c300160f9c216807e80eb002c108802f1bde01d421980830afa030c1e3827f08be03f422e84d71bea083c1ad835f0e4e02fc123828f05461e740ab89be810710cc0058a4480eb00bc6f783c7001608443d080010092194c21287af0106093c0ba8bed010a12ec3c3807d0d26174c03a8069017901f600582110f4e00042b98bd10a7214743d687ab0a120dc203ac0890081012601780c70002012404b8372805f002c108845f08ba01d405180c109b200bc03e87a0818f002c061842f07cd0306000845f08ba05d40068dec8147002c0008cf7013e331c04e4087802e002c1048b54810b117c22e8175179a2fb46da84d28107002c03fc2110f42117c22e84d900fb2c945414075805e002c10881d50f0e013400b4073802e002c038c209150d01be00b800b04122bfa031c00b01861802017c02f00c3005c00582091695017e6a28c228093000442f8be6806337fc0e282b710c900be22f82e105ba002c10880c301fa11741ef802f04fe040c4cc80f905ee0d6c1ae82a300360124067803106ce017c245806113d203c4071872680c3002c108818d0f39017e00d800b01fa11740828b8d090e083c0918ae704ee2c542c18075019a29ba018c0c3019e09fc1ae801b01fa057c22e82a306b6002c000836f164e01f41d9809f0062048c284850d00be04145738b8d041e35142be8dff019a29e202fc01b0186033c07e815f08ba) (q (ReplayFast.packedGroup 6 0x1bc0ea81c50f3500d600680c3005f0dfc03b40258046001c006800b01860094017807702e22fc401087b90f8e0a3c078828706fe1f62017c00700160094011800d002e00040be838f06e20f0402e809b034e1e52015c00d0016030c000845f01ea357c1cd838e804b008c003800d08be117402184d70f9e00b404380590189008e003800d0016117c22e802f006a01bc01d804301ba008c2c084d88047001c01d845d0046003401f81a1008600d403780c3005600bc13f8025000236fc02a848d197e0f240388d9c80ab00040f480a1016e004201dc007006a01bc061800d005600bc13f8055073a00ea02ac007006a01bc061800d005600bc13f8055064e0e740404055801a001c01a806f005600bc0128023018609fc0fd80c308ba09fc00080a11b3a07a414081ef04d6346a011c007001a00d403780c3005600bc011403581860034015802f04fe001c005800108be117402a830b006a050c07a815302fa0dc202ac04b002e07140448007001a010c21e854f01ce021c12d83f8806b012c00b81c50112030c006802b005e09fc005800100aa0e4c1b98bef17e20f9c01a81d51b4d00d600680890202009422e83271a360754246805f006a041a02ac04b052a005c0e2808901860034015802f04fe0094003800b00021174020829d0232035c021803b17de2fc45ed81d5003e123407889e90f11012e042800680830714026403b818609fc003800117de027c046402f801a00b40248042805b00346218001086a0dca012c00d00020094016843518860dca016c00d0056030c000814e80570d540ae4025801a002c06180010086272402e8077071d006661d827e800f0064006800b0422000422f845d000e346401284d9064e00ac3c3809b071d00ae0058211000e34643d7801908ba117c01284d9001a0c9c0be87a708321d740618cdf036e09fc1d5824d09aa12ec00b802b038e06fc0878bd10e4e1a3c0c98599072d00ae0058211000e34643d7801908ba117c01284d9001a0c9c0be87a708321d7401a86a702fe06dc66f84bb0186000402a851d029e1eaa012c0070002097c0158089004a039a015c00b0422001c00680390f4200cc3538343000200ac0e98d9d03d21c2c09187270f560624223402b80160844003800d00721e840198d190f5e006425d80c300021e1c015886b005a09fc65f879d073a1e942ba8c8d089100b60058211000e34643d78249001a00e43d080330d4e0d0c07984230032117c22e84d30b0e12ec1af835b0f3a0b743cf80c70f4e0fb41348079077a1e9404b86ca8057001c0008025886a33fa003c00b0422000400387af004a365c52240258016084400387af0002194c00c800d002e030c3ae804300760eb4193832f0992300c0be8cc50b021ea41d587a70f0e09d413b81810836089c00582110f0e1d7412580190976005c00080fd01b6173c2e885b90bde05ac0df810f0e4e00440998c650e15001e000800b0422006400680c30ada0094015878703aa001c02183ad065e09fc01687a5013e0f4c054402d81860064006832f00470e7413f40078002002c1088653001a0094015878703aa022402085cf0b72174c127858701da006407e825918f605b40e88d7d013209ec09181ef0e4e1c2c3d58773077e02ac0258c29000e1d0c37686a70046056a015c00100160844329824f084e15b400c84bb001a005c061845f08ba0724292851d00821e943d585d3078a1a4c09c827f085201f2012c00100160844329824f084e006425d801717a21a4c2e98041011207543c381c500e50066006801700160844000802b0f4a009400c80630afa1ebc033802d0f0e0294292802e80cf002c10880630afa1ebc01587a500ce02a429281231b3a1e1a033c00b00c615f400c82110f42003400b806701ba2eac3d78b25097a0a4c3d440678016018c2be821100321e840128b1f01ce097c59240638056000467f800b042200ac3d2801900c61e1c00680670f5e14940128017000202940174067801610ec2bf82610085018e006802d01be075202cc00b0b0635243fc40198016084400c878700c6016400680c300ce01dc0454067805600046e14063801608fc1248ce50f5d0166005821100321eac02c86cb00561e943c3851f03c20ec400680170186000403180a5007200d43ae86a701e601d4045817f00ce01dc03f8772811700ac040c00b015d01fe1e680b11ae901d607e8b6102d22dda033c58b035634b2031c00b042200ac3d280190f0e147c012802f002d0166005821100561e943c3851f004a005c00080a7014200be2838b2280330094005821100561e940068017000203f40178039006a096c0ea875d0d4e339404a817f0f5e1c2c2c3824d03a235f409181ef0e4e00643d580a90ee6001c30181ab13f500be015802f000230840ea402f805600040068259075a075404f806306e500b6021825906090096044802b001a030c22f802d005e016416e886b06ba09fc03a8de9004901660158001011200b400582110f4a0034061807717de1c2c04780a2805f117c192807e805b002c108802b0f4a00340618001071e0dcc1f380c71886194c182809104b21e1a015c00b04220004015875d005e10c421484350ca60c1413a82590f0e00b4044808b0d9601a46e2402d805e00b41d18af8805b002c108802f08661ebc00084350ca6) (ReplayFast.packedGroup 6 0xb7417083e305ed005e192807705ee0f72007c3e5001e126c1708bfd053e0c746b0400f87363572000c06906fe14bc1b585110a2a182c2b181bb050207dc000848e800f126c5fe82e108c6058400383090aa2152c2268257001d001600283a914c5000e0358002802b2d442838b388003000410f4011800234ca007c0011a49003600084608017071c0e58afa80132d4c2828b3a80070004001400785be2ff46b4400586a2101a000c00b0186005c0068007009600840b28005061600dc007806f038a004400083931336050c6af83c703aa006c35287890d9200240164001801a001400580c300020e3c017836e8023012c00b8007001e01bc0e28021001a001401c830b02ca002c06182a90c162f140a18d5f07a2020a007c021001a001401c830b02ca012c003800b0186000400782a90c16029404f81bd07a22f146af8142801f00340108005006e0c2c01981650096001c0058de70286003c1c98dd90232047400e802c801f00340108005007231ea002c021000e002c22e80050546050c0078259002a006400880991afa074400f8123005a12341588030802300840068011002a037c63d4019801a003c008801501be06f4003800b08ba001415181430042059402585e7072631ea00ac021001e0964003800b08ba001415181430066012c0e78661024607cc00f848d005a00c408e83fc801f012c003800b08ba001415181430022005c22f800f00de0714014843308521e6c17087930a7e2d2a007c011001a000406f83a30149001600880330096001c006801700160aa4002811f023a00c401682c701e2003c0de81c500de037c36b80130079003e025802102ca045c2f2860f05160dd46dc40058022008400680fd00320014330805b01be268a002c0190042064401182a9002200cc0b2804b000e005c36b806f038a044436485df0c8a00940ec812303ee1e5c3b883bf035a001401680ad026200542dd80310d4a166c4c58474800b00940258017000e006401081910046004436b806f038a059408885e50b460aa400680050b4e003c0228676804b00cc00380190042064401180110dae01bc0258017038a059408885df0d920aa400580fd15ce04d40028163058e12140a180f10f2e32b42f3860d0762199a011c1fd07a90066008804b000e005c000872d004a008c25d802b0e02090c00c81bd038a071c565806f0ba60294349843317a61cea00cc00d002200ac01e804500320aa422780330042059402580070016030c000845d0e4a00d403780d50286179c2d08393005a004c04f403581120752015c04b000e003400b80df00de07540e28724804700440108007010e0c14149843b0045009639680110042012c003800d002e09dc0b7825901c2098404387250e02008c0e281c7037e2b2c5cb85cf08d611fc2cc85270e6d006622f82dd00c2001a008c007002e002c22f8011041200ac16e8b4a8023012c00c80310066047c0128021001a00440b7800700161174151872902860ab4158860901e200d4016402b81860d64015403581ee2fd2019c17b000d00c60038017001608245a7402d800e005c0058d8e804b0064010800d002205bc0b6804b000e005c00080fd026a07c40fe802d18220284012402d818600b413f8021001a00440b6801901fa04d40fe8105000e002c1e18cb30de100b6010800d002205b400c80fd026a07f40f88105023205bc0b2804b000e002c00082bd00ae050c01e801b0226304415485e50726313a00cc021001a00440b7800b0186006413f858103fd006600c811900420034008816f0096001c00b800b0002117401882a3028600b426581931afa00cc01481a3038a364c037807f014100ce005800700420594025845d0546050c08985e50c2a004425d8393053637641ce833f0726012c003802102ca005c03781c501261e6c212830f0c56167c688402d8016117c22e802c8063002c22f845d090600b62c084d28033030c22e80190246099c246802b97e209fa00cc021001a00440b7816d000e002c0618213003200cc21e802b04fe176c1ac8d4d0de100ae010800d02de000422e802b091a0f141e981d1182100ae0008d9d197d0066010800d002205bc061803d005609fc0e8801880570d842ed40198042012c003801700320f141e98c7b004b00c4037401988ba0092008c021001a030c22e8019032a0a4c225827304ea096401e83631b7e09fc4e48011004b2fc424640118042012c003800d002e030c000807b0022001404e804f00de034c0e2805f0dd61b243cb83c10436170c3c7401980420094182827704ea003402c8007010e012c00b800b01fa08245238019026a2d3c08f80228033002c0038021004a003401e801900f6013c3784019801a030c22e84890916272400c4025801a016400380870042012c00b800b08be097c0c583b701ce119c0118209148e159c08f811d0de212dc5a789ed016a0bfa011c7350e7612f43964021800e003422f845d0046008402184d7005a021c02c80cc80430c2c0128007001a005c00580c3000201240158143004205f41c7837107260f0413f805d0636026c68c8087006a12fc0d3879a806b001c0258017034e266a010c0070016009400680c300ee05c45f88021051e03c401a837f032d00d6003800d064e021c06180770096005c0058001097e00d41b7839d06da))) (q (ReplayFast.packedGroup 4 0x28e200dc12d029a006c08681290191004e0018012804b04ac0d84019829a006410940218a0a28fa00fc49908c6242a00ec13b0211006e0a68108803301446ab4013809e02ea007c2f3133d001e007806b074a001c009801906420514150801f06dd0066007806b074a36bc00e80138032001c00783a500d6004a00cc00f074a001c190814700320512009c01b0bda0dbc1c78c810542037c4c281590166004c6e981d0803b006c007806b074a17b41b7801d1901003e0078b49000e008423283211b1231740b183a10235003e5a4800f0049006e00d8b48801f116c0038321197603fc16e800f07be21ac1ae806d07360dfc15082c1079e01946478124804b001c1908d890742011c1ec838305b610346b34007800e2aa200cc2a107be0062003c0250936001c007890a804b208455e40079552006c00340238216371c086402188a6113c1cd80d0803f0f24029401d88522622000c0011691001e55180010a0a2af2002c431053e0cda000c01d09360f9466b8c4905c22ff468b8cbb064a0044000800708d201ac00282c51475001e0038001803a126c1f28cbb0022345c0008016800f007424d83e51976004468b8c49050a001c234401d94fe1414542401b801e004200cc2c113310006234849b07ca0b84698845708a6000200bc49b002e) (q (ReplayFast.packedGroup 3 0x2d146ec80410669002e59e8b3300160132007c01300222b240074013800e00540098011001e2d24282896f156d00560098b49004205540088ab1001d004e0088aab001d00460038b49004230c4009801c801f003c5528007001e2d240108c31002611a400885028027000c0138018801f001c53f8b490042008c012800f1862000c0098119004e11a40088014804f12641938d5a804730c45a4802100322d2400ec46900222d5a00cc003058634f468b832719f20f941ef83d900da0dfc0928533004606d400c886b04ee009c00e400f8042003c5a4401596622d2401082c3175230242ef8b33002a19144f140218042) (ReplayFast.packedGroup 2 0x1a26000c0008b568007001c0018021001e006c5a4801f0016126c00683e517fa35c4002833706d615ec2a9854b040a143c09f81690011002e55480038042003c00d827716920b0c00f800316ae005c1f28c4908a614bc1bf8d7118aa0dac185860b0726123c08c800b0a0a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22730 : (runProg 6 (evenMask 217) (s22730,get4 s22730 0) p22730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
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
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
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
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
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
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h21 h50 h57 h66 h67 h77 h83 h85 h89 h105 h114 h122 h123
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u6 := (R u21 (R u5 (R u1 Z200 1) 5) 21)
  have u7 := (R u21 (R u5 (R u1 Z206 1) 5) 21)
  have u13 := (R u21 (R u5 (R u1 Z211 1) 5) 21)
  have u37 := (R u21 (R u5 (R u1 Z213 1) 5) 21)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s22730 := ⟨⟨⟨⟨⟨⟨(R u65 Z31 65),Z4743,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1458 96),(R Z6809 u83 83),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2376 112),Z3615⟩,⟨⟨(R Z506 u66 66),Z5052,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u96 Z1652 96),(R (R (R (R Z7074 u7 7) u13 13) u37 37) u77 77),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2672,Z3876⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5353,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1971,(R Z7307 u83 83),Z1971,Z1971⟩,Z2892,Z4190⟩,⟨⟨(R u32 Z1210 32),Z5871,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u105 Z2166 105),(R Z7591 u83 83),(R u105 Z2166 105),(R u105 Z2166 105)⟩,(R Z3260 u123 123),Z4458⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4860,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1531 32),(R (R (R Z6888 u6 6) u7 7) u83 83),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u48 Z2408 48),Z3672⟩,⟨⟨(R Z562 u67 67),Z5111,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R Z7119 u7 7) u89 89),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,Z2749,Z3994⟩,⟨⟨Z999,Z5399,Z999,Z999⟩,⟨Z2016,Z7394,Z2016,Z2016⟩,(R u57 Z3012 57),Z4258⟩,⟨⟨(R u96 Z1247 96),(R Z6665 u123 123),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u105 Z2226 105),(R Z7701 u89 89),(R u105 Z2226 105),(R u105 Z2226 105)⟩,Z3351,Z4522⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4924,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1573 32),(R (R (R Z6945 u6 6) u13 13) u77 77),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u48 Z2459 48),Z3758⟩,⟨⟨Z617,Z5179,Z617,Z617⟩,⟨Z1853,(R Z7159 u7 7),Z1853,Z1853⟩,Z2797,Z4058⟩,⟨⟨Z1095,Z5549,Z1095,Z1095⟩,⟨(R u48 Z2038 48),(R (R Z7452 u13 13) u77 77),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3134,Z4322⟩,⟨⟨Z1371,(R Z6743 u7 7),Z1371,Z1371⟩,(R u112 Z2269 112),Z3451,Z4590⟩⟩,⟨⟨⟨Z403,Z4992,Z403,Z403⟩,⟨(R u96 Z1607 96),(R Z7005 u6 6),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u121 121),Z3830⟩,⟨⟨Z770,Z5241,Z770,Z770⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z7217 u83 83),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,Z2865,Z4122⟩,⟨⟨(R Z1145 u85 85),Z5766,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u112 Z2074 112),(R (R Z7499 u83 83) u123 123),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u122 Z3189 122),Z4386⟩,⟨⟨(R u32 Z1420 32),(R Z6771 u37 37),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u105 Z2333 105),Z3500,Z4674⟩⟩⟩,⟨⟨⟨⟨Z159,Z4761,Z159,Z159⟩,⟨(R u21 Z1484 21),(R (R Z6816 u83 83) u123 123),(R u21 Z1484 21),(R u21 Z1484 21)⟩,(R u112 Z2386 112),Z3619⟩,⟨⟨Z512,Z5066,Z512,Z512⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7082 u7 7) u83 83),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R Z2676 u114 114),Z3880⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z5361,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1976,(R Z7326 u83 83),Z1976,Z1976⟩,(R u122 Z2984 122),Z4206⟩,⟨⟨(R u32 Z1218 32),(R Z6045 u6 6),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u122 Z2176 122),(R (R (R Z7610 u37 37) u83 83) u123 123),(R u122 Z2176 122),(R u122 Z2176 122)⟩,(R u48 (R u32 Z3280 32) 48),Z4474⟩⟩,⟨⟨⟨Z293,Z4866,Z293,Z293⟩,⟨(R u32 Z1535 32),(R (R (R Z6899 u6 6) u7 7) u123 123),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2428 112),Z3684⟩,⟨⟨Z588,Z5136,Z588,Z588⟩,⟨Z1818,(R (R (R Z7126 u7 7) u89 89) u123 123),Z1818,Z1818⟩,(R (R Z2759 u50 50) u53 53),Z4010⟩,⟨⟨Z1028,Z5406,Z1028,Z1028⟩,⟨Z2020,(R (R (R (R Z7412 u13 13) u77 77) u83 83) u89 89),Z2020,Z2020⟩,(R Z3075 u58 58),Z4274⟩,⟨⟨Z1307,(R (R Z6718 u6 6) u83 83),Z1307,Z1307⟩,⟨(R Z2240 u123 123),(R (R Z7728 u89 89) u123 123),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3394,Z4538⟩⟩,⟨⟨⟨(R (R Z377 u6 6) u7 7),Z4936,(R (R Z377 u6 6) u7 7),(R (R Z377 u6 6) u7 7)⟩,⟨(R u32 Z1579 32),(R Z6953 u6 6),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u48 Z2469 48),Z3762⟩,⟨⟨(R Z697 u6 6),Z5189,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1863,(R (R Z7172 u7 7) u123 123),Z1863,Z1863⟩,Z2821,Z4074⟩,⟨⟨(R u21 Z1102 21),Z5570,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u48 Z2045 48),(R (R (R (R Z7466 u13 13) u37 37) u77 77) u123 123),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3151,Z4338⟩,⟨⟨Z1376,Z6750,Z1376,Z1376⟩,(R u112 Z2279 112),Z3456,Z4610⟩⟩,⟨⟨⟨(R u105 (R u65 Z441 65) 105),Z5000,(R u105 (R u65 Z441 65) 105),(R u105 (R u65 Z441 65) 105)⟩,⟨(R u32 Z1636 32),(R (R Z7029 u6 6) u123 123),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R (R Z2626 u83 83) u123 123),Z3858⟩,⟨⟨(R Z774 u77 77),Z5271,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1951,(R Z7238 u89 89),Z1951,Z1951⟩,Z2870,Z4138⟩,⟨⟨(R u21 Z1161 21),Z5775,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u105 Z2122 105),Z7525,(R u105 Z2122 105),(R u105 Z2122 105)⟩,(R u122 Z3202 122),Z4406⟩,⟨⟨(R u32 Z1430 32),(R (R Z6784 u13 13) u77 77),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2348,Z3510,Z4690⟩⟩⟩,⟨⟨⟨⟨Z184,Z4774,Z184,Z184⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R Z6837 u89 89) u123 123),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,(R u112 Z2390 112),Z3642⟩,⟨⟨Z531,Z5080,Z531,Z531⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R Z7091 u7 7),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,(R u113 Z2708 113),Z3884⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5378,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R Z2002 u7 7),(R (R Z7351 u89 89) u123 123),(R Z2002 u7 7),(R Z2002 u7 7)⟩,(R u122 (R (R Z2993 u114 114) u121 121) 122),Z4222⟩,⟨⟨(R u96 Z1232 96),(R (R (R Z6306 u13 13) u77 77) u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u122 Z2182 122),(R (R Z7628 u83 83) u123 123),(R u122 Z2182 122),(R u122 Z2182 122)⟩,(R u112 (R u96 Z3306 96) 112),Z4490⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4892,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1549 96),(R Z6912 u6 6),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2432 112),Z3710⟩,⟨⟨Z595,Z5158,Z595,Z595⟩,⟨Z1828,(R (R Z7135 u7 7) u123 123),Z1828,Z1828⟩,Z2780,Z4026⟩,⟨⟨Z1035,Z5417,Z1035,Z1035⟩,⟨Z2024,(R (R (R Z7434 u13 13) u77 77) u89 89),Z2024,Z2024⟩,(R u122 Z3093 122),Z4290⟩,⟨⟨(R u122 Z1348 122),(R Z6726 u6 6),(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u48 Z2248 48),(R Z7785 u123 123),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3427,Z4554⟩⟩,⟨⟨⟨Z382,Z4948,Z382,Z382⟩,⟨(R u96 Z1599 96),(R (R (R Z6960 u6 6) u83 83) u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2474 112),Z3794⟩,⟨⟨(R Z720 u77 77),Z5198,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨Z1867,Z7182,Z1867,Z1867⟩,Z2833,Z4090⟩,⟨⟨Z1137,Z5592,Z1137,Z1137⟩,⟨(R u112 Z2058 112),(R (R Z7482 u13 13) u77 77),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z3156 u121 121),Z4354⟩,⟨⟨(R (R (R Z1408 u83 83) u89 89) u123 123),Z6755,(R (R (R Z1408 u83 83) u89 89) u123 123),(R (R (R Z1408 u83 83) u89 89) u123 123)⟩,(R u112 Z2286 112),Z3464,Z4638⟩⟩,⟨⟨⟨Z472,Z5017,Z472,Z472⟩,⟨(R u32 Z1642 32),(R (R (R Z7053 u7 7) u13 13) u77 77),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2647,Z3862⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5294,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1956,Z7253,Z1956,Z1956⟩,Z2878,Z4154⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z5817,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R (R u105 (R Z2134 u97 97) 105) u121 121),Z7552,(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R u105 (R Z2134 u97 97) 105) u121 121)⟩,Z3234,Z4422⟩,⟨⟨(R u96 Z1444 96),(R Z6795 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2352 48),Z3543,Z4714⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4819,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1521 32),Z6870,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u48 Z2404 48),Z3654⟩,⟨⟨Z548,Z5087,Z548,Z548⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7098 u7 7) u83 83),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u113 Z2719 113),Z3978⟩,⟨⟨Z989,Z5393,Z989,Z989⟩,⟨Z2010,(R (R Z7375 u37 37) u123 123),Z2010,Z2010⟩,(R u57 Z3003 57),Z4242⟩,⟨⟨(R u96 Z1241 96),(R (R Z6528 u89 89) u123 123),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2212 u41 41),(R (R Z7695 u89 89) u123 123),(R Z2212 u41 41),(R Z2212 u41 41)⟩,Z3333,Z4506⟩⟩,⟨⟨⟨Z346,Z4914,Z346,Z346⟩,⟨(R u96 Z1559 96),(R (R (R (R Z6935 u6 6) u13 13) u77 77) u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2436 112),Z3716⟩,⟨⟨Z605,Z5168,Z605,Z605⟩,⟨Z1846,(R (R Z7147 u7 7) u37 37),Z1846,Z1846⟩,(R Z2785 u114 114),Z4042⟩,⟨⟨(R Z1039 u83 83),Z5522,(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨Z2029,(R (R (R Z7439 u13 13) u77 77) u89 89),Z2029,Z2029⟩,Z3108,Z4306⟩,⟨⟨(R u122 Z1353 122),(R (R Z6735 u7 7) u83 83),(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u48 Z2255 48),(R Z7851 u123 123),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3434,Z4574⟩⟩,⟨⟨⟨Z389,Z4975,Z389,Z389⟩,⟨(R u96 Z1603 96),(R (R Z6987 u6 6) u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2487 112),Z3826⟩,⟨⟨(R (R Z748 u7 7) u13 13),Z5204,(R (R Z748 u7 7) u13 13),(R (R Z748 u7 7) u13 13)⟩,⟨Z1899,Z7205,Z1899,Z1899⟩,Z2839,Z4106⟩,⟨⟨Z1141,Z5689,Z1141,Z1141⟩,⟨(R u112 Z2067 112),(R (R Z7490 u83 83) u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3180 u58 58),Z4370⟩,⟨⟨Z1413,(R Z6766 u83 83),Z1413,Z1413⟩,(R u105 Z2326 105),Z3489,Z4658⟩⟩,⟨⟨⟨Z497,Z5036,Z497,Z497⟩,⟨(R u96 Z1647 96),(R Z7064 u7 7),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2659,Z3868⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5330,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1960,(R (R (R Z7294 u13 13) u77 77) u83 83),Z1960,Z1960⟩,Z2887,Z4170⟩,⟨⟨Z1201,Z5842,Z1201,Z1201⟩,⟨(R (R Z2159 u41 41) u58 58),(R (R Z7578 u83 83) u89 89),(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,Z3252,Z4442⟩,⟨⟨(R u96 Z1451 96),Z6802,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2362 48),Z3579,Z4733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z4744,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,⟨Z1463,(R (R Z6810 u37 37) u83 83),Z1463,Z1463⟩,(R u112 Z2377 112),Z3616⟩,⟨⟨(R Z507 u66 66),Z5055,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u96 Z1658 96),(R (R (R Z7078 u7 7) u13 13) u77 77),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2673,Z3877⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5356,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1972,Z7314,Z1972,Z1972⟩,(R u57 (R u49 Z2904 49) 57),Z4194⟩,⟨⟨(R u32 Z1212 32),(R Z5955 u6 6),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u122 (R u105 Z2168 105) 122),(R (R Z7595 u83 83) u123 123),(R u122 (R u105 Z2168 105) 122),(R u122 (R u105 Z2168 105) 122)⟩,Z3261,Z4462⟩⟩,⟨⟨⟨Z287,Z4861,Z287,Z287⟩,⟨(R u32 Z1532 32),(R (R (R Z6890 u6 6) u7 7) u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2409 48),Z3674⟩,⟨⟨(R Z563 u67 67),Z5113,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R (R Z1814 u67 67) u97 97),(R (R (R Z7120 u7 7) u37 37) u89 89),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,Z2750,Z3998⟩,⟨⟨Z1001,Z5401,Z1001,Z1001⟩,⟨Z2017,(R Z7397 u123 123),Z2017,Z2017⟩,(R u57 Z3015 57),Z4262⟩,⟨⟨Z1255,(R Z6712 u123 123),Z1255,Z1255⟩,⟨(R u105 Z2228 105),(R Z7719 u89 89),(R u105 Z2228 105),(R u105 Z2228 105)⟩,Z3357,Z4526⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4927,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1575 32),(R (R Z6948 u6 6) u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u48 Z2460 48),Z3759⟩,⟨⟨Z671,Z5181,Z671,Z671⟩,⟨Z1854,(R (R Z7161 u7 7) u123 123),Z1854,Z1854⟩,Z2807,Z4062⟩,⟨⟨(R u21 Z1096 21),Z5564,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u48 Z2039 48),(R (R Z7455 u13 13) u77 77),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3135,Z4326⟩,⟨⟨Z1373,(R Z6744 u7 7),Z1373,Z1373⟩,(R u112 Z2273 112),Z3452,Z4598⟩⟩,⟨⟨⟨Z404,Z4994,Z404,Z404⟩,⟨(R u96 Z1608 96),(R (R Z7011 u6 6) u37 37),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u113 Z2602 113),Z3831⟩,⟨⟨(R Z771 u77 77),Z5248,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1924,(R Z7221 u83 83),Z1924,Z1924⟩,Z2866,Z4126⟩,⟨⟨(R Z1146 u85 85),Z5768,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u112 Z2076 112),(R Z7513 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u122 Z3191 122),Z4390⟩,⟨⟨(R u32 Z1424 32),Z6773,(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2335,Z3503,Z4678⟩⟩⟩,⟨⟨⟨⟨Z160,Z4764,Z160,Z160⟩,⟨(R Z1489 u13 13),(R Z6829 u89 89),(R Z1489 u13 13),(R Z1489 u13 13)⟩,(R u112 Z2387 112),Z3620⟩,⟨⟨Z518,Z5067,Z518,Z518⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7087 u7 7) u37 37),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R Z2677 u114 114),Z3881⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z5362,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1977,(R (R Z7330 u83 83) u123 123),Z1977,Z1977⟩,(R u122 Z2985 122),Z4210⟩,⟨⟨(R u32 Z1219 32),(R Z6081 u6 6),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u122 Z2178 122),(R Z7618 u83 83),(R u122 Z2178 122),(R u122 Z2178 122)⟩,(R u48 (R u32 Z3283 32) 48),Z4478⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4881,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1546 96),(R Z6903 u6 6),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2429 112),Z3688⟩,⟨⟨Z590,Z5151,Z590,Z590⟩,⟨Z1820,(R (R Z7127 u7 7) u89 89),Z1820,Z1820⟩,Z2774,Z4014⟩,⟨⟨Z1029,Z5407,Z1029,Z1029⟩,⟨Z2021,(R (R (R Z7419 u13 13) u77 77) u83 83),Z2021,Z2021⟩,Z3077,Z4278⟩,⟨⟨Z1312,(R (R Z6720 u6 6) u89 89),Z1312,Z1312⟩,⟨Z2242,(R Z7729 u89 89),Z2242,Z2242⟩,Z3395,Z4542⟩⟩,⟨⟨⟨(R Z378 u7 7),Z4940,(R Z378 u7 7),(R Z378 u7 7)⟩,⟨(R u32 Z1580 32),(R Z6954 u6 6),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u48 Z2471 48),Z3763⟩,⟨⟨Z714,Z5192,Z714,Z714⟩,⟨Z1864,(R Z7175 u83 83),Z1864,Z1864⟩,Z2822,Z4078⟩,⟨⟨(R u21 Z1104 21),Z5575,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u48 Z2047 48),(R (R (R Z7467 u13 13) u37 37) u77 77),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z3152 u121 121),Z4342⟩,⟨⟨Z1380,(R Z6751 u83 83),Z1380,Z1380⟩,(R u112 Z2280 112),Z3460,Z4614⟩⟩,⟨⟨⟨(R u105 (R u65 Z447 65) 105),Z5001,(R u105 (R u65 Z447 65) 105),(R u105 (R u65 Z447 65) 105)⟩,⟨(R u32 Z1638 32),(R (R Z7032 u6 6) u123 123),(R u32 Z1638 32),(R u32 Z1638 32)⟩,Z2628,Z3859⟩,⟨⟨Z775,Z5273,Z775,Z775⟩,⟨Z1953,(R Z7244 u89 89),Z1953,Z1953⟩,Z2872,Z4142⟩,⟨⟨(R Z1173 u7 7),Z5777,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),(R Z7529 u123 123),(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,Z3208,Z4410⟩,⟨⟨(R u32 Z1431 32),(R (R Z6787 u13 13) u77 77),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2349 48),Z3515,Z4694⟩⟩⟩,⟨⟨⟨⟨Z185,Z4791,Z185,Z185⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z6842,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,Z2399,Z3644⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5081,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z7093 u7 7) u123 123),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,(R u113 Z2712 113),Z3885⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5380,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z2006,Z7353,Z2006,Z2006⟩,(R u122 (R (R Z2994 u114 114) u121 121) 122),Z4226⟩,⟨⟨(R u96 Z1235 96),(R (R (R Z6342 u13 13) u77 77) u123 123),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2189,(R (R Z7632 u83 83) u123 123),Z2189,Z2189⟩,(R u112 (R u96 Z3309 96) 112),Z4494⟩⟩,⟨⟨⟨Z334,Z4899,Z334,Z334⟩,⟨(R u96 Z1556 96),(R Z6913 u6 6),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2433 112),Z3712⟩,⟨⟨Z599,Z5163,Z599,Z599⟩,⟨Z1834,(R Z7139 u7 7),Z1834,Z1834⟩,(R Z2781 u114 114),Z4030⟩,⟨⟨(R Z1036 u83 83),Z5432,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z2025,(R (R (R Z7435 u13 13) u77 77) u89 89),Z2025,Z2025⟩,(R u122 Z3094 122),Z4294⟩,⟨⟨(R u122 Z1349 122),(R (R Z6729 u6 6) u123 123),(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨(R u48 Z2249 48),(R Z7792 u123 123),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3430,Z4558⟩⟩,⟨⟨⟨Z383,Z4950,Z383,Z383⟩,⟨(R u96 Z1600 96),(R (R Z6965 u6 6) u83 83),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2477 112),Z3799⟩,⟨⟨(R Z721 u77 77),Z5200,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1868,(R Z7186 u123 123),Z1868,Z1868⟩,Z2834,Z4094⟩,⟨⟨Z1138,Z5666,Z1138,Z1138⟩,⟨(R u112 Z2061 112),(R (R (R Z7484 u13 13) u77 77) u123 123),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z3157 u121 121),Z4358⟩,⟨⟨(R (R Z1409 u89 89) u123 123),Z6758,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,(R u112 Z2287 112),Z3465,Z4642⟩⟩,⟨⟨⟨Z475,Z5019,Z475,Z475⟩,⟨(R u96 Z1643 96),(R (R Z7055 u7 7) u83 83),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2648,Z3863⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5301,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1957,Z7261,Z1957,Z1957⟩,Z2879,Z4158⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z5819,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R (R u105 (R Z2135 u97 97) 105) u121 121),Z7553,(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R u105 (R Z2135 u97 97) 105) u121 121)⟩,Z3235,Z4426⟩,⟨⟨(R u96 Z1445 96),Z6796,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2359 48),Z3564,Z4718⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4822,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1522 32),(R Z6872 u123 123),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u48 Z2405 48),Z3656⟩,⟨⟨Z557,Z5096,Z557,Z557⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z7099 u7 7) u37 37) u83 83),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u113 Z2724 113),Z3982⟩,⟨⟨Z990,Z5395,Z990,Z990⟩,⟨Z2013,(R Z7386 u123 123),Z2013,Z2013⟩,Z3005,Z4246⟩,⟨⟨(R u96 Z1242 96),(R Z6532 u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u105 Z2217 105),(R (R Z7697 u37 37) u89 89),(R u105 Z2217 105),(R u105 Z2217 105)⟩,Z3335,Z4510⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4915,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1560 96),(R (R (R Z6936 u6 6) u13 13) u77 77),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2437 112),Z3719⟩,⟨⟨Z612,Z5172,Z612,Z612⟩,⟨Z1850,(R (R Z7148 u7 7) u37 37),Z1850,Z1850⟩,Z2787,Z4046⟩,⟨⟨(R Z1040 u83 83),Z5525,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨Z2030,(R (R (R Z7440 u13 13) u77 77) u89 89),Z2030,Z2030⟩,Z3109,Z4310⟩,⟨⟨(R Z1354 u89 89),(R (R Z6737 u7 7) u89 89),(R Z1354 u89 89),(R Z1354 u89 89)⟩,(R u48 Z2259 48),Z3436,Z4578⟩⟩,⟨⟨⟨Z392,Z4977,Z392,Z392⟩,⟨(R u96 Z1604 96),(R Z6996 u6 6),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u113 Z2511 113),Z3827⟩,⟨⟨(R Z749 u7 7),Z5206,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R (R Z1919 u69 69) u97 97),Z7209,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2840,Z4110⟩,⟨⟨(R Z1142 u85 85),Z5691,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u112 Z2070 112),(R Z7491 u83 83),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z3181 u58 58),Z4374⟩,⟨⟨(R u32 Z1414 32),(R Z6768 u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u105 Z2327 105),Z3491,Z4662⟩⟩,⟨⟨⟨Z498,Z5043,Z498,Z498⟩,⟨(R u96 Z1648 96),(R (R Z7066 u7 7) u123 123),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2662,Z3873⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5333,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1966,(R (R (R Z7296 u13 13) u77 77) u89 89),Z1966,Z1966⟩,Z2888,Z4174⟩,⟨⟨(R u32 Z1203 32),Z5848,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2162 u58 58),(R (R Z7579 u83 83) u89 89),(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3253,Z4446⟩,⟨⟨(R u96 Z1452 96),(R Z6804 u123 123),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2363 48),Z3591,Z4737⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z4745,Z141,Z141⟩,⟨Z1466,(R Z6812 u83 83),Z1466,Z1466⟩,(R u112 Z2378 112),Z3617⟩,⟨⟨(R Z509 u66 66),Z5056,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1712,(R (R (R (R Z7080 u7 7) u13 13) u77 77) u123 123),Z1712,Z1712⟩,Z2674,Z3878⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5357,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1973,(R Z7318 u123 123),Z1973,Z1973⟩,(R u57 (R u49 Z2908 49) 57),Z4198⟩,⟨⟨(R u32 Z1215 32),(R Z5979 u83 83),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u122 (R u105 Z2170 105) 122),(R Z7601 u83 83),(R u122 (R u105 Z2170 105) 122),(R u122 (R u105 Z2170 105) 122)⟩,(R Z3262 u123 123),Z4466⟩⟩,⟨⟨⟨Z288,Z4862,Z288,Z288⟩,⟨(R u32 Z1533 32),(R (R Z6896 u6 6) u7 7),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2410 48),Z3675⟩,⟨⟨(R Z564 u67 67),Z5132,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R (R Z1815 u67 67) u97 97),(R (R Z7122 u7 7) u89 89),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,Z2754,Z4002⟩,⟨⟨Z1005,Z5402,Z1005,Z1005⟩,⟨Z2018,(R (R (R Z7400 u13 13) u77 77) u89 89),Z2018,Z2018⟩,Z3018,Z4266⟩,⟨⟨(R u57 Z1258 57),(R Z6714 u6 6),(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨(R u105 Z2230 105),(R (R Z7721 u89 89) u123 123),(R u105 Z2230 105),(R u105 Z2230 105)⟩,Z3392,Z4530⟩⟩,⟨⟨⟨Z353,Z4929,Z353,Z353⟩,⟨(R u32 Z1577 32),(R Z6950 u6 6),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u48 Z2461 48),Z3760⟩,⟨⟨(R Z694 u13 13),Z5182,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨Z1858,(R Z7163 u7 7),Z1858,Z1858⟩,Z2818,Z4066⟩,⟨⟨(R u21 Z1099 21),Z5566,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u48 Z2041 48),(R (R (R Z7459 u13 13) u77 77) u123 123),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3141,Z4330⟩,⟨⟨Z1374,(R (R Z6746 u7 7) u123 123),Z1374,Z1374⟩,(R u112 Z2274 112),Z3454,Z4602⟩⟩,⟨⟨⟨Z405,Z4996,Z405,Z405⟩,⟨Z1624,(R (R Z7025 u6 6) u123 123),Z1624,Z1624⟩,(R u113 Z2604 113),Z3832⟩,⟨⟨(R Z772 u77 77),Z5250,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R Z1945 u37 37),(R Z7223 u83 83),(R Z1945 u37 37),(R Z1945 u37 37)⟩,Z2867,Z4130⟩,⟨⟨Z1148,Z5770,Z1148,Z1148⟩,⟨Z2079,(R Z7516 u89 89),Z2079,Z2079⟩,Z3193,Z4394⟩,⟨⟨(R u32 Z1425 32),(R Z6777 u123 123),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u105 Z2338 105),Z3505,Z4682⟩⟩⟩,⟨⟨⟨⟨Z161,Z4766,Z161,Z161⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R Z6830 u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,(R u112 Z2388 112),Z3632⟩,⟨⟨Z519,Z5069,Z519,Z519⟩,⟨Z1749,(R Z7089 u7 7),Z1749,Z1749⟩,(R Z2678 u114 114),Z3882⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z5374,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R (R Z1999 u7 7) u37 37),(R Z7331 u83 83),(R (R Z1999 u7 7) u37 37),(R (R Z1999 u7 7) u37 37)⟩,(R u122 Z2988 122),Z4214⟩,⟨⟨(R u32 Z1221 32),(R Z6285 u123 123),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u122 Z2179 122),(R Z7619 u83 83),(R u122 Z2179 122),(R u122 Z2179 122)⟩,(R u48 (R u32 Z3284 32) 48),Z4482⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4885,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1547 96),(R (R Z6906 u6 6) u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2430 112),Z3707⟩,⟨⟨Z591,Z5153,Z591,Z591⟩,⟨Z1821,(R Z7131 u7 7),Z1821,Z1821⟩,Z2775,Z4018⟩,⟨⟨Z1030,Z5413,Z1030,Z1030⟩,⟨Z2022,(R (R (R (R Z7421 u13 13) u77 77) u83 83) u123 123),Z2022,Z2022⟩,(R Z3078 u58 58),Z4282⟩,⟨⟨Z1315,(R (R Z6723 u6 6) u37 37),Z1315,Z1315⟩,⟨(R u48 Z2243 48),(R Z7764 u123 123),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3397,Z4546⟩⟩,⟨⟨⟨(R Z379 u6 6),Z4945,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u32 Z1581 32),(R Z6955 u6 6),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2472 112),Z3764⟩,⟨⟨Z715,Z5194,Z715,Z715⟩,⟨Z1865,(R Z7177 u89 89),Z1865,Z1865⟩,Z2823,Z4082⟩,⟨⟨Z1133,Z5582,Z1133,Z1133⟩,⟨(R u48 Z2048 48),(R (R (R Z7477 u13 13) u77 77) u123 123),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3153 u121 121),Z4346⟩,⟨⟨Z1385,(R Z6753 u89 89),Z1385,Z1385⟩,(R u112 Z2281 112),Z3462,Z4618⟩⟩,⟨⟨⟨Z459,Z5014,Z459,Z459⟩,⟨(R u32 Z1639 32),(R (R Z7042 u7 7) u89 89),(R u32 Z1639 32),(R u32 Z1639 32)⟩,Z2645,Z3860⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5275,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1954,Z7248,Z1954,Z1954⟩,Z2873,Z4146⟩,⟨⟨Z1184,Z5784,Z1184,Z1184⟩,⟨(R u105 (R Z2131 u97 97) 105),Z7533,(R u105 (R Z2131 u97 97) 105),(R u105 (R Z2131 u97 97) 105)⟩,Z3211,Z4414⟩,⟨⟨(R u32 Z1432 32),(R (R Z6792 u13 13) u77 77),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2350 48),Z3519,Z4702⟩⟩⟩,⟨⟨⟨⟨Z186,Z4795,Z186,Z186⟩,⟨Z1519,Z6850,Z1519,Z1519⟩,Z2401,Z3649⟩,⟨⟨Z544,Z5082,Z544,Z544⟩,⟨Z1765,(R (R (R Z7096 u7 7) u83 83) u89 89),Z1765,Z1765⟩,(R u113 Z2713 113),Z3886⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5390,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z2007,(R Z7360 u123 123),Z2007,Z2007⟩,(R u122 (R (R Z2996 u114 114) u121 121) 122),Z4230⟩,⟨⟨(R u96 Z1236 96),(R (R Z6504 u37 37) u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2209,(R Z7688 u89 89),Z2209,Z2209⟩,(R u112 (R u96 Z3310 96) 112),Z4498⟩⟩,⟨⟨⟨Z335,Z4904,Z335,Z335⟩,⟨(R u96 Z1557 96),(R Z6926 u6 6),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2434 112),Z3713⟩,⟨⟨Z600,Z5165,Z600,Z600⟩,⟨Z1840,(R Z7141 u7 7),Z1840,Z1840⟩,(R Z2782 u114 114),Z4034⟩,⟨⟨(R Z1037 u83 83),Z5488,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨Z2026,(R (R (R (R Z7436 u13 13) u37 37) u77 77) u89 89),Z2026,Z2026⟩,(R Z3103 u123 123),Z4298⟩,⟨⟨(R u122 Z1351 122),(R Z6732 u7 7),(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u48 Z2253 48),(R (R Z7813 u37 37) u123 123),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3432,Z4566⟩⟩,⟨⟨⟨Z385,Z4960,Z385,Z385⟩,⟨(R u96 Z1601 96),(R (R Z6966 u6 6) u83 83),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2478 112),Z3813⟩,⟨⟨Z723,Z5201,Z723,Z723⟩,⟨Z1869,(R (R Z7198 u13 13) u77 77),Z1869,Z1869⟩,Z2835,Z4098⟩,⟨⟨Z1139,Z5685,Z1139,Z1139⟩,⟨(R u112 Z2064 112),(R (R Z7485 u13 13) u77 77),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3158,Z4362⟩,⟨⟨(R (R (R Z1410 u83 83) u89 89) u123 123),(R Z6762 u123 123),(R (R (R Z1410 u83 83) u89 89) u123 123),(R (R (R Z1410 u83 83) u89 89) u123 123)⟩,Z2295,Z3467,Z4646⟩⟩,⟨⟨⟨Z478,Z5030,Z478,Z478⟩,⟨(R u96 Z1644 96),(R (R Z7057 u7 7) u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R (R Z2651 u50 50) u51 51),Z3864⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5308,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1958,Z7279,Z1958,Z1958⟩,Z2882,Z4162⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z5833,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2136,(R Z7555 u123 123),Z2136,Z2136⟩,Z3236,Z4430⟩,⟨⟨(R u96 Z1446 96),Z6797,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2360 48),Z3566,Z4726⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4824,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1523 32),(R (R Z6885 u6 6) u7 7),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2406 48),Z3658⟩,⟨⟨(R Z559 u67 67),Z5108,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7101 u7 7) u83 83),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2734,Z3986⟩,⟨⟨Z992,Z5396,Z992,Z992⟩,⟨Z2014,(R Z7390 u123 123),Z2014,Z2014⟩,Z3006,Z4250⟩,⟨⟨(R u96 Z1244 96),(R Z6561 u123 123),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u105 Z2219 105),(R Z7699 u89 89),(R u105 Z2219 105),(R u105 Z2219 105)⟩,Z3337,Z4514⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4917,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1561 96),(R (R (R Z6941 u6 6) u13 13) u77 77),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u48 Z2456 48),Z3735⟩,⟨⟨Z614,Z5174,Z614,Z614⟩,⟨Z1851,(R (R (R Z7150 u7 7) u37 37) u123 123),Z1851,Z1851⟩,Z2795,Z4050⟩,⟨⟨(R u21 Z1044 21),Z5544,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u48 Z2032 48),(R (R (R (R Z7442 u13 13) u77 77) u89 89) u123 123),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3115,Z4314⟩,⟨⟨Z1360,(R (R Z6740 u7 7) u37 37),Z1360,Z1360⟩,(R u48 Z2260 48),Z3437,Z4582⟩⟩,⟨⟨⟨Z398,Z4979,Z398,Z398⟩,⟨(R u96 Z1605 96),(R (R Z6999 u6 6) u123 123),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u113 Z2514 113),Z3828⟩,⟨⟨Z767,Z5228,Z767,Z767⟩,⟨(R (R Z1920 u69 69) u97 97),Z7211,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z2841,Z4114⟩,⟨⟨(R Z1143 u85 85),Z5703,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u112 Z2071 112),(R Z7495 u83 83),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3182,Z4378⟩,⟨⟨(R u32 Z1418 32),Z6769,(R u32 Z1418 32),(R u32 Z1418 32)⟩,Z2329,Z3495,Z4666⟩⟩,⟨⟨⟨Z501,Z5045,Z501,Z501⟩,⟨(R u96 Z1649 96),(R (R (R (R Z7069 u7 7) u13 13) u77 77) u83 83),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2663,Z3874⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5338,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1969,(R (R (R Z7305 u13 13) u77 77) u123 123),Z1969,Z1969⟩,Z2890,Z4182⟩,⟨⟨(R u32 Z1206 32),Z5858,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u105 Z2164 105),(R (R Z7582 u83 83) u89 89),(R u105 Z2164 105),(R u105 Z2164 105)⟩,(R Z3258 u123 123),Z4450⟩,⟨⟨(R u96 Z1456 96),(R (R Z6807 u83 83) u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2364 48),Z3613,Z4739⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z4749,Z158,Z158⟩,⟨(R u21 Z1477 21),(R Z6814 u83 83),(R u21 Z1477 21),(R u21 Z1477 21)⟩,(R u112 Z2385 112),Z3618⟩,⟨⟨(R Z510 u66 66),Z5061,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1723,(R (R (R Z7081 u7 7) u13 13) u77 77),Z1723,Z1723⟩,(R Z2675 u114 114),Z3879⟩,⟨⟨Z920,Z5359,Z920,Z920⟩,⟨Z1975,(R Z7322 u83 83),Z1975,Z1975⟩,(R u57 (R u49 Z2911 49) 57),Z4202⟩,⟨⟨(R u32 Z1216 32),(R Z6035 u6 6),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u122 (R u105 Z2172 105) 122),(R (R Z7603 u83 83) u123 123),(R u122 (R u105 Z2172 105) 122),(R u122 (R u105 Z2172 105) 122)⟩,(R u48 (R u32 Z3274 32) 48),Z4470⟩⟩,⟨⟨⟨Z289,Z4864,Z289,Z289⟩,⟨(R u32 Z1534 32),(R (R Z6897 u6 6) u7 7),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2411 48),Z3680⟩,⟨⟨Z565,Z5134,Z565,Z565⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R Z7124 u7 7) u89 89),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,(R (R Z2757 u50 50) u53 53),Z4006⟩,⟨⟨Z1014,Z5404,Z1014,Z1014⟩,⟨Z2019,(R (R Z7410 u13 13) u77 77),Z2019,Z2019⟩,(R Z3074 u58 58),Z4270⟩,⟨⟨(R u57 Z1267 57),(R Z6717 u6 6),(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨Z2233,(R Z7722 u89 89),Z2233,Z2233⟩,Z3393,Z4534⟩⟩,⟨⟨⟨(R (R Z375 u6 6) u7 7),Z4935,(R (R Z375 u6 6) u7 7),(R (R Z375 u6 6) u7 7)⟩,⟨(R u32 Z1578 32),(R (R Z6951 u6 6) u37 37),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2465 48),Z3761⟩,⟨⟨(R (R Z695 u6 6) u13 13),Z5188,(R (R Z695 u6 6) u13 13),(R (R Z695 u6 6) u13 13)⟩,⟨Z1860,(R (R Z7168 u7 7) u123 123),Z1860,Z1860⟩,Z2819,Z4070⟩,⟨⟨(R u21 Z1100 21),Z5568,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u48 Z2044 48),(R (R Z7460 u13 13) u77 77),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3147,Z4334⟩,⟨⟨Z1375,(R (R Z6749 u13 13) u77 77),Z1375,Z1375⟩,(R u112 Z2275 112),Z3455,Z4606⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4998,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1630 32),(R Z7027 u6 6),(R u32 Z1630 32),(R u32 Z1630 32)⟩,(R u113 Z2613 113),Z3854⟩,⟨⟨(R Z773 u77 77),Z5256,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R Z1950 u6 6),(R (R Z7225 u83 83) u123 123),(R Z1950 u6 6),(R Z1950 u6 6)⟩,Z2869,Z4134⟩,⟨⟨(R u21 Z1149 21),Z5772,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u105 Z2110 105),(R (R Z7520 u89 89) u123 123),(R u105 Z2110 105),(R u105 Z2110 105)⟩,(R u122 Z3201 122),Z4398⟩,⟨⟨(R u32 Z1426 32),(R (R (R Z6780 u13 13) u77 77) u83 83),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R Z2345 u77 77),Z3506,Z4686⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4768,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6833 u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u112 Z2389 112),Z3639⟩,⟨⟨Z522,Z5076,Z522,Z522⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z7090 u7 7),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,(R Z2680 u114 114),Z3883⟩,⟨⟨Z941,Z5376,Z941,Z941⟩,⟨(R (R Z2001 u7 7) u37 37),(R Z7344 u89 89),(R (R Z2001 u7 7) u37 37),(R (R Z2001 u7 7) u37 37)⟩,(R u122 Z2991 122),Z4218⟩,⟨⟨(R u96 Z1229 96),(R Z6287 u123 123),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u122 Z2181 122),(R (R Z7621 u83 83) u123 123),(R u122 Z2181 122),(R u122 Z2181 122)⟩,(R u112 (R u96 Z3300 96) 112),Z4486⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4887,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1548 96),(R Z6908 u6 6),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2431 112),Z3708⟩,⟨⟨Z593,Z5155,Z593,Z593⟩,⟨Z1822,(R Z7133 u7 7),Z1822,Z1822⟩,Z2776,Z4022⟩,⟨⟨Z1034,Z5414,Z1034,Z1034⟩,⟨Z2023,(R (R (R Z7422 u13 13) u77 77) u83 83),Z2023,Z2023⟩,(R u122 Z3092 122),Z4286⟩,⟨⟨(R Z1333 u58 58),(R Z6725 u6 6),(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u48 Z2247 48),Z7782,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3399,Z4550⟩⟩,⟨⟨⟨Z380,Z4946,Z380,Z380⟩,⟨(R u32 Z1582 32),(R (R Z6957 u6 6) u123 123),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2473 112),Z3793⟩,⟨⟨(R Z719 u77 77),Z5196,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨Z1866,(R Z7180 u37 37),Z1866,Z1866⟩,Z2830,Z4086⟩,⟨⟨Z1134,Z5583,Z1134,Z1134⟩,⟨(R u48 Z2050 48),(R (R Z7478 u13 13) u77 77),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3154 u121 121),Z4350⟩,⟨⟨(R (R Z1407 u83 83) u89 89),Z6754,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,(R u112 Z2285 112),Z3463,Z4634⟩⟩,⟨⟨⟨Z471,Z5015,Z471,Z471⟩,⟨(R u32 Z1640 32),(R Z7049 u7 7),(R u32 Z1640 32),(R u32 Z1640 32)⟩,Z2646,Z3861⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5292,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1955,Z7251,Z1955,Z1955⟩,Z2876,Z4150⟩,⟨⟨Z1194,Z5800,Z1194,Z1194⟩,⟨(R (R u105 (R Z2133 u97 97) 105) u121 121),(R Z7537 u123 123),(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R u105 (R Z2133 u97 97) 105) u121 121)⟩,Z3233,Z4418⟩,⟨⟨(R u96 Z1440 96),(R Z6793 u83 83),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2351 48),Z3540,Z4710⟩⟩⟩,⟨⟨⟨⟨Z187,Z4816,Z187,Z187⟩,⟨(R u32 Z1520 32),Z6869,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2403 48),Z3651⟩,⟨⟨Z545,Z5086,Z545,Z545⟩,⟨Z1770,(R (R Z7097 u7 7) u83 83),Z1770,Z1770⟩,(R u113 Z2718 113),Z3974⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5391,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z2009,Z7364,Z2009,Z2009⟩,(R u122 (R (R Z2997 u114 114) u121 121) 122),Z4238⟩,⟨⟨(R u96 Z1238 96),(R (R Z6525 u89 89) u123 123),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2211 u41 41),(R Z7691 u89 89),(R Z2211 u41 41),(R Z2211 u41 41)⟩,Z3328,Z4502⟩⟩,⟨⟨⟨Z336,Z4909,Z336,Z336⟩,⟨(R u96 Z1558 96),(R (R (R Z6932 u6 6) u13 13) u77 77),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2435 112),Z3715⟩,⟨⟨Z601,Z5166,Z601,Z601⟩,⟨Z1843,(R (R Z7143 u7 7) u123 123),Z1843,Z1843⟩,(R Z2783 u114 114),Z4038⟩,⟨⟨(R Z1038 u83 83),Z5497,(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨Z2028,(R (R (R Z7438 u13 13) u77 77) u89 89),Z2028,Z2028⟩,Z3105,Z4302⟩,⟨⟨(R u122 Z1352 122),(R Z6734 u7 7),(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u48 Z2254 48),(R Z7838 u123 123),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3433,Z4570⟩⟩,⟨⟨⟨Z386,Z4972,Z386,Z386⟩,⟨(R u96 Z1602 96),(R (R (R Z6969 u6 6) u83 83) u123 123),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2481 112),Z3823⟩,⟨⟨Z724,Z5202,Z724,Z724⟩,⟨Z1870,(R Z7202 u83 83),Z1870,Z1870⟩,Z2836,Z4102⟩,⟨⟨Z1140,Z5687,Z1140,Z1140⟩,⟨(R u112 Z2065 112),(R (R (R Z7488 u13 13) u77 77) u123 123),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z3179 u58 58),Z4366⟩,⟨⟨(R (R (R Z1412 u83 83) u89 89) u123 123),Z6765,(R (R (R Z1412 u83 83) u89 89) u123 123),(R (R (R Z1412 u83 83) u89 89) u123 123)⟩,(R (R Z2319 u13 13) u37 37),Z3488,Z4650⟩⟩,⟨⟨⟨Z491,Z5032,Z491,Z491⟩,⟨(R u96 Z1645 96),(R (R Z7060 u7 7) u37 37),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R Z2652 u50 50) u51 51),Z3866⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5328,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1959,(R Z7288 u123 123),Z1959,Z1959⟩,Z2885,Z4166⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z5841,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R Z2158 u41 41),(R Z7562 u123 123),(R Z2158 u41 41),(R Z2158 u41 41)⟩,Z3251,Z4438⟩,⟨⟨(R u96 Z1450 96),Z6800,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2361 48),Z3572,Z4730⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4847,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1530 32),(R (R Z6887 u6 6) u7 7),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u48 Z2407 48),Z3660⟩,⟨⟨(R Z560 u67 67),Z5109,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1808,(R (R Z7103 u7 7) u83 83),Z1808,Z1808⟩,Z2748,Z3990⟩,⟨⟨Z993,Z5397,Z993,Z993⟩,⟨Z2015,(R Z7393 u123 123),Z2015,Z2015⟩,Z3009,Z4254⟩,⟨⟨(R u96 Z1245 96),(R (R Z6624 u37 37) u123 123),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2224,(R Z7700 u89 89),Z2224,Z2224⟩,Z3339,Z4518⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4921,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1572,(R (R (R (R Z6944 u6 6) u13 13) u77 77) u123 123),Z1572,Z1572⟩,(R u48 Z2457 48),Z3756⟩,⟨⟨Z616,Z5176,Z616,Z616⟩,⟨Z1852,(R Z7158 u7 7),Z1852,Z1852⟩,Z2796,Z4054⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5547,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u48 Z2035 48),(R (R (R Z7443 u13 13) u77 77) u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3121,Z4318⟩,⟨⟨Z1362,(R Z6742 u7 7),Z1362,Z1362⟩,(R u48 Z2261 48),Z3439,Z4586⟩⟩,⟨⟨⟨Z401,Z4985,Z401,Z401⟩,⟨(R u96 Z1606 96),(R Z7004 u6 6),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u113 Z2517 113),Z3829⟩,⟨⟨Z768,Z5235,Z768,Z768⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z7216 u83 83) u89 89),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z2864,Z4118⟩,⟨⟨(R Z1144 u85 85),Z5764,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u112 Z2073 112),(R Z7497 u83 83),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z3184 u58 58),Z4382⟩,⟨⟨(R u32 Z1419 32),Z6770,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u105 Z2332 105),Z3498,Z4670⟩⟩,⟨⟨⟨Z504,Z5046,Z504,Z504⟩,⟨(R u96 Z1651 96),(R (R (R (R Z7071 u7 7) u13 13) u77 77) u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2671,Z3875⟩,⟨⟨Z894,Z5339,Z894,Z894⟩,⟨Z1970,(R (R Z7306 u13 13) u77 77),Z1970,Z1970⟩,Z2891,Z4186⟩,⟨⟨(R u32 Z1209 32),Z5862,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u122 (R u105 Z2165 105) 122),(R (R (R Z7586 u83 83) u89 89) u123 123),(R u122 (R u105 Z2165 105) 122),(R u122 (R u105 Z2165 105) 122)⟩,(R Z3259 u123 123),Z4454⟩,⟨⟨(R u96 Z1457 96),(R Z6808 u83 83),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2375 112),Z3614,Z4741⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22730 ok22730)
