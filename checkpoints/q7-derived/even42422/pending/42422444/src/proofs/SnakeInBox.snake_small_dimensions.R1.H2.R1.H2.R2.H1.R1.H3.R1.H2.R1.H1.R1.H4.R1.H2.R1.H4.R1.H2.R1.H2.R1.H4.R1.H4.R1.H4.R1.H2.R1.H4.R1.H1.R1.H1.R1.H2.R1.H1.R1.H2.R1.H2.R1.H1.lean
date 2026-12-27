import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s41863 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3440961) (lf 945833994321805326) (lf 2113540)) (node (lf 12416524453) (lf 1135023665269669972) (lf 1098989367538335818) (lf 12416524453)) (node (lf 120410282221707) (lf 9371783757939645825076) (lf 120410282221707) (lf 120410282221707)) (node (lf 892965) (lf 141300801060938) (lf 892965) (lf 892965))) (node (node (lf 43433863667727) (lf 3375481) (lf 7382859796) (lf 43433863667727)) (node (lf 32439284441139) (lf 9372026932528314974224) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448465) (lf 9298140915524447191126) (lf 14027448465) (lf 14027448465)) (node (lf 136905641320661) (lf 6125012661583527231496) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 100066162573458) (lf 783715955829489692) (lf 7305658340891777351716) (lf 100066162573458)) (node (lf 8254906427) (lf 8043618171436002656284) (lf 8254906427) (lf 8254906427)) (node (lf 8120901719) (lf 747675612126429198) (lf 8120901719) (lf 8120901719)) (node (lf 9372081034555501134042) (lf 7453124193896525578252) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 10551960982613844549658) (lf 927837191689322542) (lf 945847188595556390) (lf 10551960982613844549658)) (node (lf 1056825) (lf 9371765736944066543656) (lf 1056825) (lf 1056825)) (node (lf 14832853197) (lf 90168610930724) (lf 14832853197) (lf 14832853197)) (node (lf 3244303) (lf 1098955282677858316) (lf 3244303) (lf 3244303)))) (node (node (node (lf 40133852274697) (lf 3260747) (lf 84669777526804) (lf 40133852274697)) (node (lf 7315234829) (lf 1144052854756982908) (lf 1108019656671527022) (lf 7315234829)) (node (lf 12249124504285802504204) (lf 9298122883533751631926) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 136355549855912) (lf 141303619682412) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 927837191354310794) (lf 3441021) (lf 9076536759274302636058) (lf 927837191354310794)) (node (lf 103366442524836) (lf 7379517368183718068248) (lf 103366442524836) (lf 103366442524836)) (node (lf 120410819158163) (lf 1157503178686709768) (lf 120410819158163) (lf 120410819158163)) (node (lf 1684412239320891446) (lf 738665113061720072) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 50029859676187) (lf 783715955963707422) (lf 7453376408669798318116) (lf 50029859676187)) (node (lf 4094124077) (lf 9372080982320913285148) (lf 4094124077) (lf 4094124077)) (node (lf 14564270233) (lf 1098966829294845966) (lf 14564270233) (lf 14564270233)) (node (lf 1153060609606779068) (lf 1125976880844013580) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 270361) (lf 1080962877555081268) (lf 108858899480626) (lf 270361)) (node (lf 2105521) (lf 8855274919476792344620) (lf 2105521) (lf 2105521)) (node (lf 8523604055) (lf 1157562554194542628) (lf 8523604055) (lf 8523604055)) (node (lf 3522841) (lf 6051225688587089690638) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13624369291) (lf 3359063) (lf 945847186716147732) (lf 13624369291)) (node (lf 7449468967) (lf 9297861653864642740240) (lf 7449468967) (lf 7449468967)) (node (lf 61029271330891) (lf 8043735281518988918842) (lf 61029271330891) (lf 61029271330891)) (node (lf 13429788193594314162220) (lf 630578717978099720) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 114908697043081) (lf 783715955024183312) (lf 1098962979258777626) (lf 114908697043081)) (node (lf 135802102669479) (lf 7895918118056491204636) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206611) (lf 1125988426656464904) (lf 134705007206611) (lf 134705007206611)) (node (lf 2039929) (lf 74774038855688) (lf 2039929) (lf 2039929))) (node (node (lf 102815008776331) (lf 810740302842593320) (lf 9076743930354720194596) (lf 102815008776331)) (node (lf 12684992669) (lf 8855220868584682405918) (lf 12684992669) (lf 12684992669)) (node (lf 121510733439179) (lf 115459526115348) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445881521099733975230) (lf 9002749775282748817420) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3557072901) (lf 963872585778118714) (lf 134148204101682) (lf 3557072901)) (node (lf 118211393167559) (lf 7896026214343152943150) (lf 118211393167559) (lf 118211393167559)) (node (lf 778333) (lf 1157562554328760358) (lf 778333) (lf 778333)) (node (lf 3522847) (lf 738668411596603406) (lf 3522847) (lf 3522847)))) (node (node (node (lf 95118293049483) (lf 3211631) (lf 108858899480596) (lf 95118293049483)) (node (lf 3288703017) (lf 9371720687753653223440) (lf 3288703017) (lf 3288703017)) (node (lf 999913480378728590) (lf 8855365009061525962828) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 140753663295664) (lf 9002650693891923230728) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 46731190509573) (lf 774708756306296856) (lf 945840591391571994) (lf 46731190509573)) (node (lf 8120639513) (lf 9371720694350722990108) (lf 8120639513) (lf 8120639513)) (node (lf 14564384967) (lf 945844441829752844) (lf 14564384967) (lf 14564384967)) (node (lf 69827377979451) (lf 9224281838754483224584) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 33537050976269) (lf 837764099630121004) (lf 1098969576328544294) (lf 33537050976269)) (node (lf 12819325103) (lf 9371783745845017919518) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029675162) (lf 945844442769276954) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260675) (lf 76973196328972) (lf 3260675) (lf 3260675))) (node (node (lf 1035927981128999074) (lf 963882481382768716) (lf 945864780781600838) (lf 1035927981128999074)) (node (lf 13490512009) (lf 9298086850338686091310) (lf 13490512009) (lf 13490512009)) (node (lf 2105565) (lf 1157536168196784198) (lf 2105565) (lf 2105565)) (node (lf 3326251) (lf 78072707956750) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 10872832138) (lf 3547567) (lf 1098956382189486094) (lf 10872832138)) (node (lf 6789194545579406164104) (lf 1117010366271782998) (lf 115456103776338) (lf 6789194545579406164104)) (node (lf 129206509461643) (lf 9372080995515052818484) (lf 129206509461643) (lf 129206509461643)) (node (lf 1892519) (lf 1157562556744679498) (lf 1892519) (lf 1892519))) (node (node (lf 96216999387275) (lf 3473785) (lf 134148204118036) (lf 96216999387275)) (node (lf 168229171806259) (lf 6641530511643681980440) (lf 168229171806259) (lf 168229171806259)) (node (lf 16174948553) (lf 9372026973210245202010) (lf 16174948553) (lf 16174948553)) (node (lf 136905641074869) (lf 7748326140072920563720) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 117659959279762) (lf 900809546141335580) (lf 747687705479266340) (lf 117659959279762)) (node (lf 8254873627) (lf 9371783744745506291740) (lf 8254873627) (lf 8254873627)) (node (lf 5973385241) (lf 141296774037518) (lf 5973385241) (lf 5973385241)) (node (lf 9298289549712696230074) (lf 9076437672385918910476) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12819095707) (lf 1080959579020197934) (lf 91266847965222) (lf 12819095707)) (node (lf 1564857) (lf 6862972516317008347180) (lf 1564857) (lf 1564857)) (node (lf 16980353237) (lf 1157536165915082788) (lf 16980353237) (lf 16980353237)) (node (lf 3440913) (lf 1107962482066833420) (lf 3440913) (lf 3440913)))) (node (node (node (lf 110511187435657) (lf 3457357) (lf 90163309215764) (lf 110511187435657)) (node (lf 103915460010125) (lf 5829873768000938803216) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980237) (lf 9372026953419035902006) (lf 13758980237) (lf 13758980237)) (node (lf 16846250187) (lf 134151224066158) (lf 16846250187) (lf 16846250187))) (node (node (lf 26939175854089) (lf 3359103) (lf 7453232287984164061210) (lf 26939175854089)) (node (lf 134153036538020) (lf 9372026936926361485336) (lf 134153036538020) (lf 134153036538020)) (node (lf 1089990970819895442) (lf 747686057956655112) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 140204444672183) (lf 747672308289945608) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1270064574955225115) (lf 900809546275553310) (lf 9002902910864219226148) (lf 1270064574955225115)) (node (lf 4094074909) (lf 6641602572536254922782) (lf 4094074909) (lf 4094074909)) (node (lf 67626206978131) (lf 1157560353694859278) (lf 67626206978131) (lf 67626206978131)) (node (lf 69827243728991) (lf 7305604284502109274124) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 1319065) (lf 837769597188259894) (lf 1126008766681628722) (lf 1319065)) (node (lf 14228750536) (lf 8043699245025388494892) (lf 14228750536) (lf 14228750536)) (node (lf 8523603999) (lf 1157533967026012198) (lf 8523603999) (lf 8523603999)) (node (lf 3326235) (lf 7453178238191565750286) (lf 3326235) (lf 3326235)))) (node (node (node (lf 24740152582149) (lf 3539291) (lf 1107976775717404692) (lf 24740152582149)) (node (lf 105015105872015) (lf 7600770206279531741200) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929465358) (lf 8855419042361449857082) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438094895) (lf 630578721870413832) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7674566190327676371080) (lf 900809545336029200) (lf 7748524308352129875994) (lf 7674566190327676371080)) (node (lf 16577388711) (lf 9297870667660967264284) (lf 16577388711) (lf 16577388711)) (node (lf 1098999269854716114) (lf 141296639574028) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 13872528070710125068344) (lf 1125974681821003784) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 120409073868939) (lf 918826693899681832) (lf 1107975676206350372) (lf 120409073868939)) (node (lf 1564735) (lf 7822230222052832739358) (lf 1564735) (lf 1564735)) (node (lf 122610245066955) (lf 738678859909857306) (lf 122610245066955) (lf 122610245066955)) (node (lf 1056895) (lf 7305658327697637818380) (lf 1056895) (lf 1056895))) (node (node (lf 98967322140834) (lf 1135009371618508858) (lf 135247849963570) (lf 98967322140834)) (node (lf 126457663258823) (lf 7527109347266800336942) (lf 126457663258823) (lf 126457663258823)) (node (lf 761945) (lf 10805411890) (lf 761945) (lf 761945)) (node (lf 3260711) (lf 7305658328797149446158) (lf 3260711) (lf 3260711)))) (node (node (node (lf 112710479126669) (lf 3342703) (lf 1126008766681628692) (lf 112710479126669)) (node (lf 7583703081) (lf 7379517363785671557136) (lf 7583703081) (lf 7583703081)) (node (lf 5436465229) (lf 9372026965513663807564) (lf 5436465229) (lf 5436465229)) (node (lf 16846348531) (lf 738665108095533064) (lf 16846348531) (lf 16846348531))) (node (node (lf 10182981059645284720644) (lf 837759151089598488) (lf 9224317877447106904090) (lf 10182981059645284720644)) (node (lf 16711622839) (lf 9371729701549977747484) (lf 16711622839) (lf 16711622839)) (node (lf 14967038163) (lf 1098966829160628236) (lf 14967038163) (lf 14967038163)) (node (lf 1702428837122097210) (lf 9224317867551502254088) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 85837127663781805736230924) (lf 954857689941966892) (lf 7748524314949199642662) (lf 85837127663781805736230924)) (node (lf 12819292319) (lf 9298086841542593069086) (lf 12819292319) (lf 12819292319)) (node (lf 1810525) (lf 88521021702170) (lf 1810525) (lf 1810525)) (node (lf 3326211) (lf 7453376395475658784780) (lf 3326211) (lf 3326211))) (node (node (lf 31338833174565) (lf 1135019267223158860) (lf 1107994367904022598) (lf 31338833174565)) (node (lf 14564270217) (lf 8855419035764380090414) (lf 14564270217) (lf 14564270217)) (node (lf 1777825) (lf 108862456578118) (lf 1777825) (lf 1777825)) (node (lf 3227955) (lf 7453376396575170412558) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1409392645) (lf 3293511) (lf 1125977980356378638) (lf 1409392645)) (node (lf 19998916652) (lf 1117012565295038554) (lf 1098993765584846930) (lf 19998916652)) (node (lf 1053955576194228362) (lf 9297996782744185028662) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16711999689) (lf 141301337931858) (lf 16711999689) (lf 16711999689))) (node (node (lf 96217938911371) (lf 3219847) (lf 6125057707475405668378) (lf 96217938911371)) (node (lf 33538661834789) (lf 6862900447727854010392) (lf 33538661834789) (lf 33538661834789)) (node (lf 1728595) (lf 9372081032898448162936) (lf 1728595) (lf 1728595)) (node (lf 1117027414004367540) (lf 9076491713382424199176) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 10330573028833030774804) (lf 963859940924637212) (lf 891802890870865956) (lf 10330573028833030774804)) (node (lf 104466222637210) (lf 8855364982673246896156) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564384981) (lf 1157536164438687758) (lf 14564384981) (lf 14564384981)) (node (lf 68727329366077) (lf 76969169551372) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 122608365592731) (lf 819754099167117364) (lf 1098969576329035814) (lf 122608365592731)) (node (lf 1548473) (lf 8855220876281263800364) (lf 1548473) (lf 1548473)) (node (lf 16980353181) (lf 90170758905892) (lf 16980353181) (lf 16980353181)) (node (lf 3178773) (lf 78068681179150) (lf 3178773) (lf 3178773)))) (node (node (node (lf 109961364504713) (lf 3195219) (lf 90167201529876) (lf 109961364504713)) (node (lf 103365905588364) (lf 6715317483540607893520) (lf 103365905588364) (lf 103365905588364)) (node (lf 990906280989769868) (lf 8043681238323460374586) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7584194605) (lf 1108019659557224564) (lf 7584194605) (lf 7584194605))) (node (node (lf 82209907429036952849072140) (lf 3473791) (lf 9002758790178584969242) (lf 82209907429036952849072140)) (node (lf 65424767508531) (lf 6420178592157042720796) (lf 65424767508531) (lf 65424767508531)) (node (lf 51132995624981) (lf 1157533965012746248) (lf 51132995624981) (lf 51132995624981)) (node (lf 140204310192311) (lf 747672312182259720) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 102815008792731) (lf 963859941058854942) (lf 909817291930681380) (lf 102815008792731)) (node (lf 8389107741) (lf 7600833264370896437278) (lf 8389107741) (lf 8389107741)) (node (lf 67626341195859) (lf 91270269943828) (lf 67626341195859) (lf 67626341195859)) (node (lf 115457138711704186634747966) (lf 9224065668171392303116) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1351717) (lf 981884785264377910) (lf 1098989367538040882) (lf 1351717)) (node (lf 1736908) (lf 9371873825534146887724) (lf 1736908) (lf 1736908)) (node (lf 14967070879) (lf 1157540564095877158) (lf 14967070879) (lf 14967070879)) (node (lf 3473693) (lf 9076491716680959082510) (lf 3473693) (lf 3473693)))) (node (node (node (lf 42333143932933) (lf 3440993) (lf 115454224252948) (lf 42333143932933)) (node (lf 104465417232526) (lf 6420241635954756255760) (lf 104465417232526) (lf 104465417232526)) (node (lf 114912858267791) (lf 9150666026733141884986) (lf 114912858267791) (lf 114912858267791)) (node (lf 1648386740299874350) (lf 639585915219591176) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1269907) (lf 981874338628845584) (lf 9076689881661633511450) (lf 1269907)) (node (lf 3825655849) (lf 8043537106642709839900) (lf 3825655849) (lf 3825655849)) (node (lf 52232641470535) (lf 1157515273583230988) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712130745) (lf 891787500392595464) (lf 16712130745) (lf 16712130745))) (node (node (lf 8043618172539944263818) (lf 981877088682983464) (lf 1125990074984284196) (lf 8043618172539944263818)) (node (lf 8523341883) (lf 7527109338470707314718) (lf 8523341883) (lf 8523341883)) (node (lf 122610245001371) (lf 88521021210650) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105599) (lf 747674511339733004) (lf 2105599) (lf 2105599))) (node (node (lf 1324087980348211239) (lf 963880282359513160) (lf 1126035154961088562) (lf 1324087980348211239)) (node (lf 12101460473106039095304) (lf 9150422825756193669166) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 106390194915959185433296928) (lf 134151224066098) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3457321) (lf 747675610851360782) (lf 3457321) (lf 3457321)))) (node (node (node (lf 918820095555379338) (lf 3457393) (lf 1098989367538040852) (lf 918820095555379338)) (node (lf 11879702673) (lf 8043618164838932889616) (lf 11879702673) (lf 11879702673)) (node (lf 7583965261) (lf 9298140911126400680014) (lf 7583965261) (lf 7583965261)) (node (lf 2007157) (lf 909801896485748744) (lf 2007157) (lf 2007157))) (node (node (lf 14429659283) (lf 981874339165716504) (lf 1125984577426128922) (lf 14429659283)) (node (lf 12416524441) (lf 7822230220953321111580) (lf 12416524441) (lf 12416524441)) (node (lf 135804653068487) (lf 141296773791758) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204713140443) (lf 1107960283043577864) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 990895282853224602) (lf 1116987276527599660) (lf 9224263840848648126502) (lf 990895282853224602)) (node (lf 17114325151) (lf 8855419026968287068190) (lf 17114325151) (lf 17114325151)) (node (lf 6241869853) (lf 1157560354500165658) (lf 6241869853) (lf 6241869853)) (node (lf 3482023) (lf 9224263826554996965388) (lf 3482023) (lf 3482023))) (node (node (lf 10920724719606218129416) (lf 981897979403911246) (lf 1126008766681956422) (lf 10920724719606218129416)) (node (lf 50033081294923) (lf 9372026949020989390894) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925351) (lf 1157560357452955718) (lf 1925351) (lf 1925351)) (node (lf 3424565) (lf 9076689875064563744782) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 22541129293829) (lf 3539273) (lf 84665750994964) (lf 22541129293829)) (node (lf 7315267629) (lf 1135039058432458864) (lf 137447141654636) (lf 7315267629)) (node (lf 59928820162635) (lf 9150512902146787754038) (lf 59928820162635) (lf 59928820162635)) (node (lf 16712081577) (lf 1157560358258262098) (lf 16712081577) (lf 16712081577))) (node (node (lf 783713206245908618) (lf 3342715) (lf 7748371185964799000602) (lf 783713206245908618)) (node (lf 64324987297813) (lf 6715425574329711493144) (lf 64324987297813) (lf 64324987297813)) (node (lf 185823505580115) (lf 725156514947497992) (lf 185823505580115) (lf 185823505580115)) (node (lf 69827109511255) (lf 7305649318299359805448) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14564139161) (lf 1134996726765027356) (lf 90167335862308) (lf 14564139161)) (node (lf 137451571470490) (lf 9150566931048665137180) (lf 137451571470490) (lf 137451571470490)) (node (lf 14564368585) (lf 78072707817486) (lf 14564368585) (lf 14564368585)) (node (lf 139105067245789) (lf 76973061865484) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 8191210140627843104910) (lf 927840490224205876) (lf 9224471006431507546150) (lf 8191210140627843104910)) (node (lf 1515697) (lf 7379535393577343860780) (lf 1515697) (lf 1515697)) (node (lf 6376087631) (lf 1107975676205760545) (lf 6376087631) (lf 6376087631)) (node (lf 3408153) (lf 78072707710990) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10403029131) (lf 3342675) (lf 1125990074983677972) (lf 10403029131)) (node (lf 3288719399) (lf 7822122127965194256400) (lf 3288719399) (lf 3288719399)) (node (lf 44535523139599) (lf 8043708259921224646714) (lf 44535523139599) (lf 44535523139599)) (node (lf 8389501005) (lf 1157562559697469558) (lf 8389501005) (lf 8389501005))) (node (node (lf 97316511015053) (lf 734172510832263184) (lf 909811792090644506) (lf 97316511015053)) (node (lf 65425170161703) (lf 7379409283991684235292) (lf 65425170161703) (lf 65425170161703)) (node (lf 12544308438262711230484) (lf 141296371875848) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 9372063017957968232630) (lf 9224119709167897591816) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 102814874558603) (lf 1134996726899245086) (lf 9224281854147646013476) (lf 102814874558603)) (node (lf 16980091067) (lf 9371720695450234617886) (lf 16980091067) (lf 16980091067)) (node (lf 50033349713947) (lf 108862456250388) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204578889951) (lf 7453223273088327909388) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 3557105701) (lf 900822190994817082) (lf 115456103563314) (lf 3557105701)) (node (lf 1468220762757857351) (lf 9372080991117006307372) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 17114587343) (lf 141298385141798) (lf 17114587343) (lf 17114587343)) (node (lf 3408159) (lf 7305649321597894688782) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9887797121270329483268) (lf 3539297) (lf 135247849472020) (lf 9887797121270329483268)) (node (lf 3288719405) (lf 7600833256674315042832) (lf 3288719405) (lf 3288719405)) (node (lf 122609439662223) (lf 9372062984415078187066) (lf 122609439662223) (lf 122609439662223)) (node (lf 111225898279995991998988336) (lf 7305550239107557474312) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 29139004497941) (lf 1144003925214478352) (lf 909811794506760218) (lf 29139004497941)) (node (lf 3825639449) (lf 7379472334386467536924) (lf 3825639449) (lf 3825639449)) (node (lf 12618104422856315822150) (lf 891801246301208588) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 16711884985) (lf 909801898767892488) (lf 16711884985) (lf 16711884985))) (node (node (lf 15944730714125) (lf 1144006675268616232) (lf 891803990382493734) (lf 15944730714125)) (node (lf 4228243487) (lf 8043618172535514284062) (lf 4228243487) (lf 4228243487)) (node (lf 138003407855771) (lf 891797397272313882) (lf 138003407855771) (lf 138003407855771)) (node (lf 3162371) (lf 891789696731332620) (lf 3162371) (lf 3162371))) (node (node (lf 100617059377319) (lf 1135017068199903304) (lf 9002920943954426413126) (lf 100617059377319)) (node (lf 1646791) (lf 7896134300734210031662) (lf 1646791) (lf 1646791)) (node (lf 2105567) (lf 137447141163041) (lf 2105567) (lf 2105567)) (node (lf 3195179) (lf 891790796242960398) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1171471) (lf 3211639) (lf 115456103563284) (lf 1171471)) (node (lf 16174686381) (lf 8043708236831480463376) (lf 16174686381) (lf 16174686381)) (node (lf 7583965201) (lf 9372062995410194464846) (lf 7583965201) (lf 7583965201)) (node (lf 8121131061) (lf 1098953083653881864) (lf 8121131061) (lf 8121131061))) (node (node (lf 12282224787) (lf 1144003925751349272) (lf 9076897047244492931098) (lf 12282224787)) (node (lf 4094124083) (lf 9371765730346996776988) (lf 4094124083) (lf 4094124083)) (node (lf 9076798002144061571270) (lf 738678859104550926) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204578791643) (lf 6051171644292049518604) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 34636696870927) (lf 819750800632234030) (lf 9002920926362240368678) (lf 34636696870927)) (node (lf 516145) (lf 9298239963929923944478) (lf 516145) (lf 516145)) (node (lf 8389369933) (lf 1157562553523453978) (lf 8389369933) (lf 8389369933)) (node (lf 3178765) (lf 945832894810177548) (lf 3178765) (lf 3178765))) (node (node (lf 11879653543) (lf 1144027565989544014) (lf 9076743951245441122378) (lf 11879653543)) (node (lf 120410416455883) (lf 9371765743541136310324) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925283) (lf 945866983227408458) (lf 1925283) (lf 1925283)) (node (lf 3391803) (lf 909805197436993550) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 1204363) (lf 3473729) (lf 945833994456023054) (lf 1204363)) (node (lf 11342749833) (lf 1144030864524427348) (lf 1107996566927294538) (lf 11342749833)) (node (lf 129206375243915) (lf 9371864822732938641460) (lf 129206375243915) (lf 129206375243915)) (node (lf 958501) (lf 1098989370558283850) (lf 958501) (lf 958501))) (node (node (lf 1215997190170869775) (lf 3408249) (lf 134148204101652) (lf 1215997190170869775)) (node (lf 1378133375436881971) (lf 9372080975723843518480) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027432137) (lf 9371927891819419615318) (lf 14027432137) (lf 14027432137)) (node (lf 139104664576213) (lf 693629112761401352) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117658348617874) (lf 810737553593761820) (lf 7453232293481722200100) (lf 117658348617874)) (node (lf 3959840795) (lf 8855274910680699322396) (lf 3959840795) (lf 3959840795)) (node (lf 5973401625) (lf 1157516373229092878) (lf 5973401625) (lf 5973401625)) (node (lf 9372081034555501134010) (lf 639588120148426764) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 86441664369572614550798350) (lf 954858789453594670) (lf 9002956955159259398182) (lf 86441664369572614550798350)) (node (lf 401441) (lf 8043618178033072422952) (lf 401441) (lf 401441)) (node (lf 16980353243) (lf 891802896977936420) (lf 16980353243) (lf 16980353243)) (node (lf 3293455) (lf 1107962482066817036) (lf 3293455) (lf 3293455)))) (node (node (node (lf 40134926016521) (lf 3293515) (lf 1098962979258581012) (lf 40134926016521)) (node (lf 59926403915789) (lf 5756068777307456864272) (lf 1126034055449444462) (lf 59926403915789)) (node (lf 14027432139) (lf 9371909859828724056118) (lf 14027432139) (lf 14027432139)) (node (lf 131956832010408) (lf 141303753916524) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 1187857) (lf 3473789) (lf 9224110711864247484442) (lf 1187857)) (node (lf 1098981675520925860) (lf 9371765728147973521432) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 133605361377491) (lf 88519813005320) (lf 133605361377491) (lf 133605361377491)) (node (lf 1684415537855774774) (lf 9002749773083725561864) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 50031738724379) (lf 810737553727979550) (lf 7748524313849688014884) (lf 50031738724379)) (node (lf 4094124061) (lf 6862945487022662680606) (lf 4094124061) (lf 4094124061)) (node (lf 16711884953) (lf 1098956383061966862) (lf 16711884953) (lf 16711884953)) (node (lf 1153060609204125884) (lf 6051225687487578062860) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 270353) (lf 1116991674574110772) (lf 108859033698354) (lf 270353)) (node (lf 2105505) (lf 9297996777246626889772) (lf 2105505) (lf 2105505)) (node (lf 6376054815) (lf 91270270042150) (lf 6376054815) (lf 6376054815)) (node (lf 3244315) (lf 6125012664882062114830) (lf 3244315) (lf 3244315)))) (node (node (node (lf 909811796654784651) (lf 3424599) (lf 91266713174036) (lf 909811796654784651)) (node (lf 7449468943) (lf 9371648630159615164432) (lf 7449468943) (lf 7449468943)) (node (lf 52232104534031) (lf 8043744288718243676218) (lf 52232104534031) (lf 52232104534031)) (node (lf 69826572574799) (lf 7305541231908302716936) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 114910844559501) (lf 810737552788455440) (lf 1107970178647736346) (lf 114910844559501)) (node (lf 16577405111) (lf 8043492070646436053020) (lf 16577405111) (lf 16577405111)) (node (lf 16443416787) (lf 1157503178955145228) (lf 16443416787) (lf 16443416787)) (node (lf 13872528070710259515448) (lf 74774173073416) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 120407194820747) (lf 819747502097350696) (lf 9224317882944665042980) (lf 120407194820747)) (node (lf 16980091053) (lf 9297942726354516951070) (lf 16980091053) (lf 16980091053)) (node (lf 138003542139091) (lf 17247862804) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153061709118423230) (lf 9076536751577721241612) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 10773132750418941878276) (lf 981886984287633466) (lf 135247849947186) (lf 10773132750418941878276)) (node (lf 127007486189767) (lf 8855256906177794457646) (lf 127007486189767) (lf 127007486189767)) (node (lf 778329) (lf 108862456250418) (lf 778329) (lf 778329)) (node (lf 3309861) (lf 9002749776382260445198) (lf 3309861) (lf 3309861)))) (node (node (node (lf 112710479093899) (lf 3244399) (lf 108859033698324) (lf 112710479093899)) (node (lf 3288702993) (lf 6862972500923845558288) (lf 3288702993) (lf 3288702993)) (node (lf 999913480378695822) (lf 9298086866831360507980) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16577896691) (lf 9076437670186895654920) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801187861) (lf 783715955561054232) (lf 945840591525789722) (lf 46732801187861)) (node (lf 12416639157) (lf 6862972507520915324956) (lf 12416639157) (lf 12416639157)) (node (lf 16577667287) (lf 1157540562351046668) (lf 16577667287) (lf 16577667287)) (node (lf 68727731871803) (lf 945830695786921992) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 85835946946058649289785356) (lf 900814494413422636) (lf 1107976775717503014) (lf 85835946946058649289785356)) (node (lf 12819325087) (lf 8043681222930297585694) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029609626) (lf 1157540563290570778) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3285391) (lf 1098955282677383180) (lf 3285391) (lf 3285391))) (node (node (lf 1035927981531652258) (lf 981896879892283468) (lf 9224317901636362715206) (lf 1035927981531652258)) (node (lf 1712329) (lf 9371873826633658515502) (lf 1712329) (lf 1712329)) (node (lf 1810593) (lf 945864784204152902) (lf 1810593) (lf 1810593)) (node (lf 3391789) (lf 1098956382189010958) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 872488965) (lf 3211591) (lf 1125977980356362254) (lf 872488965)) (node (lf 3959808045) (lf 1135024764781297750) (lf 1098993765584830546) (lf 3959808045)) (node (lf 129207314768011) (lf 7600896327959819272246) (lf 129207314768011) (lf 129207314768011)) (node (lf 16577781959) (lf 115459526328402) (lf 16577781959) (lf 16577781959))) (node (node (lf 96217938927759) (lf 3506553) (lf 135247849963540) (lf 96217938927759)) (node (lf 1482805) (lf 6862891440528599253016) (lf 1482805) (lf 1482805)) (node (lf 14027399313) (lf 9372081016405773746266) (lf 14027399313) (lf 14027399313)) (node (lf 139104664330421) (lf 693629116653715464) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1253401) (lf 918823944650850332) (lf 9002758795676143108132) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 8043681221830785957916) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901705) (lf 891801246435426318) (lf 8120901705) (lf 8120901705)) (node (lf 9372076526007534436538) (lf 693631310173995020) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 14966579355) (lf 1116988376039227438) (lf 1098969576329019430) (lf 14966579355)) (node (lf 1564849) (lf 7527055302971760164908) (lf 1564849) (lf 1564849)) (node (lf 14832803997) (lf 945846092506480676) (lf 14832803997) (lf 14832803997)) (node (lf 3457297) (lf 9224470992137856385036) (lf 3457297) (lf 3457297)))) (node (node (node (lf 110512261177481) (lf 3490125) (lf 891802890870751252) (lf 110512261177481)) (node (lf 846773498580074636) (lf 6346382602065745772560) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793849485) (lf 9298276005921082507318) (lf 121509793849485) (lf 121509793849485)) (node (lf 16779141322) (lf 141303619682414) (lf 16779141322) (lf 16779141322))) (node (node (lf 26939175837705) (lf 3383707) (lf 7748380193164053757978) (lf 26939175837705)) (node (lf 1098981675520925860) (lf 9372080980121890029592) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1089990970954113170) (lf 1157516372826439688) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 136905775308983) (lf 7305658325498614562824) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1270064576834273307) (lf 918823944785068062) (lf 9076689887159191650340) (lf 1270064576834273307)) (node (lf 8389107765) (lf 6862963501421172195358) (lf 8389107765) (lf 8389107765)) (node (lf 51133398278171) (lf 1157562552718147598) (lf 51133398278171) (lf 51133398278171)) (node (lf 69827243663455) (lf 693631315676971020) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1319057) (lf 900819991971561526) (lf 945866977925742642) (lf 1319057)) (node (lf 14228750536) (lf 8855355984270085161004) (lf 14228750536) (lf 14228750536)) (node (lf 14967070935) (lf 909818394999078950) (lf 14967070935) (lf 14967070935)) (node (lf 3375389) (lf 7748326143371455447054) (lf 3375389) (lf 3375389)))) (node (node (node (lf 24740957921293) (lf 3318163) (lf 1125991174495322132) (lf 24740957921293)) (node (lf 855780697969049742) (lf 8043492064049366286352) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 100949364644900102929432590) (lf 9150566947541339553850) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1648386740367253550) (lf 630578722004631560) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 7674638256168252850316) (lf 918823943845543952) (lf 891797395863027738) (lf 7674638256168252850316)) (node (lf 1107989974287311014) (lf 9371657643955939688476) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1761367) (lf 725164211797442572) (lf 1761367) (lf 1761367)) (node (lf 16712130805) (lf 7453376393276635529224) (lf 16712130805) (lf 16712130805))) (node (node (lf 6862900449933387776138) (lf 927833893154439208) (lf 1125990074984267812) (lf 6862900449933387776138)) (node (lf 4228341815) (lf 8043591150937750011934) (lf 4228341815) (lf 4228341815)) (node (lf 138003676356819) (lf 738675009941438490) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056893) (lf 7453232280287582666764) (lf 1056893) (lf 1056893))) (node (node (lf 98967590576290) (lf 1144016570873266234) (lf 137447141654578) (lf 98967590576290)) (node (lf 126458200129735) (lf 7600896323561772761134) (lf 126458200129735) (lf 126458200129735)) (node (lf 1056857) (lf 17247862834) (lf 1056857) (lf 1056857)) (node (lf 3309863) (lf 7453232281387094294542) (lf 3309863) (lf 3309863)))) (node (node (node (lf 112711552868493) (lf 3375473) (lf 945866977925742612) (lf 112711552868493)) (node (lf 7583703057) (lf 9371765723749927010320) (lf 7583703057) (lf 7583703057)) (node (lf 5436465225) (lf 9372081008709192351820) (lf 5436465225) (lf 5436465225)) (node (lf 16577880275) (lf 747672307484491784) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182981059645553156100) (lf 900809545872900120) (lf 84669778198554) (lf 10182981059645553156100)) (node (lf 12416622761) (lf 6715425576528734748700) (lf 12416622761) (lf 12416622761)) (node (lf 135804116164807) (lf 1157559254048997388) (lf 135804116164807) (lf 135804116164807)) (node (lf 1702429936633724986) (lf 74774173548552) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 103914386186381) (lf 963864889196724268) (lf 891803992932794406) (lf 103914386186381)) (node (lf 17114325175) (lf 9371873817837565493278) (lf 17114325175) (lf 17114325175)) (node (lf 6241869909) (lf 141297579835418) (lf 6241869909) (lf 6241869909)) (node (lf 3350935) (lf 7748524300655548481548) (lf 3350935) (lf 3350935))) (node (node (lf 22542605918217) (lf 1144026466477916236) (lf 1126008766681940038) (lf 22542605918217)) (node (lf 1646729) (lf 9298140893534214635566) (lf 1646729) (lf 1646729)) (node (lf 2105553) (lf 141300532625478) (lf 2105553) (lf 2105553)) (node (lf 3277107) (lf 891790798793261070) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 2483134469) (lf 3342663) (lf 9224480000436622770190) (lf 2483134469)) (node (lf 19998916654) (lf 1135026963804553306) (lf 1108000964973805650) (lf 19998916654)) (node (lf 1053962173263995018) (lf 9371846809433940754486) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16711999657) (lf 1098993768604794962) (lf 16711999657) (lf 16711999657))) (node (node (lf 113810124955787) (lf 3244411) (lf 738675004639838234) (lf 113810124955787)) (node (lf 29140480991253) (lf 8043492068447412797464) (lf 29140480991253) (lf 29140480991253)) (node (lf 50033618231379) (lf 10805583892) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135041812513849524) (lf 9224065665972369047560) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10330573028833030774792) (lf 981874339434151964) (lf 909817289648783396) (lf 10330573028833030774792)) (node (lf 137451705696443) (lf 8043735265026314502172) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564384969) (lf 945844441963970574) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672658288700) (lf 891789696731086860) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12819095695) (lf 837768497676632116) (lf 1107976775717994534) (lf 12819095695)) (node (lf 1548465) (lf 9297942734051098345516) (lf 1548465) (lf 1548465)) (node (lf 9298154428528259072156) (lf 141298250924068) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3277077) (lf 891790796242714638) (lf 3277077) (lf 3277077)))) (node (node (node (lf 109962438246537) (lf 3227987) (lf 90167335747604) (lf 109962438246537)) (node (lf 103365704188044) (lf 6862891436130552741904) (lf 103365704188044) (lf 103365704188044)) (node (lf 1695823) (lf 8043699252721969889338) (lf 1695823) (lf 1695823)) (node (lf 68727060930637) (lf 1157560360539963508) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 82209907429036952849072136) (lf 3506559) (lf 9076545766473557393434) (lf 82209907429036952849072136)) (node (lf 34638307680295) (lf 6641539521041959993372) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327135158293) (lf 909815644542287880) (lf 64327135158293) (lf 64327135158293)) (node (lf 135805189939383) (lf 747672312316477448) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 120407194837147) (lf 981874339568369694) (lf 909817292064899108) (lf 120407194837147)) (node (lf 12685107381) (lf 8043555122140730982430) (lf 12685107381) (lf 12685107381)) (node (lf 52232909905947) (lf 141298384551956) (lf 52232909905947) (lf 52232909905947)) (node (lf 115457138711704186634616894) (lf 6125057699778824273932) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 29140078370853) (lf 1080963977066709046) (lf 1107996566926999602) (lf 29140078370853)) (node (lf 1630279) (lf 9298140892434703007788) (lf 1630279) (lf 1630279)) (node (lf 14967038159) (lf 141298385125414) (lf 14967038159) (lf 14967038159)) (node (lf 3490077) (lf 9224065669270903930894) (lf 3490077) (lf 3490077)))) (node (node (node (lf 42334217805837) (lf 3473761) (lf 7248166932) (lf 42334217805837)) (node (lf 855780697969049742) (lf 6641602564839673528336) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122609439695047) (lf 9298239979323086733370) (lf 122609439695047) (lf 122609439695047)) (node (lf 1974385) (lf 6051171642093026263048) (lf 1974385) (lf 1974385))) (node (node (lf 1728659) (lf 1080953530431176720) (lf 9224263834251578359834) (lf 1728659)) (node (lf 3825655833) (lf 6420241642551826022428) (lf 3825655833) (lf 3825655833)) (node (lf 65427317907539) (lf 747686058225090572) (lf 65427317907539) (lf 65427317907539)) (node (lf 16712114393) (lf 9002902895471056437256) (lf 16712114393) (lf 16712114393))) (node (node (lf 8043618171440365453450) (lf 1080956280485314600) (lf 9076897052742051069988) (lf 8043618171440365453450)) (node (lf 4228309039) (lf 7600896314765679738910) (lf 4228309039) (lf 4228309039)) (node (lf 138003676356763) (lf 84671052791834) (lf 138003676356763) (lf 138003676356763)) (node (lf 2105597) (lf 9002758782482003574796) (lf 2105597) (lf 2105597))) (node (node (lf 161631296618535) (lf 981894680869027912) (lf 7748542346939895201862) (lf 161631296618535)) (node (lf 1477229061658451976) (lf 9297996778346138517550) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 1827037) (lf 141303619682354) (lf 1827037) (lf 1827037)) (node (lf 3506473) (lf 9002758783581515202574) (lf 3506473) (lf 3506473)))) (node (node (node (lf 918828891648401546) (lf 3482023) (lf 1107996566926999572) (lf 918828891648401546)) (node (lf 16174686383) (lf 9297996761853464100880) (lf 16174686383) (lf 16174686383)) (node (lf 5436448785) (lf 9371927887421373104206) (lf 5436448785) (lf 5436448785)) (node (lf 8389599349) (lf 945830694041583624) (lf 8389599349) (lf 8389599349))) (node (node (lf 12282224793) (lf 1080953530968047640) (lf 1098962979259269146) (lf 12282224793)) (node (lf 16711622825) (lf 8043591149838238384156) (lf 16711622825) (lf 16711622825)) (node (lf 14967038151) (lf 725164211931660302) (lf 14967038151) (lf 14967038151)) (node (lf 140204713140411) (lf 1125974681821495304) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 8117414157133615939724) (lf 1135001675037114412) (lf 7748542329347709157414) (lf 8117414157133615939724)) (node (lf 9371806279240076607646) (lf 9150566932148176764958) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241820749) (lf 1125984577425514522) (lf 6241820749) (lf 6241820749)) (node (lf 3514795) (lf 7748542315054057996300) (lf 3514795) (lf 3514795))) (node (node (lf 101716168335525) (lf 1080977171206242382) (lf 9224480031222948347974) (lf 101716168335525)) (node (lf 181424653697099) (lf 9372062977818008420398) (lf 181424653697099) (lf 181424653697099)) (node (lf 1990887) (lf 1126008769299300422) (lf 1990887) (lf 1990887)) (node (lf 3359031) (lf 9224263827654508593166) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 40133315338245) (lf 3162443) (lf 891797393312530452) (lf 40133315338245)) (node (lf 4094009381) (lf 1144046257687216240) (lf 1108019656671527020) (lf 4094009381)) (node (lf 59929625469003) (lf 9371873831031705026614) (lf 59929625469003) (lf 59929625469003)) (node (lf 16174882985) (lf 1157562557281550418) (lf 16174882985) (lf 16174882985))) (node (node (lf 927828394321764490) (lf 3375485) (lf 738675008532152346) (lf 927828394321764490)) (node (lf 93091568025198314593222676) (lf 6862999526919656341528) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 185823505596499) (lf 630578723279699976) (lf 185823505596499) (lf 185823505596499)) (node (lf 69827109511223) (lf 7453223270889304653832) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 972878685320454280) (lf 1144003926019784732) (lf 1098968476816916516) (lf 972878685320454280)) (node (lf 137451705688218) (lf 9298140883638609985564) (lf 137451705688218) (lf 137451705688218)) (node (lf 16711885013) (lf 88520216395790) (lf 16711885013) (lf 16711885013)) (node (lf 139105067245757) (lf 76973196083212) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1318945) (lf 954862087988478004) (lf 9224480013630762303526) (lf 1318945)) (node (lf 1515681) (lf 7527109346167288709164) (lf 1515681) (lf 1515681)) (node (lf 8523604059) (lf 1107975676944629796) (lf 8523604059) (lf 8523604059)) (node (lf 3424537) (lf 1098956382188765198) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13624254603) (lf 3391829) (lf 91262820859924) (lf 13624254603)) (node (lf 3288719375) (lf 7895909104260166680592) (lf 3288719375) (lf 3288719375)) (node (lf 52232104534087) (lf 8855364999165921312826) (lf 52232104534087) (lf 52232104534087)) (node (lf 8389500973) (lf 630578715964833800) (lf 8389500973) (lf 8389500973))) (node (node (lf 114908697059469) (lf 734173610343907344) (lf 945840589646479386) (lf 114908697059469)) (node (lf 11437512784544570728498) (lf 7526983236581629083676) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 14564368595) (lf 1098966828892192776) (lf 14564368595) (lf 14564368595)) (node (lf 9150697582724241866934) (lf 891787497708077064) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 120407060603019) (lf 1144003926154002462) (lf 945846088949710884) (lf 120407060603019)) (node (lf 12685058221) (lf 6862972508620426952734) (lf 12685058221) (lf 12685058221)) (node (lf 67626072694811) (lf 108860308766740) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204578889919) (lf 7748371178268217606156) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 2751766533) (lf 918836589504331834) (lf 1098993765584617522) (lf 2751766533)) (node (lf 179225630408775) (lf 7600869301964008489006) (lf 179225630408775) (lf 179225630408775)) (node (lf 14966972575) (lf 1157559255793827878) (lf 14966972575) (lf 14966972575)) (node (lf 3440927) (lf 7453223274187839537166) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9887797121271134789636) (lf 3178861) (lf 137447141163028) (lf 9887797121271134789636)) (node (lf 3288719401) (lf 7822194185559232315408) (lf 3288719401) (lf 3288719401)) (node (lf 999913480378728646) (lf 9372026963314640552008) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 13577380161132323012656) (lf 7748272096877392019464) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 46731190542357) (lf 734172511369134104) (lf 9002920919765170602010) (lf 46731190542357)) (node (lf 8120639541) (lf 7527046286976412385308) (lf 8120639541) (lf 8120639541)) (node (lf 119311441748167) (lf 1157533965281181708) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302812229816) (lf 909801898902110216) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 33537051025429) (lf 783720904101576748) (lf 945847186716246054) (lf 33537051025429)) (node (lf 8523341871) (lf 8855274911780210950174) (lf 8523341871) (lf 8523341871)) (node (lf 138003407790235) (lf 1157533966220705818) (lf 138003407790235) (lf 138003407790235)) (node (lf 3195139) (lf 909804095509250060) (lf 3195139) (lf 3195139))) (node (node (lf 127005338443943) (lf 1144024267454660680) (lf 9076707920249398837318) (lf 127005338443943)) (node (lf 13490512009) (lf 8043708253324154880046) (lf 13490512009) (lf 13490512009)) (node (lf 1826977) (lf 137449758998578) (lf 1826977) (lf 1826977)) (node (lf 3244331) (lf 909805195020877838) (lf 3244331) (lf 3244331)))) (node (node (node (lf 25840603766799) (lf 3252619) (lf 1098993765584617492) (lf 25840603766799)) (node (lf 11879653521) (lf 8855364976076177129488) (lf 11879653521) (lf 11879653521)) (node (lf 14027448525) (lf 9372081009808703979598) (lf 14027448525) (lf 14027448525)) (node (lf 66528305913909) (lf 1107960283042840584) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429708435) (lf 734173611149213724) (lf 9224470999834437779482) (lf 14429708435)) (node (lf 4094124059) (lf 7379535384781250838556) (lf 4094124059) (lf 4094124059)) (node (lf 1777753) (lf 738668412871671822) (lf 1777753) (lf 1777753)) (node (lf 140204578660539) (lf 6124958620587021942796) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 52228882915343) (lf 837765199141748782) (lf 9076707902657212792870) (lf 52228882915343)) (node (lf 516129) (lf 9372026940224896368670) (lf 516129) (lf 516129)) (node (lf 6241755165) (lf 747687708901818404) (lf 6241755165) (lf 6241755165)) (node (lf 3244301) (lf 945832894944395276) (lf 3244301) (lf 3244301))) (node (node (lf 12416524455) (lf 981901277938794580) (lf 111058057265226) (lf 12416524455)) (node (lf 129206509478091) (lf 7822257255745224917044) (lf 129206509478091) (lf 129206509478091)) (node (lf 1990819) (lf 141300801044554) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 9002920913168100835342) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 1335435) (lf 3506497) (lf 9224317870850037137422) (lf 1335435)) (node (lf 11879653513) (lf 981902377450422358) (lf 9076897073632771997770) (lf 11879653513)) (node (lf 129207314800843) (lf 8855364995867386429492) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023655) (lf 1157559258209747018) (lf 2023655) (lf 2023655))) (node (node (lf 1216014783430656015) (lf 3424633) (lf 135247849947156) (lf 1216014783430656015)) (node (lf 168228903354419) (lf 5829873772398985314328) (lf 168228903354419) (lf 168228903354419)) (node (lf 16174948557) (lf 9372026971011221946454) (lf 16174948557) (lf 16174948557)) (node (lf 139104933028053) (lf 7305604282303086018568) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117659959230610) (lf 819744752848519196) (lf 7748380198661611896868) (lf 117659959230610)) (node (lf 8254873651) (lf 9150422815860589019164) (lf 8254873651) (lf 8254873651)) (node (lf 5973385289) (lf 88520215904270) (lf 5973385289) (lf 5973385289)) (node (lf 9372081034555501002938) (lf 639588120282644492) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 10551960982613844549646) (lf 963865988708352046) (lf 9076743931454231822374) (lf 10551960982613844549646)) (node (lf 96718788214909369626001440) (lf 9372026945722454507560) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853149) (lf 891802894830452772) (lf 14832853149) (lf 14832853149)) (node (lf 3375377) (lf 1125976880844734476) (lf 3375377) (lf 3375377)))) (node (node (node (lf 40134926082057) (lf 3342667) (lf 1125984577425457172) (lf 40134926082057)) (node (lf 90673421238059478307602444) (lf 6346364587667236257808) (lf 1126035154961088622) (lf 90673421238059478307602444)) (node (lf 114912724082829) (lf 9371927874227233570870) (lf 114912724082829) (lf 114912724082829)) (node (lf 136354878521512) (lf 137449758998636) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 9346855575561) (lf 3506557) (lf 747682203894595610) (lf 9346855575561)) (node (lf 134153036562613) (lf 8043618169236979400728) (lf 134153036562613) (lf 134153036562613)) (node (lf 1089990970954121427) (lf 141296371138568) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 140204444672231) (lf 9076536749378697986056) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 50031738740763) (lf 819744752982736926) (lf 891802893421166628) (lf 50031738740763)) (node (lf 8389107771) (lf 8043537107742221467678) (lf 8389107771) (lf 8389107771)) (node (lf 1794139) (lf 1157559254183215118) (lf 1794139) (lf 1794139)) (node (lf 2089087) (lf 6125012663782550487052) (lf 2089087) (lf 2089087))) (node (node (lf 1319071) (lf 1135006073083625524) (lf 1098987168514752562) (lf 1319071)) (node (lf 9445588753034933305504) (lf 9371783753541599313964) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604047) (lf 141298384650278) (lf 8523604047) (lf 8523604047)) (node (lf 3277083) (lf 693632411296284686) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1155085) (lf 3539287) (lf 91266847391764) (lf 1155085)) (node (lf 61026049777679) (lf 6346391609265000529936) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197556239) (lf 9298122885732774887482) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826572574767) (lf 7453115184498247565320) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 114910844559497) (lf 819744752043212816) (lf 1125984577425653786) (lf 114910844559497)) (node (lf 135802505322663) (lf 8855148809891132719132) (lf 135802505322663) (lf 135802505322663)) (node (lf 16443449557) (lf 88520081440780) (lf 16443449557) (lf 16443449557)) (node (lf 113643749955258445950812216) (lf 1098953083654127624) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 120409073901723) (lf 837761900606865448) (lf 90167336337444) (lf 120409073901723)) (node (lf 16980091037) (lf 9371729702649489375262) (lf 16980091037) (lf 16980091037)) (node (lf 138003542139083) (lf 141303619682324) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153061708849987774) (lf 9224110704167666089996) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 99517413531813) (lf 1080966176089964602) (lf 137447141638194) (lf 99517413531813)) (node (lf 1035945575865450695) (lf 9150404811357684154414) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 778321) (lf 111061479538738) (lf 778321) (lf 778321)) (node (lf 3211559) (lf 9076536752677232869390) (lf 3211559) (lf 3211559)))) (node (node (node (lf 112711552835723) (lf 3285391) (lf 1098987168514752532) (lf 112711552835723)) (node (lf 7583703085) (lf 7600842263873569800208) (lf 7583703085) (lf 7583703085)) (node (lf 999912930287337614) (lf 9298113888429124780108) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846332147) (lf 9224011622776840503304) (lf 16846332147) (lf 16846332147))) (node (node (lf 46732801122309) (lf 810737553325326360) (lf 9002956948562189631514) (lf 46732801122309)) (node (lf 12416639145) (lf 7600842270470639566876) (lf 12416639145) (lf 12416639145)) (node (lf 122609976631495) (lf 141296640294924) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827243499579) (lf 945830695921139720) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 85837127663781805736280084) (lf 918828892922937388) (lf 1125991174495420454) (lf 85837127663781805736280084)) (node (lf 17114325179) (lf 8855355976573503766558) (lf 17114325179) (lf 17114325179)) (node (lf 9224362949183415074970) (lf 88521021685786) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293443) (lf 1107962482066341900) (lf 3293443) (lf 3293443))) (node (node (lf 1384489) (lf 1080976071694614604) (lf 108859034009670) (lf 1384489)) (node (lf 14027399305) (lf 9150548926545760272430) (lf 14027399305) (lf 14027399305)) (node (lf 1777873) (lf 108862456561734) (lf 1777873) (lf 1777873)) (node (lf 3506477) (lf 1107963581577969678) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1409359877) (lf 3227975) (lf 1098956382189502478) (lf 1409359877)) (node (lf 163831125229612) (lf 1144031964036055126) (lf 1108000964973789266) (lf 163831125229612)) (node (lf 1053962173398221003) (lf 8043618185729653817398) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16577781927) (lf 141301337915474) (lf 16577781927) (lf 16577781927))) (node (node (lf 113810124972175) (lf 3539321) (lf 1108019656671526932) (lf 113810124972175)) (node (lf 31339638579237) (lf 8043483061248158040088) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948497) (lf 9372063014101892137072) (lf 16174948497) (lf 16174948497)) (node (lf 1135043461982863572) (lf 693629116787933192) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 31337759285257) (lf 927831143905607708) (lf 9076545771971115532324) (lf 31337759285257)) (node (lf 138001394393243) (lf 7822338307344378200092) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973286937) (lf 1157533965415399438) (lf 5973286937) (lf 5973286937)) (node (lf 2072701) (lf 738667307118788620) (lf 2072701) (lf 2072701))) (node (node (lf 105014032031887) (lf 1135002774548742190) (lf 1107976775717978150) (lf 105014032031887)) (node (lf 1564833) (lf 7600842279266732589100) (lf 1564833) (lf 1564833)) (node (lf 16980353229) (lf 1157540563961659428) (lf 16980353229) (lf 16980353229)) (node (lf 3490065) (lf 738668406630416398) (lf 3490065) (lf 3490065)))) (node (node (node (lf 110512261243017) (lf 3359055) (lf 909817289648668692) (lf 110512261243017)) (node (lf 103365905588388) (lf 6420169578360718196752) (lf 103365905588388) (lf 103365905588388)) (node (lf 14027432077) (lf 9372062982216054931510) (lf 14027432077) (lf 14027432077)) (node (lf 8389533805) (lf 141303753916526) (lf 8389533805) (lf 8389533805))) (node (node (lf 44531361882121) (lf 3408255) (lf 747682207786909722) (lf 44531361882121)) (node (lf 1499191) (lf 6198817663272125448220) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 88519813251080) (lf 1744981) (lf 1744981)) (node (lf 140204310421719) (lf 7453232278088559411208) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1270064576834289691) (lf 927831144039825438) (lf 9224263839749136498724) (lf 1270064576834289691)) (node (lf 4094009373) (lf 7379472335485979164702) (lf 4094009373) (lf 4094009373)) (node (lf 51133398212635) (lf 88521021014036) (lf 51133398212635) (lf 51133398212635)) (node (lf 69827243663423) (lf 693631315811188748) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1351843) (lf 927841589735833654) (lf 111057922768946) (lf 1351843)) (node (lf 1671368) (lf 9371864818334892130348) (lf 1671368) (lf 1671368)) (node (lf 14967070927) (lf 1157536166049300518) (lf 14967070927) (lf 14967070927)) (node (lf 3391773) (lf 693632415188598798) (lf 3391773) (lf 3391773)))) (node (node (node (lf 42333143965709) (lf 3375457) (lf 108856349179924) (lf 42333143965709)) (node (lf 104465417232550) (lf 9297870661063897497616) (lf 104465417232550) (lf 104465417232550)) (node (lf 114912858300615) (lf 9298140900131284402234) (lf 114912858300615) (lf 114912858300615)) (node (lf 1648379043718479918) (lf 9076428662987640897544) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 7674638256168252850312) (lf 927831143100301328) (lf 891797395997245466) (lf 7674638256168252850312)) (node (lf 1515577) (lf 6346436651858344083484) (lf 1515577) (lf 1515577)) (node (lf 48934106587207) (lf 1157509776025010188) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554777) (lf 7748524298456525225992) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 8043492070650799079562) (lf 954855490918711336) (lf 1098968476817408036) (lf 8043492070650799079562)) (node (lf 4228341807) (lf 8043600158137004769310) (lf 4228341807) (lf 4228341807)) (node (lf 122610245066907) (lf 747686059164614682) (lf 122610245066907) (lf 122610245066907)) (node (lf 1056889) (lf 7748380185467472363532) (lf 1056889) (lf 1056889))) (node (node (lf 1368103) (lf 927851485340483656) (lf 1108019656671526962) (lf 1368103)) (node (lf 126458200178887) (lf 8043618181331607306286) (lf 126458200178887) (lf 126458200178887)) (node (lf 729121) (lf 10805428274) (lf 729121) (lf 729121)) (node (lf 3326247) (lf 7748380186566983991310) (lf 3326247) (lf 3326247)))) (node (node (node (lf 112711552966797) (lf 3408241) (lf 111057922768916) (lf 112711552966797)) (node (lf 11879702701) (lf 7527109330774125920272) (lf 11879702701) (lf 11879702701)) (node (lf 7583965263) (lf 9150548944137946316878) (lf 7583965263) (lf 7583965263)) (node (lf 16846315731) (lf 74770146295816) (lf 16846315731) (lf 16846315731))) (node (node (lf 10671562899) (lf 927831143637172248) (lf 1098962979259252762) (lf 10671562899)) (node (lf 12416622745) (lf 6862999529118679597084) (lf 12416622745) (lf 12416622745)) (node (lf 14430134471) (lf 1157562552583929868) (lf 14430134471) (lf 14430134471)) (node (lf 140204713140467) (lf 1098953083654602760) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 121506572230797) (lf 981879287706239020) (lf 891803993067012134) (lf 121506572230797)) (node (lf 12819226783) (lf 8043735266125826129950) (lf 12819226783) (lf 12819226783)) (node (lf 6241869901) (lf 1098966830100152346) (lf 6241869901) (lf 6241869901)) (node (lf 3416479) (lf 891789699281633292) (lf 3416479) (lf 3416479))) (node (node (lf 31338833174537) (lf 954876381639639118) (lf 1098987168515080262) (lf 31338833174537)) (node (lf 14027399305) (lf 9371927869829187059758) (lf 14027399305) (lf 14027399305)) (node (lf 1712289) (lf 1098987171535028294) (lf 1712289) (lf 1712289)) (node (lf 3309875) (lf 891790798927478798) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 2483200005) (lf 3424585) (lf 738675003700232212) (lf 2483200005)) (node (lf 1417261) (lf 1144034163059310682) (lf 9224480037820018114642) (lf 1417261)) (node (lf 1053962173398212746) (lf 9371864823832450269238) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 15503794345) (lf 1157559258746617938) (lf 15503794345) (lf 15503794345))) (node (node (lf 113811198697611) (lf 3277179) (lf 7305649328194964455450) (lf 113811198697611)) (node (lf 64324987412517) (lf 7527046284777389129752) (lf 64324987412517) (lf 64324987412517)) (node (lf 1522266157846528083) (lf 88521021857818) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1135043461982617780) (lf 6125057697579801018376) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 84628054252200188107194376) (lf 1080953531236483100) (lf 945846087204618276) (lf 84628054252200188107194376)) (node (lf 1126004373065261210) (lf 9298113862040845713436) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885015) (lf 1157540562485264398) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672121417788) (lf 909804095509004300) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14966579343) (lf 900818892459933748) (lf 1125991174495911974) (lf 14966579343)) (node (lf 1548449) (lf 9371729710346070769708) (lf 1548449) (lf 1548449)) (node (lf 1826911) (lf 1098968479837356068) (lf 1826911) (lf 1826911)) (node (lf 3293461) (lf 945833992576466958) (lf 3293461) (lf 3293461)))) (node (node (node (lf 109962438312073) (lf 3277139) (lf 1098968476816801812) (lf 109962438312073)) (node (lf 846773498580074636) (lf 7526974222785304559632) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535523139655) (lf 8855355991966666555450) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727060930605) (lf 1157562559563251828) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82209907429036952849055752) (lf 3539327) (lf 9224119719063502241818) (lf 82209907429036952849055752)) (node (lf 65425170161715) (lf 6715326497336932417564) (lf 65425170161715) (lf 65425170161715)) (node (lf 12544308438262711230546) (lf 945844441561317384) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9372063017957968363734) (lf 9002758780282980319240) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 102814874558611) (lf 1080953531370700830) (lf 9002920925262728740900) (lf 102814874558611)) (node (lf 12685107373) (lf 8855211861385427648542) (lf 12685107373) (lf 12685107373)) (node (lf 52232909840411) (lf 10804936724) (lf 52232909840411) (lf 52232909840411)) (node (lf 115457138711704186097745982) (lf 738667308058443788) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 24741763391493) (lf 1116992774085738550) (lf 1126010965704917042) (lf 24741763391493)) (node (lf 47834058006599) (lf 9371927868729675431980) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587351) (lf 91266847391777) (lf 17114587351) (lf 17114587351)) (node (lf 3522845) (lf 6125057700878335901710) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9887652997286160605188) (lf 3490145) (lf 7382384660) (lf 9887652997286160605188)) (node (lf 104465350049934) (lf 6862963493724590800912) (lf 104465350049934) (lf 104465350049934)) (node (lf 113813078204559) (lf 9372026955618059157562) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856946257) (lf 6124958618387998687240) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14161240211) (lf 1116982327450206224) (lf 7748542322750639390746) (lf 14161240211)) (node (lf 8120639543) (lf 6641602571436743295004) (lf 8120639543) (lf 8120639543)) (node (lf 65426781003847) (lf 1157516373094875148) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712114361) (lf 9076689871766028861448) (lf 16712114361) (lf 16712114361))) (node (node (lf 8043618172539877081226) (lf 1116985077504344104) (lf 9224471005331995918372) (lf 8043618172539877081226)) (node (lf 4228309023) (lf 7822257243650597011486) (lf 4228309023) (lf 4228309023)) (node (lf 138003407855819) (lf 141297579343898) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105593) (lf 9076545758776975998988) (lf 2105593) (lf 2105593))) (node (node (lf 161631833489447) (lf 1080973872671359048) (lf 909835983628353606) (lf 161631833489447)) (node (lf 14027399367) (lf 9371783754641110941742) (lf 14027399367) (lf 14027399367)) (node (lf 1827033) (lf 135247849472033) (lf 1827033) (lf 1827033)) (node (lf 3522857) (lf 9076545759876487626766) (lf 3522857) (lf 3522857)))) (node (node (node (lf 918828892453707914) (lf 3506545) (lf 1126010965704917012) (lf 918828892453707914)) (node (lf 11879686313) (lf 9371783738148436525072) (lf 11879686313) (lf 11879686313)) (node (lf 7583965257) (lf 9298239990318203011150) (lf 7583965257) (lf 7583965257)) (node (lf 68727597867093) (lf 74774038609928) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14429708441) (lf 1116982327987077144) (lf 1107970178648227866) (lf 14429708441)) (node (lf 16711622809) (lf 9371756723147742019612) (lf 16711622809) (lf 16711622809)) (node (lf 16577716439) (lf 693632416597884942) (lf 16577716439) (lf 16577716439)) (node (lf 139105067163867) (lf 639588114242846732) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 990895282853224588) (lf 1144008874291871788) (lf 909818391442309158) (lf 990895282853224588)) (node (lf 516157) (lf 9298140884738121613342) (lf 516157) (lf 516157)) (node (lf 8389369941) (lf 1125988427864424474) (lf 8389369941) (lf 8389369941)) (node (lf 3547567) (lf 909804097791148044) (lf 3547567) (lf 3547567))) (node (node (lf 92919941079177) (lf 1117005968225271886) (lf 945866979670638666) (lf 92919941079177)) (node (lf 181425459003467) (lf 9372080992216517935150) (lf 181425459003467) (lf 181425459003467)) (node (lf 1892515) (lf 1126008767151816774) (lf 1892515) (lf 1892515)) (node (lf 3506487) (lf 7748542316153569624078) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 40134925950981) (lf 3195211) (lf 909811792090447892) (lf 40134925950981)) (node (lf 3020201997) (lf 1135043456478969976) (lf 1126034055449444460) (lf 3020201997)) (node (lf 59928551710733) (lf 9371900852629469298742) (lf 59928551710733) (lf 59928551710733)) (node (lf 16711753897) (lf 17247879276) (lf 16711753897) (lf 16711753897))) (node (node (lf 927837190414786698) (lf 3391869) (lf 738675008666370074) (lf 927837190414786698)) (node (lf 134702591025317) (lf 7822230218754297856024) (lf 134702591025317) (lf 134702591025317)) (node (lf 120410953392339) (lf 1157502079175065608) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528440148023) (lf 7748371176069194350600) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1269787) (lf 756694358199435294) (lf 1107975676205875236) (lf 1269787)) (node (lf 1548349) (lf 9371927859933582409756) (lf 1548349) (lf 1548349)) (node (lf 14564368537) (lf 78073983516686) (lf 14564368537) (lf 14564368537)) (node (lf 1153060609606975708) (lf 1098955282677137420) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 270367) (lf 963869287243235380) (lf 909835981346619442) (lf 270367)) (node (lf 2105529) (lf 7600896322462261133356) (lf 2105529) (lf 2105529)) (node (lf 6376087583) (lf 1157560355171254308) (lf 6376087583) (lf 6376087583)) (node (lf 3473689) (lf 1107963581577723918) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10403045515) (lf 3424597) (lf 891803990382395412) (lf 10403045515)) (node (lf 4228243495) (lf 8043483056850111528976) (lf 4228243495) (lf 4228243495)) (node (lf 61028197556295) (lf 9298086856935755857978) (lf 61028197556295) (lf 61028197556295)) (node (lf 7315497005) (lf 6051162634893771505672) (lf 7315497005) (lf 7315497005))) (node (node (lf 114908697059465) (lf 756694357259911184) (lf 84669643505690) (lf 114908697059465)) (node (lf 11437512784544570728486) (lf 7600770212876601507868) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 134704738771155) (lf 1157559253780561928) (lf 134704738771155) (lf 134704738771155)) (node (lf 9372063017957162926262) (lf 909801896485994504) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 120409073885339) (lf 774711505823563816) (lf 945846089083928612) (lf 120409073885339)) (node (lf 12685058205) (lf 7600842271570151194654) (lf 12685058205) (lf 12685058205)) (node (lf 67626072629275) (lf 141300532297748) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204310257855) (lf 738667311950757900) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 3557138469) (lf 927843788759089210) (lf 1126015363751493682) (lf 3557138469)) (node (lf 179226167279687) (lf 6863008546213539004462) (lf 179226167279687) (lf 179226167279687)) (node (lf 17114587295) (lf 1157560355305472038) (lf 17114587295) (lf 17114587295)) (node (lf 3473695) (lf 7748371179367729233934) (lf 3473695) (lf 3473695)))) (node (node (node (lf 95117487743115) (lf 3309933) (lf 909835981346619412) (lf 95117487743115)) (node (lf 3288719377) (lf 8043555114444149587984) (lf 3288719377) (lf 3288719377)) (node (lf 8191291231262545068174) (lf 9372081006510169096264) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161132188794928) (lf 639585921125171208) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 46732801155093) (lf 734173610880778264) (lf 9076707896060143026202) (lf 46732801155093)) (node (lf 3825541145) (lf 8043555121041219354652) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415315) (lf 909815644810723340) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056315) (lf 9002920909869565952008) (lf 2056315) (lf 2056315))) (node (node (lf 51129237069845) (lf 810742501865848876) (lf 91266713272358) (lf 51129237069845)) (node (lf 8523341855) (lf 9150422816960100646942) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956933029675210) (lf 909815645750247450) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3219847) (lf 945832893065084940) (lf 3219847) (lf 3219847))) (node (node (lf 8486322024707362447522) (lf 927853684363739212) (lf 9224281872839343685702) (lf 8486322024707362447522)) (node (lf 14027399367) (lf 8855364992568851546158) (lf 14027399367) (lf 14027399367)) (node (lf 1810649) (lf 141304022384690) (lf 1810649) (lf 1810649)) (node (lf 3260715) (lf 945833992576712718) (lf 3260715) (lf 3260715)))) (node (node (node (lf 43432789811215) (lf 3277175) (lf 1108000964973576212) (lf 43432789811215)) (node (lf 16174686377) (lf 8855419019271705673744) (lf 16174686377) (lf 16174686377)) (node (lf 14027448521) (lf 9372026969911710318676) (lf 14027448521) (lf 14027448521)) (node (lf 8389566517) (lf 1125974681820758024) (lf 8389566517) (lf 8389566517))) (node (node (lf 14429905043) (lf 756694358065217564) (lf 9224480007033692536858) (lf 14429905043)) (node (lf 4228341811) (lf 7527109337371195686940) (lf 4228341811) (lf 4228341811)) (node (lf 5973401685) (lf 747675606019481614) (lf 5973401685) (lf 5973401685)) (node (lf 138005018534075) (lf 639588116256112652) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 52231030431771) (lf 900815593925050414) (lf 9224281855247157641254) (lf 52231030431771)) (node (lf 499761) (lf 9372080983420424912926) (lf 499761) (lf 499761)) (node (lf 8389369885) (lf 1157516374705487908) (lf 8389369885) (lf 8389369885)) (node (lf 3293453) (lf 9076743917160580661260) (lf 3293453) (lf 3293453))) (node (node (lf 11342766217) (lf 1080980469741125716) (lf 1098989367538319434) (lf 11342766217)) (node (lf 113813212455051) (lf 8043618184630142189620) (lf 113813212455051) (lf 113813212455051)) (node (lf 133056612319394) (lf 111058056986657) (lf 133056612319394) (lf 133056612319394)) (node (lf 3375425) (lf 9076707889463073259534) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 1335443) (lf 3522881) (lf 78072708431886) (lf 1335443)) (node (lf 12416524425) (lf 1080981569252753494) (lf 9224480033421971603530) (lf 12416524425)) (node (lf 120410416439435) (lf 9372026952319524274228) (lf 120410416439435) (lf 120410416439435)) (node (lf 1892551) (lf 1157560357721391178) (lf 1892551) (lf 1892551))) (node (node (lf 1216014783430770703) (lf 3449251) (lf 137447141638164) (lf 1216014783430770703)) (node (lf 168229171789875) (lf 6346382606463792283672) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027432081) (lf 9298239996915272777818) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028021) (lf 7453178234893030866952) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 117659959279768) (lf 837759151358033948) (lf 747687705345048612) (lf 117659959279768)) (node (lf 67623924949019) (lf 9297996768450533867548) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901717) (lf 78073983025166) (lf 8120901717) (lf 8120901717)) (node (lf 9372081034554964132026) (lf 9002650696090946486284) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10671579279) (lf 981880387217866798) (lf 9224317884044176670758) (lf 10671579279)) (node (lf 1564861) (lf 9372080988917983051816) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 1157533966891794468) (lf 14832804045) (lf 14832804045)) (node (lf 3408145) (lf 1098955282677874700) (lf 3408145) (lf 3408145)))) (node (node (node (lf 92919001391241) (lf 3391821) (lf 747687700647411732) (lf 92919001391241)) (node (lf 97318390243469) (lf 6862873421732043227152) (lf 9224480056511715786868) (lf 97318390243469)) (node (lf 14832738507) (lf 9150666024534118629430) (lf 14832738507) (lf 14832738507)) (node (lf 136355549610152) (lf 141304022384748) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 26939175854093) (lf 3539325) (lf 7305658335394219212826) (lf 26939175854093)) (node (lf 134152768102564) (lf 8855364980474223640600) (lf 134152768102564) (lf 134152768102564)) (node (lf 1089988771796639890) (lf 725164211529007112) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 140204444672215) (lf 9224110701968642834440) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1270046982769180699) (lf 837759151492251678) (lf 891802893555384356) (lf 1270046982769180699)) (node (lf 4094074925) (lf 6420241643651337650206) (lf 4094074925) (lf 4094074925)) (node (lf 51133398278219) (lf 1107974028549603342) (lf 51133398278219) (lf 51133398278219)) (node (lf 69827243729007) (lf 693631311784656908) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1319069) (lf 1144013272338382900) (lf 1107994367903711282) (lf 1319069)) (node (lf 14295867593) (lf 7600977387255553949740) (lf 14295867593) (lf 14295867593)) (node (lf 6375989279) (lf 891803996489564198) (lf 6375989279) (lf 6375989279)) (node (lf 3293467) (lf 7305604285601620901902) (lf 3293467) (lf 3293467)))) (node (node (node (lf 15944059559941) (lf 3391835) (lf 1098969576328445972) (lf 15944059559941)) (node (lf 97318524477583) (lf 6862900443329807499280) (lf 97318524477583) (lf 97318524477583)) (node (lf 61028197523471) (lf 9371909862027747311674) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856700463) (lf 7748263089678137262088) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 6493974569610265067656) (lf 837759150552727568) (lf 7453376403172240179226) (lf 6493974569610265067656)) (node (lf 16577454263) (lf 9150296715071022415900) (lf 16577454263) (lf 16577454263)) (node (lf 16443482325) (lf 76974471151628) (lf 16443482325) (lf 16443482325)) (node (lf 13872528070710259286072) (lf 1107960283043086344) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 120409073868947) (lf 900812295390167080) (lf 1098968476817391652) (lf 120409073868947)) (node (lf 9298010295745849426076) (lf 6862999530218191224862) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 121510733373595) (lf 135250735710228) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105473) (lf 747674507313201164) (lf 2105473) (lf 2105473))) (node (node (lf 94569275629730) (lf 1116994973108994106) (lf 134148204118066) (lf 94569275629730)) (node (lf 117661570236615) (lf 9371765740242601426990) (lf 117661570236615) (lf 117661570236615)) (node (lf 778273) (lf 141300800766002) (lf 778273) (lf 778273)) (node (lf 3227943) (lf 747675606824828942) (lf 3227943) (lf 3227943)))) (node (node (node (lf 95118293082253) (lf 3309935) (lf 1107994367903711252) (lf 95118293082253)) (node (lf 3288670225) (lf 8855220860888101011472) (lf 3288670225) (lf 3288670225)) (node (lf 1712209) (lf 8855419052257054507084) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 693629111150739464) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981046451145187332) (lf 819744752580083736) (lf 9076743924857162055706) (lf 10182981046451145187332)) (node (lf 12416639129) (lf 8855220867485170778140) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068499) (lf 141296640311308) (lf 135804653068499) (lf 135804653068499)) (node (lf 1702429936701104186) (lf 9002956938666584981512) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 85837127663781805736280076) (lf 927836092177694764) (lf 7453376409769309945894) (lf 85837127663781805736280076)) (node (lf 12819292335) (lf 8855364983772758523934) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956382669815962) (lf 141297579819034) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3318163) (lf 1125976880844259340) (lf 3318163) (lf 3318163))) (node (node (lf 26940786663461) (lf 1117004868713644108) (lf 1098987168515063878) (lf 26940786663461)) (node (lf 1777865) (lf 9371909855430677545006) (lf 1777865) (lf 1777865)) (node (lf 2105561) (lf 141300532609094) (lf 2105561) (lf 2105561)) (node (lf 3195187) (lf 1125977980355887118) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 2483101701) (lf 3260743) (lf 1107963581578461198) (lf 2483101701)) (node (lf 19998818348) (lf 1080983768276009050) (lf 1126015363751706706) (lf 19998818348)) (node (lf 981897982156300426) (lf 8855274924974350483510) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 15503777959) (lf 115459526344786) (lf 15503777959) (lf 15503777959))) (node (node (lf 113811198713999) (lf 3187075) (lf 1126034055449444372) (lf 113811198713999)) (node (lf 31339638579221) (lf 6641539518842936737816) (lf 31339638579221) (lf 31339638579221)) (node (lf 8855378520966094717072) (lf 9372081028500401651824) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1135043461982863540) (lf 9002704737087451774984) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 48929945329673) (lf 954852741669879836) (lf 9224119724561060380708) (lf 48929945329673)) (node (lf 138001528610971) (lf 9298077833243826683932) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901657) (lf 909815644944941070) (lf 8120901657) (lf 8120901657)) (node (lf 68727732084845) (lf 747674506507747340) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 122606218076303) (lf 1144009973803499566) (lf 1125991174495895590) (lf 122606218076303)) (node (lf 2105535) (lf 8043564137036567134252) (lf 2105535) (lf 2105535)) (node (lf 14832738461) (lf 141298250907684) (lf 14832738461) (lf 14832738461)) (node (lf 3522833) (lf 747675606019375118) (lf 3522833) (lf 3522833)))) (node (node (node (lf 92369178460297) (lf 3457359) (lf 945846087204503572) (lf 92369178460297)) (node (lf 96768634421388) (lf 6641530507245635469328) (lf 96768634421388) (lf 96768634421388)) (node (lf 14832738445) (lf 9372080996614564446262) (lf 14832738445) (lf 14832738445)) (node (lf 7584194637) (lf 141304022384750) (lf 7584194637) (lf 7584194637))) (node (node (lf 82208726765350394861289480) (lf 3441023) (lf 747682207921127450) (lf 82208726765350394861289480)) (node (lf 31339772796967) (lf 6346391615862070296604) (lf 31339772796967) (lf 31339772796967)) (node (lf 48933972369429) (lf 891801246032773128) (lf 48933972369429) (lf 48933972369429)) (node (lf 140204310323415) (lf 7748380183268449107976) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 87421711769747) (lf 954852741804097566) (lf 7748542328248197529636) (lf 87421711769747)) (node (lf 8389107757) (lf 7527046288075924013086) (lf 8389107757) (lf 8389107757)) (node (lf 52232909905995) (lf 90170758299668) (lf 52232909905995) (lf 52232909905995)) (node (lf 69826975227999) (lf 9076491715581447454732) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1368227) (lf 963870386754863158) (lf 111058056986674) (lf 1368227)) (node (lf 1736904) (lf 8855364991469339918380) (lf 1736904) (lf 1736904)) (node (lf 17114587355) (lf 945847192018108454) (lf 17114587355) (lf 17114587355)) (node (lf 3440925) (lf 693632415322816526) (lf 3440925) (lf 3440925)))) (node (node (node (lf 42334217707533) (lf 3408225) (lf 111055640870932) (lf 42334217707533)) (node (lf 96768768655502) (lf 9371657637358869921808) (lf 96768768655502) (lf 96768768655502)) (node (lf 114912858300559) (lf 9371927876426256826426) (lf 114912858300559) (lf 114912858300559)) (node (lf 13503584177088541343790) (lf 9224002615577585745928) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 7674638256168252833928) (lf 963859940119330832) (lf 9002902905366661087258) (lf 7674638256168252833928)) (node (lf 3825655861) (lf 6862945485923151052828) (lf 3825655861) (lf 3825655861)) (node (lf 65426915254355) (lf 738678858970333196) (lf 65426915254355) (lf 65426915254355)) (node (lf 16712130777) (lf 891787500258377736) (lf 16712130777) (lf 16712130777))) (node (node (lf 8043618172539944263826) (lf 963862690173468712) (lf 1107975676206366756) (lf 8043618172539944263826)) (node (lf 4228341791) (lf 7379535385880762466334) (lf 4228341791) (lf 4228341791)) (node (lf 138003676356811) (lf 1157516374034399258) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056881) (lf 747674511205515276) (lf 1056881) (lf 1056881))) (node (node (lf 30239724216359) (lf 954873083104755784) (lf 1126034055449444402) (lf 30239724216359)) (node (lf 1646665) (lf 8855274920576303972398) (lf 1646665) (lf 1646665)) (node (lf 663585) (lf 17247879218) (lf 663585) (lf 663585)) (node (lf 3424553) (lf 747675610717143054) (lf 3424553) (lf 3424553)))) (node (node (node (lf 774704907479523466) (lf 3441009) (lf 111058056986644) (lf 774704907479523466)) (node (lf 11879702697) (lf 7600896307069098344464) (lf 11879702697) (lf 11879702697)) (node (lf 5436465169) (lf 9371909873022863589454) (lf 5436465169) (lf 5436465169)) (node (lf 1126035163149394130) (lf 891787497707831304) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 12282175635) (lf 954852741401444376) (lf 1107970178648211482) (lf 12282175635)) (node (lf 16711622837) (lf 7379508363183486566428) (lf 16711622837) (lf 16711622837)) (node (lf 16577650899) (lf 88520215658510) (lf 16577650899) (lf 16577650899)) (node (lf 140204713140459) (lf 1098953083654619144) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 990879889489084556) (lf 1080958479508570156) (lf 9002902911963730853926) (lf 990879889489084556)) (node (lf 17114325167) (lf 8043744273325080887326) (lf 17114325167) (lf 17114325167)) (node (lf 8389369947) (lf 1157559254988521498) (lf 8389369947) (lf 8389369947)) (node (lf 3449251) (lf 891789699415851020) (lf 3449251) (lf 3449251))) (node (node (lf 10920724719606218145800) (lf 963883580894396494) (lf 1107994367904038982) (lf 10920724719606218145800)) (node (lf 1663051) (lf 9298239972726016966702) (lf 1663051) (lf 1663051)) (node (lf 9445732885817342951584) (lf 1157559257941311558) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3326259) (lf 9002902898769591320590) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1122313) (lf 3457353) (lf 747682203089190932) (lf 1122313)) (node (lf 3288703013) (lf 1117024659922944112) (lf 135247849963628) (lf 3288703013)) (node (lf 1679437) (lf 7896134305132256542774) (lf 1679437) (lf 1679437)) (node (lf 16712081609) (lf 1108000967859552338) (lf 16712081609) (lf 16712081609))) (node (node (lf 113811198828687) (lf 3309947) (lf 7453223280784909303834) (lf 113811198828687)) (node (lf 64324987412501) (lf 7600842268271616311320) (lf 64324987412501) (lf 64324987412501)) (node (lf 185823237144659) (lf 137449759055994) (lf 185823237144659) (lf 185823237144659)) (node (lf 2023543) (lf 738665109035188232) (lf 2023543) (lf 2023543))) (node (node (lf 14563877001) (lf 1116982328255512604) (lf 90167201644580) (lf 14563877001)) (node (lf 1126004373065261210) (lf 8855419025868775440412) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384921) (lf 141296774512654) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792886373586534460) (lf 945832893064839180) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 122608365592719) (lf 918833290969448500) (lf 9076897053841562697766) (lf 122608365592719)) (node (lf 2105533) (lf 9371765739143089799212) (lf 2105533) (lf 2105533)) (node (lf 6376087639) (lf 1157559255659610148) (lf 6376087639) (lf 6376087639)) (node (lf 3375385) (lf 78072573493262) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9597722763) (lf 3293523) (lf 1107975676205760532) (lf 9597722763)) (node (lf 1433647) (lf 7600761199080276983824) (lf 1433647) (lf 1433647)) (node (lf 61028331806795) (lf 9298077849736501100602) (lf 61028331806795) (lf 61028331806795)) (node (lf 62129722466349) (lf 1126035157578367094) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 79724190736521) (lf 734170311808974864) (lf 891797393312727066) (lf 79724190736521)) (node (lf 65424633258023) (lf 6862900449926877265948) (lf 65424633258023) (lf 65424633258023)) (node (lf 102762974726248130400632852) (lf 141296371859464) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372063017957968363702) (lf 9076545756577952743432) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 120407060603027) (lf 1116982328389730334) (lf 9076707901557701165092) (lf 120407060603027)) (node (lf 12685107357) (lf 9297933719155262193694) (lf 12685107357) (lf 12685107357)) (node (lf 67626072694859) (lf 108856349040660) (lf 67626072694859) (lf 67626072694859)) (node (lf 115457138711701987074490430) (lf 7305649320498383061004) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 3020234789) (lf 1144014371850010678) (lf 115455969345586) (lf 3020234789)) (node (lf 1468220762757857351) (lf 9372026947921477763116) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967038111) (lf 91270270533670) (lf 14967038111) (lf 14967038111)) (node (lf 3359007) (lf 738668407570071566) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9887797112474236461060) (lf 3514795) (lf 134148203626516) (lf 9887797112474236461060)) (node (lf 1450033) (lf 7527046280379342618640) (lf 1450033) (lf 1450033)) (node (lf 122609439694991) (lf 9298276008120105762874) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129856946225) (lf 639585917232857096) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 15944596496389) (lf 1134996725959720976) (lf 909811794372542490) (lf 15944596496389)) (node (lf 3825639465) (lf 6862963500321660567580) (lf 3825639465) (lf 3825639465)) (node (lf 12618104422856315822162) (lf 88520081686540) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 136905641107641) (lf 9224263824355973709832) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1286173) (lf 1134999476013858856) (lf 9224480012531250675748) (lf 1286173)) (node (lf 8523341879) (lf 7896044219945569435678) (lf 8523341879) (lf 8523341879)) (node (lf 120410684874907) (lf 891801247240732698) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105585) (lf 9224119711366920847372) (lf 2105585) (lf 2105585))) (node (node (lf 161631833538599) (lf 1117002669690388552) (lf 909835983762571334) (lf 161631833538599)) (node (lf 14564270279) (lf 9371864819434403758126) (lf 14564270279) (lf 14564270279)) (node (lf 1827025) (lf 141303753916466) (lf 1827025) (lf 1827025)) (node (lf 3162411) (lf 9224119712466432475150) (lf 3162411) (lf 3162411)))) (node (node (node (lf 918828892453732493) (lf 3539313) (lf 115455969345556) (lf 918828892453732493)) (node (lf 11879686289) (lf 8043699229632225706000) (lf 11879686289) (lf 11879686289)) (node (lf 5436416017) (lf 9372026966613175435342) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867061) (lf 74774172827656) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14429905049) (lf 1134996726496591896) (lf 1125984577426145306) (lf 14429905049)) (node (lf 1531963) (lf 6863008536317934354460) (lf 1531963) (lf 1531963)) (node (lf 16577650887) (lf 1157509776159227918) (lf 16577650887) (lf 16577650887)) (node (lf 139105067032763) (lf 5682236762817187397644) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1302559) (lf 810743601377476654) (lf 909818391576526886) (lf 1302559)) (node (lf 516153) (lf 9371927861033094037534) (lf 516153) (lf 516153)) (node (lf 6241820701) (lf 1125984577896005658) (lf 6241820701) (lf 6241820701)) (node (lf 3383707) (lf 9002920912068589207564) (lf 3383707) (lf 3383707))) (node (node (lf 11342766245) (lf 1135020366734786638) (lf 945866979804856394) (lf 11342766245)) (node (lf 181425459019851) (lf 7822239241346715402292) (lf 181425459019851) (lf 181425459019851)) (node (lf 1990891) (lf 1157562556476244038) (lf 1990891) (lf 1990891)) (node (lf 3522871) (lf 909805197302775822) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 22541666230281) (lf 3244363) (lf 84669643309076) (lf 22541666230281)) (node (lf 7315234853) (lf 1144050655733727352) (lf 1126035154961088620) (lf 7315234853)) (node (lf 12249052440094493458444) (lf 8855401025763917086774) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136355549855944) (lf 134151224066156) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 927837191354318991) (lf 3416479) (lf 9002749782979330211866) (lf 927837191354318991)) (node (lf 134702859460773) (lf 8043591147639215128600) (lf 134702859460773) (lf 134702859460773)) (node (lf 118211795902611) (lf 725157614459142152) (lf 118211795902611) (lf 118211795902611)) (node (lf 69826975031351) (lf 738665112927502344) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 32437673631771) (lf 774708756708950046) (lf 1125990074983792676) (lf 32437673631771)) (node (lf 4094124085) (lf 9372026939125384740892) (lf 4094124085) (lf 4094124085)) (node (lf 16711885001) (lf 141296774529038) (lf 16711885001) (lf 16711885001)) (node (lf 9445872513900345000124) (lf 1107962482066096140) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 270365) (lf 981883685752750132) (lf 945864778902454322) (lf 270365)) (node (lf 1450145) (lf 8043618180232095678508) (lf 1450145) (lf 1450145)) (node (lf 6376054863) (lf 1125990077601628196) (lf 6376054863) (lf 6376054863)) (node (lf 3490073) (lf 1125977980355641358) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13624270987) (lf 3473749) (lf 909818389160312852) (lf 13624270987)) (node (lf 3154436111) (lf 8855139796094808195088) (lf 3154436111) (lf 3154436111)) (node (lf 43435743043599) (lf 9371873833230728282170) (lf 43435743043599) (lf 43435743043599)) (node (lf 68726792233005) (lf 6124949611188743929864) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 114910844559503) (lf 774708755769425936) (lf 84669777723418) (lf 114910844559503)) (node (lf 12416639143) (lf 7822131141761518780444) (lf 12416639143) (lf 12416639143)) (node (lf 14832804051) (lf 1107974028146950152) (lf 14832804051) (lf 14832804051)) (node (lf 9372058511608756486326) (lf 945830694041829384) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 120407194820755) (lf 783718705078321192) (lf 9002956954059747770404) (lf 120407194820755)) (node (lf 16980091061) (lf 8043564129339985739806) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608357357895706) (lf 111061479538708) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153061709118619870) (lf 738667312084975628) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 3020201989) (lf 954865386523361338) (lf 7382859826) (lf 3020201989)) (node (lf 179226167328839) (lf 7600878309163263246382) (lf 179226167328839) (lf 179226167328839)) (node (lf 9371950412022486253726) (lf 1125991177113255974) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3490079) (lf 738668411462385678) (lf 3490079) (lf 3490079)))) (node (node (node (lf 112709673787531) (lf 3342701) (lf 945864778902454292) (lf 112709673787531)) (node (lf 7583703087) (lf 9297933711458680799248) (lf 7583703087) (lf 7583703087)) (node (lf 936862535504150670) (lf 8043708269816829296716) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16174948529) (lf 639585921259388936) (lf 16174948529) (lf 16174948529))) (node (node (lf 29139004465157) (lf 756694357796782104) (lf 9224281848650087874586) (lf 29139004465157)) (node (lf 8120639529) (lf 9297933718055750565916) (lf 8120639529) (lf 8120639529)) (node (lf 14564384979) (lf 1157536164304470028) (lf 14564384979) (lf 14564384979)) (node (lf 69827377979483) (lf 9076707886164538376200) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 33537051025421) (lf 819749701120606252) (lf 91266847490086) (lf 33537051025421)) (node (lf 12819325111) (lf 9297996769550045495326) (lf 12819325111) (lf 12819325111)) (node (lf 8191345281055680184474) (lf 1157536165243994138) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3227907) (lf 76973062111244) (lf 3227907) (lf 3227907))) (node (node (lf 1035923583082487970) (lf 954875282128011340) (lf 945864780647383110) (lf 1035923583082487970)) (node (lf 14564270279) (lf 9150512897748741242926) (lf 14564270279) (lf 14564270279)) (node (lf 1810641) (lf 909835987185123398) (lf 1810641) (lf 1810641)) (node (lf 3309867) (lf 78072573739022) (lf 3309867) (lf 3309867)))) (node (node (node (lf 43433863553039) (lf 3309943) (lf 1126015363751493652) (lf 43433863553039)) (node (lf 16174686353) (lf 9371927853336512643088) (lf 16174686353) (lf 16174686353)) (node (lf 16174948559) (lf 9372081013107238862932) (lf 16174948559) (lf 16174948559)) (node (lf 68727329169461) (lf 6051225685288554807304) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429905055) (lf 774708756574732316) (lf 747687701452734500) (lf 14429905055)) (node (lf 4228341787) (lf 7822257242551085383708) (lf 4228341787) (lf 4228341787)) (node (lf 5973401673) (lf 747686058359308302) (lf 5973401673) (lf 5973401673)) (node (lf 138004481663163) (lf 7305550241306580729868) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 10551960966121102983182) (lf 918829992434565166) (lf 945847188461338662) (lf 10551960966121102983182)) (node (lf 499745) (lf 7379517376979811090472) (lf 499745) (lf 499745)) (node (lf 14832853205) (lf 90170758414372) (lf 14832853205) (lf 14832853205)) (node (lf 3211535) (lf 76973196804108) (lf 3211535) (lf 3211535))) (node (node (lf 11879653541) (lf 1117009266760155220) (lf 1107996566927278154) (lf 11879653541)) (node (lf 129207314784459) (lf 9150422829054728552500) (lf 129207314784459) (lf 129207314784459)) (node (lf 958573) (lf 111061479833674) (lf 958573) (lf 958573)) (node (lf 3408193) (lf 9224281842053018107918) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p41863 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17841d1839702ea2be40048ceb0ea226dc2f583a307420e5c5e3803d0c1e032c9b381e114d607d4025822b172d2f1e6dd875107420e3c01e8d25049608fc5e353679a4a1d442f583a3074232f406680a514d54d961cb838f183e0c52954c66d25514d8e70e82411b654d866fb843d1c5d4d7e182928ca6bb00f40aa535b893620d6000883510ca1d829acc7db10654aa63a987510e02156460f47cd8f9a4aa41de535787b20f229aac0d5007a00229a9c53709314d463a885b90bdd4d3e2c2813b02e505061b1814103314c9e13a81c5264a4c9a9a6c275038a08229a5d34b064a0c8456f534b95ae0cbc58353498e9a14042cb85d0a68f4c5c4004139871e17640cc4135827204d40045345807201ca9a1c1a702e14d0623d83aca633174498c8850a617174498584b8a67f1744399930310994cf619e81a7026e05c2454c8a91156226a99dc1a7066e0d7c1d2522b87320e2491553398cca17f299bc26d04614cd640583bca477071415041518a3213220a7c1510006053a35ec47d0b5a4ccc35e923b0a3217ba999c57f0b020ec2998c3f908b94cbe33486b6a65b1ffc1c2532b8fc24aa41dd5329847e074a35ec47d0d7a17ba993c2090c12078a982d30507094c960d681af04114c8e33186b68d7b0f5c22e46b98d7217cc35e5321807201ba98fc6690d694c761828288a6371dd442c53198d8e4c5e3b78884a62b17443d6889f109d4c4e9778162a623162c987c58f07614c360d3858f00da05ca985c84f2613227c41d48558ee621542e8482b865e1f962bc863f044a10843f2885710554c1e1c28737260b1ff4981c8ab11514c061fc855ea5ff450c29c913899a320cc3d1c87b0f45333e6688ccf07494bf613a833b25f707141154da1870e08b26cfcd9f1b420e923f8c8870fe14be633485fca5ef071497ac33b05454bce1c3838b04594bc630785fca5df1ecc1c2877310094bb66988d3307494bae2c68722a5d345842ff915ca5cf18242fe52e586be0c42971d1550bfe452a970c8650fb94b7e20b83f4a5bb0034816525987e6496410852db87ea4b6640f8832a5af212c44b52d5810e4b4c40652cf86624b3a969c87b0f014b4631484148ebb0eec405875d103a0fca39bc7490e6d4b3e3a5857d070a05a43ff92cd913e1eb2965c74f0cb64b261c2887110e6200a963c66b09551d8e09687a50ec620841fb52c59066224e43d8892911f0f641e2484191562102416c86b115620b242dc88f10b54b0e92c83f4a58300ec2148070a57f08fc92ad255041d4af63ab87530ea231ec3228c74a5771d5c3a9875117ea2fc43198bd6a5730e841c7824ca50319ac94052a5a54a0eea408c84b10214ade11f8212a56b0044948800124ca1e8a3b5c76b0fc11d9e3ef876580021d9c3b252b387ee4ac692c8212a55f1dac3e652ad8f9a4aae1df92a98ed6204a3bfc8910efd49ee93d81d6a4ef0adc93b928ea54f1d5c3aa861f0c420f3c0f283bb03a64a96408884b0f954a8e25683b0a47348e41dd52a1903a0fda94fc4d524a70efc24d924190162244418481f90f6207a60fc7530ea2490460f92530e0d4a3e15b8288a50b0f641e54c1f983e4904947866525094a7621483b0a5370e841cb803b085208b403a52999b26180470e5285a50a374a949c1590022016a942c5ff1b951e464478790983f49043a98751183e17cc942529182b204aa943c6770cea490e143928b093120de4258836a4770fe41d84c2b90ca20d260fd287252219943348c1f2475309e3ab87550ea230b46138643183130861ec861e983f4a4c6158e21039a0e3c1ce82cb1c661d5c3aa87530bce176430f83d909f237bc26a8c1f0c5a3082615d293039a0e3c1ce82cb0a4a1d5c3aa8c2b0ec61f24921529783ca075294ac241041d30ae3aa87530fd620d41428c2b09314a4e15b8e330bfe388a948d241251f1d4c3a89284a51b126c144928b906e212c3f65289848a075a943d2410ea61d443369285a4a61c0a941ce2d087a37c2940c7550ea213bc35a527f82b200440754c2b8cf619fc615527d83aa49ee3e2875d0fce0a2293cc28324ef075c91a87e6a4eb0a143f3875d0f8a07526cbc6011b2d49ce303845aa4e3180c710526f85421a3a936c295050d1de64478778a4d721943f5526987ea499e000881f24cb21ec3af52638c0a38b25f9c69f17e531e634e8c78a4b749341fb4b938eae1d4c92d8b92a4b31f7c926c84b104549063a987510bee18a4929870524b217842ec855f0a4a17c49208d671c3a498c1fb88230ece1f7c92683031b95498e219843d1bce498627683cca4bf10f492ec3f724af0efc91f881ca48349642f085d90abe07341c783a1049a17dc3aa8753248217fc92b8e2aa48314942f8824124ba1d743e287570eaa49040e9525d8fb2207410783f524b71d5c3a986370c7e2fba92cc5e10bb2157c2fb8dfb0eaa1d4c2ff8e0524af130c3464b93972618cc5c8523da47a38aa92ac7d90eba1f140e95253872e0e3c188525182b2016a927c21f1b2549369188e1ca49700dc00452498eaa0e84923c39d0c3e18841f58208a48b1f7c109524383aa49060f28620a47f224440547db90f61f6a91ec5ff1c3948ee70a85ff1c1948e61e7861ea46f1f6491ac8910f8948ce21e83bea4630904109522f8482075a916ce11048236c2915c1af049548a623a82690cb5) (q (ReplayFast.packedGroup 6 0x5c458f83310afa2bd455482250ce2034c0d080450e8e17643d6889d02ce1c4c09086dd0ac232229c2c7570ea20e8c1d0838f006e00e49c7824b02722fc45bd807b1502017c02e8af917ae4e146d942258ea61d443ab8c8f0eaa32342f385e107460e741cb80d301a20a942648171180e31f411286771a894e3e3a987510eae323c2f085d9072e0e3c01b80390076340c60f83170ac634ac62a86e319114e361f08030a7131d5c3aa860718414e163ab875107420e3c03c823f04962fc29a3d34707094e0e0d08115016a4e063cd88870f111dce0d0888b0ee61e7c088537f8a7a322257acaf50eae1d443a98c8f0eaa32343a380ed26fe03c407780d301a22dec58f8c8500da1ae4280869d05aa0d546b88e191bae048408f928718aa1b149b2888d057a1fde3ba87f695eb01143ab875114360e8c1cb838f001200dc01c803b15ea04e458f8b7b27024e1403680f7190a168c9c19388a717090c6dc53898ea61d443ab8c8f066215f40cf8747072e0e3c0b387ab0f661ddc3b987b7114a0604389834f270f1b7418b8c54a70b1d4c3a88757191e0cc42be819f0e8e17842ec8355270a059c3d587b30eee1dcc3db88a503021c4c2ce86dd0ac632229c2c7510eae0e5c1c79382915722ac3f95383823e0c4462a53818ea21d5c3a98c8f0eaa32341ce83970ce219dc1528c06a6ff17841d1839701a205c257ac5e107460e5c57a537da62a059a9bdc88b26eb215c3cf536d807e00229b5c33102d14da633b9374a6cf1744058877110a54cf691d884c8f171e6c44388508ee31dc43c5486b90d648ee45587b690f3224443c4d438eaa1d4c3a886630d6a1adc34784cb055a0a2c634c49725160a12614c7550ea230a2616c039027130a627b86b4984b1f2493582849847080c0e44c1d8eaa1d4c2fd868e980717d430f4bd78eae1d4c3a88bd71806323a60ac5f70d1921be6e58e23073a0e3c43741c9835a0722609c5d10d924c5c4284c038c6e2ee25ebc7570ea22f5a5fcc7570eaa189a5ebc6330c7e2eda57cc7570ea231a43a98c6b0c5a372c57c8d8f0ea22f5c60182931a852f5e1ce839705412f1e1f583ac975b1d5c3aa860903fa18825c0c7510eae31a43a98c6b072e0e8457c8235175a18d46c7839d1a862e046e54b978eea1e3a5c0c2a10526300a57cc7510ea631ac3ab8c6907420e3c438824d17ae18b49b14af5807205c2551c74714d7220c36448718eae1d5430481f70c4121be6d982cb056e01b2436c7ad113e1e6240bc77110e11f8e1ce83970ce20aaa34ac157042a18d4025807719c9089606e80db15e904ee0458bf480db1d5c3aa87530ea21d1c6178c29185a01b460984750a16205c5cb82650c6a1974437876f102a0f4c09d80450ea21a54551806d182617ac1d183a1002e00840678a6a82771d443ab8c2900da304c23a8755185a1d4c6178817172e18d43a382650cba21b43b687e30276388433b8bf9065e0e741cb8225111306c415548178ea204ec3aa8c2d00da1d4c617839d072e205c33b8bf905561d5c3aa81c50c4d1f563ba87d4902f1d443aa8c2d0d2a2a8c170813b0eae30a40368c130a1611d43a98c2f0e8e38843648633111230543b8881707a61d4434a8aa300da304c00b802126d629aa34ac7510eae30a43a98c2f02762e047108633182a2be434a89b70bce178426480d3001201945e34b8182761d443aa8c2d0ea630bc1ce83970cee4da257cc13b0ea21d5c6148755185a1d4c61789b70bce0e8c1ce8397172e18d4710867717f20aac08d8203038d04ee3a8875718521d540368c1308ea1d4c61789b70e8e17841d183970ce2187c2f9868f17022e5c1328635065e1974436876d113a1c5c2be856f15f230940b8933d027600225c0c7550ea61d5c036861f0be61a3c313839d072e48ea34ac06d075d0df63238e1c80db1d443ab8c2900da30542388753185e18cc2bc8755185a1d1c1ce83970d2a0114210882710521db43b8886d114619741be826504d21c5c5cb8b810ce219dc5fc81c505551a563a8806d182a1a5400b85eb07460e84067936714d501b60368c1d1c420e9c3a887550ea6179c2ec868d0cc6199c7118e0d07b2379c27c84d5184530763a88755185a1d4c6178675074e3072036c7510eae30a43a98c2f0c6a2e5c9b68695002e1d5461687470bce17841d1839d072e0e9c60e86750a0e15d436488830eda20ec25c811b1546036c03653678ea21d5c6148753185e18cc672804d26ce2be29bcc04100111a569b6937d0d294db63a88755185a179c1d1839d05c24dfc9b64cbd80ca002234ac7510eaa30b460e85070ea630bc33a875718524dec3198c150c6a2e5c3a383a1072e1b24442876f0f120fac9b58cbd14d609ac34a868d26f217cc6b78234a6f301140358a6b03464de29bfc2df05c22e040168aa2a6fb1d443ab8c290ea630bc1d38c150c664dee1f58cb6a6f311e405a537784d611e432e537586561c5a036caf900da05d29b9c3310afa1b2438b937191064dbe44f889ca6db046c551536b8bd60e8c1d0806b019d381630a85fc9bdf1dd43d04d6f838a1882692c1230dc635e2675ce35060a374a60dcce5043a363a5e3c751072e17841d1817515f226dc2f585d919d635140ac8d6f178e00246f7803d0082349422e8e05087e306a9b4c2a517f14d9e2f083a3072e05d25e3c751136e) (ReplayFast.packedGroup 6 0x5d403180d1176d04ee3a987510eaa324433883a3073a179c08d8aab05c21d1c28786c91116215c3cf8885110e20043ab838f18ba189c30f85f30c0a181c304868f269a2ee4165886f17ae31ac3a98751185e029c132875519222aac28782e1034228843a383a30bd6179c2ec83a10226008454180cf019a017c03480091642034c19684f90d7204ec0834c1d8cc6306e30285fc980f15f49b58af50e2d2fe627681028f331e6457c4bb780122e161ce8397035a0a8460e4b8187b60eb258fc6631a8612b43464b1d83420b84287811126f61b22584c57d06621c5c0b28af5914a1ece42b87b294d729ac58e8b09024a2b2a535ca6b16c204846274ae98c0e17f2570c3a70d192aa65548309060637723e0c1251af11dd63ba87c0955335e41828d548f6f2be45eb87b695474b2432e4a8188c22982535c123023e2dda530c60726ad22761cb883b874208c23f2c7510fca2ba23ffc30904211f963a9875117ea2fb46928bd48fc7048c6bc47b78ea20e841cb8ce504621eb63d68a4300a629823d6c04d009e2b8207dc3d9075d029e3ab87510bc20e8c1cb80fb014e05d458f479997ae33923bbc3a1072e4bea3b7cd5f083a33323b6c397071e0c4a35cc2d506a60e120a1c3310afa1c4c9b886c4826f22843b7883d097102a61cb83a104562be45eb8c1a814f02a407d87570ea20e841ce8397071e08d45db80a7026e087c6674137814e1d443ab80fb072e0e84054823504422eda053c7510eae02a4053876d113a1d4c64783310afa1d54646874726d21c5c3f18c0681e3014c67240a981520fac054820317f102a63ab8751014e1db40788c7d0f5a050c05487510eae0e8c1ce85e702362aa406c8c070bd60e8407d80cf1502316c5fc8137038a012c5db41438ea21d5c2f583a1074603ec0678a810ea6323c2be819f26d601345c083a718b61d443ab85eb07420e8c07d80cf1502179c1ce811b194a008455440f18ea21d5c41d8753191e15f43aa8c8d0cea141c25c87570ea2179c1d1839d01b603c209bc7510eae17ac1d083a301f6033c54085e7073a327401080f182362aa2054c8710ea21d5c2f583a1074603ec0678a81014e1db441387ad0ea6323c198857d033e17842ec83a715f20134239816719aa107c08e8c1f07de33b42b1937e814f1d4c3a88757191e0cc40cf80fb0eaa32342f583a307421e6444180a7180e02a4554850f05c2044c088801701b6033c63e8a81003e00845c28c5b01e206c40e28bb70096098c1d38af908e61f92078c747073a0e5c35c40a981f61d443aa87570bd60e8c1d080a91502033c01380290c4d02a63a887550eae32340548c85014e301c09b80f105be050c5c240f18ea21d5c0538c07015232143ff819f0ea61d443ab8c8f06621d1c4418137070a213c0a180f08d730aac33886c881e30e8c1ce85e70236028c3a887550eae32342808a1b0e8e0e5c01986b9001203c415286710d891ae63a887550eae32342808753191e15f40cf80fb0e8e17ac2ec86b916f6168c1ac85d117e211cc2378b8118ee02541fe83db08b91ae63ab87510bb20e8c079806d06960d4c62a8bf1012205020a1c3a3073a179c08d80170ea21d543ab8c8d0a02213c3c38753191e15f40cf8a1b0e8e00b462d84770ba24d2405985a3191201e45bd80ed0272050c00440a98ea21d5c3ff8753191e0cc40cf8755191a1d1c07a80f716f601b416a8355070a1d443ab80a7180e1d542f383a3073a046c05481371502009c313413781f61d5c3a8826704c62e1497e8bb681531d5c3a88029005a2a041338b84814f1ffc3dc87990ea61d443ab8c8f0662067c07d8755191a1d1c2f583a307420b6c09a8aa9026e170c2808c8501ea03dc5bd806d06aa0e140c2807901962a0405487570ea20de4053818501ea2dea054c7510eae1d5464681370a16316c2808c850b861e6409a8aa905b61ffc3dc8753191e0cc40cf80fb0e8e03d407b8b7b00da0d541c2818504ce02a45c2802d193904de3a887570eaa323416d8753191e19dc55140f18ea21d543ab8c8d01e203bc642869d00d904d616d819f0a1e036408840fb8ea61d443ab8c8f0eaa32340228af51552068428782e10d72301c53587510eae03ec5bd8af51552068450d85e107460e5c0b8811d007204d49c9800918aa226c09b834f0eee32243db859d03014e4e3a987510eae323c3aa8c8d0d72301c33b832b14361d1c01c81350012315409b8c890ade1b8c38947d190e61f4235cc6b927230e741cb887105414c8e3aa875126454e3e3aa87530986199c346538781a24e1601c8008985b0e1408988010f37221c3cd40fb8fe61d5c3a88a1b01f603e400440fb80da1fcc3a88757143603ec0044a6b963e15f406c936b10da0442112c801070903ee3a887550eae3234112869d01f632123f9c3a3006e30b2112c0d1044904be2f083a3072e04bc0b842258d7207343a887550eae323457a8aa905c2143c3a98c8f0e8e17841d18397071e08940b88671163e1b142be83311102220c3bb876d0fe6227415e871306964e1a35cc7570ea2286c3aa8c8d270a00240688a6b16f603e407d806d190a1ae434e8d711b7a375c60f93651c720c1c62a4a6b8ea21d5c50d938500122bd455482250ce21d5464682e10a1e1d1c9c7876d14d54e3e3a987510eae323c1cb8a1b270a002406885e10746))) (q (ReplayFast.packedGroup 6 0xe3c18b85631c121fcc126809119411fce6af8e09061217842ec85630ea61fcc3938e070c1a36b4120883b979a1b7c5e947f38ea2029c3f28647187d1dbe15681d686fb02a42f985f10eae1d4c3a883a30bd617841d08397071e094468f8d11007601040658cc302e60df468b82210ede20ec38084010f6e1fcc5d5483b99ee1d441cb838f1a560c5c1848b89174a19245ce476f8eae1d443d68b930c9219145d7437d872e00ec41d40a98be617c43ab87530ea217ac2f083ef1aaa29ec01b803d08621dbc60f87030e020bdc29280a915f20fd4411884b0fbe084410980f10c92191463040f199ce088470e40a98bc20e5c1d1817307420e3c62f80a9046e0934959860f087a336c20e8de681531d5c62f83ef06fa02a407892b31726190c672805315cd03c63ab86490c8a4af4588863f01e102a62f585e1086217d41d183a10f9a2f5c05480cf1b6607d40e3437d8eae08443ef884b10460fdc1be86430c922e4262fcce7083a38721bec751014e2f5c1be8b948edf17841cb83a3006e00f40b985eb07de10c42ec83a1071e0c5c2b1876f18be33c46318d3d0fc5318e3a985eb07de17842188af918c6324262fcaf90eae319c6198c5f0c8633323b7c3ef0bc217642b18397074605cc3ab8751193a1dbc184853d187231245808c4f173e190c0298ce68edf1dbc6b34bb3973e1b845d94c9d99da10747134a7b9aaa0e841c782511a3e29ec01c8cb11aaa0e841f7838f04a2347c53d803919ee17842ec8397193929ee68b83ef0bd6178453d843119860904110841d1715355644e803700723554658cc1f1961355644e8037007233dc1f785e10bb20e5c1c78c9d862e158c6958c9d061214f461c4d45a586084269ec609049934ce1f785e10bb2158c1fa83f319e21f8e3f18d258c92191c05347e38eae1f943218bcf15ce1b943f14cf19ad614f47174ccd9ad60c247174cc9887a181c6864cb9848232c63048d02994b18246d64a7b8bd6178421885d9198634446818d170c1e10742308d1f1a1a10f453d4ca194d618343938e06993b1d441d0838f1a3e33dc695843d0a7a3434307860b04a634a439380a70c8e2fb2648cced0bd617842188e27083a29ea5b5c7570ea22dac5b386451679318e36f8c6298eb17cc2f887530ea21c0c0a4870087870f0c1d64a7b95f21d5c3a98c610fe7190c5d3863518c501763f987570ea62f745b38c7500f629ec02f805d18c218fc5d74781810e00049328780991f067c06d82dd02293236010826300964e0a341c6830bf9322e13b80ca97e719341f9924d10cd2f962da84f8978b2f145f98be499130adc18281d7190b48dc1064c7f891a09fc0664c7d868a1c8263dc47b266131de24185810bdd31ae3a7865a98bb122c065465984be196262dc68b0b121c7a62ac75305de1a1c36d4175834e05d2617c27704613026198871497eb48ec44d4bb98ba6175c2184bb78a2616cc23e85ee970f185c30c80329643067423480811557174499e8184904f067c191812302c920663a585750cfe1c5a400c295053241323c5c2e10a1e17443c581108f3300ec20741358cd21c0a089c113074617ac2f083a1072e04d401b803d007e05cc3cc80cf0f9b17ac2f083a1072e08c421887b68f3f08f4965479987d610c41d641358ea61d445108135001118563e681d482e3181494041358f3204d43a987510eaa32441ce83971a8a05c463f867b0c291e663a987510746179c2f0839d072e1e641f5811b155605c463f80db164220040ba4171826a179c2f081708f3304d42f385e1075e05c606984c88227044c1ec817087a70b7c0f8417182261d5c3aa86070c3d044e09a87530ea20e8c2f585e70bc20e841ce8397022603345418171023605d45558b2107a6036430ac2a518110f4e6648ca5014a33c20b8c7530ea228841d185d9071e05c44138b7c82e31d4c3a88171008a17ac1d083a30226033454187551922029c2f385d9073a046c55583d318ba1e6400f8b870c2a1e7c6788d3d00f601f463d92a708ba34cc438929a8f33044c6508cb10f3232e21e9c50f08f209ac0d18021016a0f4c3c7c78f10122062413d387033105c63a88753074628842f08397270e05c2400c1350ea61d4451083a30bce17841ce8397023605c45558039001203540a882a518fe037460447a181aa4e123cfc1350ea61d441ce83971642036c06c8c7f18120e9c15581c500ed044e1f581128f331d4c3a885eb0bb2111c2318c7a82271d443a9811315561d543ab862703fa009c54185eb0bb20e841c7879882271d4c3a887551922317428580a708ea005c0d082e102261e84404881907a51e6623182530ea61d4463d80a717ea191c3a9875118f62fd403f8d1e8f1b21d43bbc8570f191ae613584790161107e44588570f3e04ee0d08112826b04d41f581350ea61d543ab839d072e189c30f82030be649ba09ac7530ea21d5464883a3073a179c08d8aab0a1e0b8433887470d92222c42b879f0342044c09d8885110e2144441889f104e17ac2f083a1072e4e3c35c83a718d6107c0ba80cf16422a0c09a801f009a30245c387770f31107e05384710ea61d445108747074617842ec8397008a4e1c0b88b210af6174420f83ef0abe322c29785351ac51ae63a987510e8e19c41d1839d0bce046c555875519222c742f0839718fe0ec406d8b2102e2) (q (ReplayFast.packedGroup 6 0x311c27c8ae781a60022531c3bf1017000440588910eb504e61c7839d05961d5c3a9875117aa2f4c5e78bbd0dbe2f341fc8bc90c6604e2394c38f073a0b2c3ab87530d2a09046e782b71822303c3168e1c8cb70e3c1ce82cb0ea21ca434a865b1b721c9c6928c3e8e531d5c3aa875117962f545e88bcf177a1a6c3218e2c8cb70e3c1ce82cb0eae1d1c34a82410472373c15b806d181e302c394846d0cb620b422444019b82298c2004a7b91224cd241dc02b0135100671c92771bb9018e03184011a22182441d44018c0a1002533cbcf0dc22fba531ce2f04823702200c60908012276068805d10c317d400447e38eaa1d443f1440180c6100441dc05d0bd617641d0838f049a181c3f2c45b0f811f8e5e287e30d361a645e047e38ea21d545e2806d0d3a2f9a3e0c18701411ede44888608d2b38b41208dbc880f4ab40eb440187420e3c69580a91a3e34a4128872719720ff63a88cc917c50e8e719938f1c31052664086e1190504e66d98e23056e372a048c6e50dc6044a031c09100c5024e0788c730dc231c2031c5e10bb2158c1cb838f062e024c7048e0107420e3c3048605049a018c70340938c0e024c2f085d90ac60e5c1c783170ea217ac1d0845b027203c43048605049a4a0c5e68bd50e4e33c20a0ce1d087a379a09cc397071e0c5c1d08ccd06121824302824d1ae2018e39380628127389c1cb838f062e024c10987df1096208c30387570ea617ac2ec845b26c230f461d863307e5024e6bc85e10bb2158c30387550ea217ac2ec83a1071e116c9b086090c0a093471c8bdf17c62f6c34c869b024a2f645df80ff167902461cb838f062e02442f085d90ac638246af8e01061209046928dad174a03c2048c5e10bb2158c1cb838f062e17ac048809302720504692927301e105063ab87531c3a33c45cf8c490c6a3132078c7530ea230e461f86df1879024611b85e10bb2158c1cb838f062e0854049813904221f7c425882301e234cc986809081e305041fb8cf10a7a03c20a0c7570ea61d441f88c4f1892313432486331c3904e6666830901e309043048d4e812738bc12086091b8102463a98af9186e1b7c61940618612382202ec5f30be21d5c3a98751074617ac2f085d907420e5c1c7809100f2094403087030e0231d40a0805d0076101c20080cb02e608c43db869500c231d460f87c080bb018463a8c1f00ba3292030c3a1012201e41c7825100ba1d5c2f585e100c200e40208cdf015238041218093086237ec95d82210fe5024e44e806080c71d440898bed0dc62f52030c3a1012201e41c782510eae1d4c1d185eb0bc217641cb831700c2018c01d80cb02e603c423183fd080e183c3db80930292090c5548a6281e317841cb83a3007605cc03c83a10bd6032c1c78317027209443ab87531076100407882430fc61f943f98a6515ca2f2c62f804b19d903c62f08397074605cc6b58ccd01e22b5c5958121173d20ee2f08397074605cc03c83a10bd6032c1c78317027209443ab87530f6e024c34ac2430fe620ec5ee8be114ca1a54572483b8c86299c03e8b408fe72e443218b8c812717841cb83a302e6333467380f117362b5c0268a5480c701841cb838f062e0e84048807904a201746af80a91c0238240218dfb04861fcc1848b9300c62f22030c09100f20e841cb806114f602a2030cae7072e0e3c18b83a3012201e409c83a104a21d4c2f08061007605cc59387e510761f8c5b58be117b6024c5e5483b8ea638bc666883a8fc71f943ab87e30c862fa2593cbab012101861cb838f062e0e84048807904a20174700804300c21fca573c5e10bb20e841cb856314f700ec1184a63979e2b8c5e9869514c51f3666a82211b6505261d180790272052411f8b8b171e2c9c5c48b93024a359a0a4c7531b822b9c6a7405d812201e43a9875107420e3c1f78a7b04a2017401c8c7502922f5c5ce87cd01e2090c6488be317c21b7c5ed47cd8ea22e9c5d84149812201e41d083a30bd6017401c80cb18ea0e3c1f7825114f61d4c1cb934f02922f5c3e68b9d174e03c46488c5f04862f2a62fc20b0dc22f825d3c5eb07de17842188757174e2ebc5c6864518bd2e7602e80390bd60fbc2f084310742024403c838f04a211145ce8c5f01e208fc5c54bd780ba227601c889c9757090c11f87c18c1236e202ec3a1012201e41c783ef04a229ec2f985f10ea61d4402187c1183e1c0c38082f70a4a2e741fb882310961f7c108821304863874318805c973b111421f8db90c1e37aa3e0c3a100f20e3c12883ef0bc217641cb83170ac61f045ce8bcb1872090c6784b9d87de17842ec8563074601e409c844519e22d640408bcc8f830fbc2f085d90ac60e8c03c81390ea61d446668243088a2dac5f18be117b6024e37087c08123024453d8b9d007a00fc5d28dad183e024a5d2c5eb0bb2183c22d4093973a00fc01b85eb0bc20e5c01e809114f6357c1d1817301261d442ec838f062e158c7048a6b1c02116c393860b1c0d2e760488a7b0be617c43a98751074617ac2f083a1072e0e3c688803b00820ff420380cb198605cc67b87010462345c69583170f6e0884573c30917661b7c5d14a7b8bd617641f7927286fb10741108d44815317ac2ec8460812302a41be803d007e024460f8ca4812300fc700803d1abe17841cb83a3006e05cc3a885d90742) (ReplayFast.packedGroup 6 0x1c8a676c4b3052e31a2673c237041d339629c8bc1060620cc94687db055a084c11b81e299bf10cc1e447198cca1c643844cdb814a002c3af877b00b133261818c6099870c0c65cc287042232c614582150395329619a8230994321544594c9d8f8230ec11b82f7042532460d69386991f00f46054c8d876e322e1f98c87879e320e20b83ac94f729ec3ad4c81835a4ce2604c41d07e5301e29c830307ee0a243f78824978314e424d4b1d887e0efa584c0290199227e0cf9312910f11dc64641438e96050a3c5c1a10f1521ee0cf8c0690e7067c584486585d64c9a42cc19f259d215e0208bc090a7142464746598e9e1962428c74d1639212e3a58c0890131d349b447fb833e4daa364c74d0d911b1e3a686c68d871d343614167833e059a0b2c19f02c9058e0cf816282d3067c0b447338e921cca39ac7490e691cc63a48730815f068c05746c58e9a1b1205ac1a3016902c60d180b08cbb1d3c32e411583420452088c1a102211c4e3a587128e2f1d2c38b47158e961c523dac8090f691efe42b87be8ed31fec3b447ef8ff61fba3d4c7fb0f511e9e42587a68f2b212c3ca477d90961df2417c873105d20a643988289087221c421483d910e20f240ac8871029211e44f88468ff3227c3fc47a590ca1e923c9c8650f251dee43d877a8ba321642e8484f90a61742426c8510ba1201642785d0900721342e84385900a0e123acc803070900063ac80008ed31da4000475b8eb600020bfc19d02fd06060ce8180830706740c140b3834602ca0c2c19d03092f7e3148bde98f716b463d4c5b8ea6316a63ec75318f931fe0d58c8a98bb06ac62e48198656206235cc1a30d71209e2b8882698f31d3c9bb4c2980ba30a263ac2eb269931ce3a992ea98e30bac97b4c6f9a4a4af2067c1ab019d03260d580c8818f06ac06340cd83560332065c1ab019505be0d3816e82e7069c0b946618eae1982636c74f2451046e0d4811a83bf06bc0ef47238ea61c8a0f0c1af03c1078e0d781e283bb06bc0ee47458ea21d1236dc7550db5071e0d681c6839706b40e54199834a06623a1c7510e851d063a887408e7f1d4439f47218ea61c8238fc7530e3d1c763a9871c98cf06ac63f4c6380ba4c8a3e7c8870f9d318614487eb0421201e1c285d12636201a62fc60123e91ff63fe8384989f0e144048806988f0a2410987eba5c21faa622c1870135310e01b80b700e530fe84a8c3b81a2061c9ae4c3987ea1264619c4172545309e05b809a8f8300f43e04c1987ee119696c849a88bf135429b925284ab11942eb845e849f093c1c58254862f0c5c69287e2982f199c2fe4bef97de36e2607c1d90c41302e06880088e5319b42fe4317862e1d543a8872890471bac96b88228ec31d8400041358ea61d4409a40f185ee4a32049c0f101221d4c3a8809297df373c15b8e2c97c702940424bdf8ea61d442ad86690e012f6e17b927a97b301749534bd18a761262448c05d0eaa1d4435b86b50f8b0ab426584068f07212c3c140638a76126a02ec6070c12018c02e43178eaa1d4418b8c7900d90c5e34c869f1831018e18b85f30be21d4c3a88397071e1c0c3808559062101760318be90bb217ac03c846307420e3c125831700ba17c43a98751073a0e5c18987c517822ef45f18be117961b843028bd91c711f161cb838f0626018c5f485d90bd601e423183a104961d5c3aa875115522f2c5e78bd117aa1f14321869b24c51f160318be917b6075c3e288910fb22f7c6fb84471c5d2f7e5ef8ccd0612111c6ad4bdf97d2084a3afc75f00012f661658bbe9783155c20a4bbf977e1d543a88be30d362f7a44ac7530ea21554380487d90ca21f2442c86511290c5e30383168e8f156c60f43178c120c5a394c72918dd13465e08e2c862f181403180790eaa1d443a385eb0bce17641d0839d071e13e4165846304a62fa43f18df11b7a375c70c8e2d088e2f645df8be317be133426882af05660c5c36386dd110a1ccc44388ae978b37dc5e28e3897b736a42238db8977b2f245de8dea862f1d4c031823f17c21d545ef875117c61d5c5ee8747072e0e3c71c86e10dbe2f2c95b8bdb062e04f43ec8ae511221f14944867305aa18b49b94bed8eae1d4c5ee863517c12fa611f938a97cf0efc5ebd23f0fb12f2622284471bc12f1626a8e1a978337ac26a8e10977b10fc7004bab8a76313a5d3c7570ea6029c64386e118912e96292849a973b4a940eb41498ea61d440a48091188e1b7c6224b93a4ce0fda5c8c539253d2e3e3938b8b82262e2631680a696d71c9c3754b3d8a7a0fda0a4c7530ea205246214b278bfe385244ed2ab0fdd2266393886390f6218c32847e58eca1f2a031c60500c51f8610e821080c718240314729982e1a6c63643fd8002084c3ed875e81531a6c946406380c602a430385f10ea217cc3a987030e0201741d0838f049a17ac2ec83970622156c3f240a98ea217cc2f8875300c61c04292870305ee0e841ce838f0496340c6948c1f2552156c68a8d1101520b2c6848d1f056e4a3412083fd0d32309a34ac6eb258a126a32dc0d1030e0422031c89d00c5100669287570ea230ec3228c3e80c7182403141398fc21bac3fd889880c718141d0838f049a0e5c18b806307de01742fa87550ea2179c2ec839d05962aa430384010cb604e434a87291b721c9c62c806d0d3a)))) (q (q (ReplayFast.packedGroup 6 0x4b84107863d26913636942860f07b20f242d98d8b1b1a090c99e8fbca77b36449cfc24126c34b84107863d26c14b863ef924d0c0e4b829cec43d24664e6c1fb4d91a73e034c9ce86090c024e7c336939d035e17fc2fe914d09863644254526189da49841e5847d079634ac1ef8542a5bf49ac3b044db8cda12a425384db0a85152e336854b25bd4eee385870127730ce439153b785d21b6a9d4d3a900e14b861ec92e107914ed621f8c8aa7631f6c10853af84224e8e3f58286a73b18049d1939d0bfe4e7c3369127229a130c9d885250ab242749d793b387ea105c1d853afa75e20826c8c4c31b26364433686f50d1a1b4c2a183e3075d4ec6254936901aa203c84e93afa75a44629d3c66d274d4eb693593aaa5ef075c0ea823d0d461a84285873505be4bda9b4c4a509964da29cfc601273d322e64583baa7570c0c94752df89520ea429292dea7530d0411653a7800e0ebc2a5c3b109520f9c2a58c76a74718049d153a589860eba9d1d39f0bfe45349d0c4c301f54e7e123913ca73b1804884539b8a4a132c69553998c46187c9cbc2f30db5150e2a1854b0bdd4e5600385fca5c310cc970537787b20eb2998c7090e460e1c3a252a389860ec2695c66d095502e605c806e857f182415f4c2784423cd215fc1fb057e0782269c00d0ec10c3e1458284848f134c1238c27061e10f41f9881d0c9748fc919430f89a6091c1878601184e4ddc2ff91290cca4ddc68a864b0442425430481af25460fcc2228c8f1f712c8624286608c9742540d780d11641091e269830f0c02309c9bb860909961354123853907ea2084412926b0ed634ac109823703c60ab41449110848f361c6c181af07de42540688b210442192c10793490fbe10cc222924d1f720fd432d87c126620afc1238d6a8c97361c6c18609046e090c0ef81e31f720b940fc8d6b26b9134e2698417061e180461393770c120fbc32587df10fe18f41078211046e090c17b81e3055a1a8c3248d1724ca42549ae8fb88c9720dc3254b219e6e4e1484a44d3883a0c3c3009377035e135426784d31b0a3cdc9c39095164244429c9c6a10d82187c9c5c47f0cc14a8e40e881b1042209443c885b18561dac24b820f095a08dc0f182ad0d421a8c360864525461a32699c81d104221e49358c2b1a661a829bfc3f726f74b6424c4b218a72105c20d83b1095a126441988390f461f6c40f87ef16420fda9bbc60919070f6494283c90996320a9b9c5ff1f854dc63b48839092e12b43b4881326d30ef41e783aea5471c343204c838866320a941c5ff225105b60a681a702da17ba6bdc4b3092d345e29c8d16987f4b641fb4ba58f061f7a383c835092d192e9518496861f35ec3008c270e0e192c61f8d15174a1f7c92683f307ea10cc21e8445212a3ee401e9331030e1f04187809b04e209325d2cd150482083c10982f70c622fcc21e84451f722e9499883f4974b20846158ba4987f090420b863d0c5e083c3ec87df0f6e20dc941864c8c971c1c26a93690c961f7c3ee924d24d60fcc1fa84450a4a14e47dc8c3f05ee4a3c888464b848213549b4820f042618c417b8bf3088a3ee499883f50c9620729b5c3eb075d4da626a8241082e2f1c74c863d041e1f6c8159357801a1d7a383c24126ae1c1c9b0ccdf26930fcc5f988250c624b5e3b5820e99bf0f643038cde993b0f541e44707882e18f4317820f0fb21f7c3db88370c9a0fc424a84ad07b20ea2382c7070bee1c12325d2350f6e075c34f864a984f18049a491270bfe13548a692fd25ae345484e8c9d24e63f0401e8d931b224d841108f3f075a0ebc217842d095a13142f79033031e125c4188839247e1da41df800d0866309c75052d789aa345484e8c9d0fbe20dc96b536187de083c108823705ee4d7601e87c11876061c2a980990902116a64ec4d524e63f041e783bd101a1f6c40f83f3193a0fd29a4c6010c0e0f646c98d9126914d5e2659284a69f10f49a6d233101a4b6e40f92fd07e5320e64192daa4af090c1074d7b8c0244246bd91011afb10f426a92fd24ad35ee3008d7b1afa181c1ec9349a50a0f242d9934125894cf622892c4a50b181c94243b7887a0eda99ac00f0ec9119623283f4a663149429c8c3ea64f1efc1c25323886605dc050531b8a4a30ea989c811261b20dc95583bc978314e45e08831106648fc40f83bd190e0fd297ec41724c94bee15b83bd0c2a203c9358c2b10fa0a1424b849b0d461a8416b852f0e6a141c97bc6c925d74c5c4574ba59f722e9461f52e199060fca96dc3f3104230ac96bcdf1075d4b3e11f81d6993b10cc2928c9c9a671b0469952c98bfe442a962c3af075a14442c385eea587145436d52bd85964aee1738102a557125c954c3cf095a0eba953c0110ec94a9629283f4a53f08fc107529b882e4a0e1f883b1095a125261cc837249a14e461c528183ca071a590c303051204b410982b5164149ce21f9257a4ae0fca937c367074949961d6926387620f3c2569253877a49069208496a4531d943f682849be312b424b4dbd8ed220941f94d79801a1da26b5c30d1ad507ce14e81f3039135c624380cc9ad70c3c1d2488391064dbc3894d5b885e0ec26aac00d0ec934f605280589a67125c14284ad05161a42695c303222134a615681e29a2f0fdc96c8bc09a2b14e496d8bc09a131df43ef4cf78686) (q (ReplayFast.packedGroup 6 0x91c0f993cd08ca320c68081e519fa0904970843d216e30e49ea4cfd99fa07ca680c1c7042a33f412092e1041e10f43ef8c39216d33f68ac84d5087a345c85244659906499c2328cfd03ca4f1c91990a7101a135421e92da99fb11949338c83038e07249e2833b1f46405c67e83eb006602dc6174cfda4664cf474044658c1207dc9b081e1046e4e9a158c24703e6320c0d682b1191e4f347ec843d25c208dc12093611f8d0ac60f993cd0bfe034412381f3190606b40049385007a0ac40fb9361038e072419d93368563091c15881e504064f1c72a8fc91df6002c1dbc4d5087a298a158c247038e07249e293d7042a0cec7e48efb1fa633f468082f905fa08c426a843d083a199412b846507e63e3c2978527103a206c4108d33002248fc3bc8c2b05620edc02c8497189e141423b85d0a7af071c0e4821505164eba93bc30324ed4f563e581d2a7a716e422d53c784824f1a9e2c24127894f4632486a2a79b11149dfc24325c14c3628b811aa467429c26a92329b9b1c4c3d0d36f26590c3e156830e893f082c14341f3848e07cc3d085ff07de127c6e642b984420ae297bc767042137366e78dcca5370884008815900b61dec3af4dcd8cda37348d191c709860ebc1f583e307ce3b0c2a19369267a41523d0c24703e64efc3d04d09847e49ea3d0c5ff03e619b412381ad07de127c3d0864b25360fcc1fa852525ee47b421f900d01a6492c7c390890442056400882111a12016a97bc4c326194a6e2ff84170c7a2f1c95182111dde1f7c6aa90888f430fbc24f85ff035a1e849e6866d271e130c1d783eb07c60f9c94d92f7051612a406a82871d1a408493584d2a77f17fc18187a1277d4f3e110801127854efe18181ad07de127c9df93cda3da43cc2ac80d526aa34ac80684cb24e54efe181866d271e130c1d783e307ce4bdc986c0d309514bde2ac8d690a854a6e0e4861d0d211e862ff81ad082e107495187a0893f06b4530928507b216cc1d783ad093e12fc23d843124961182940c36306211e867c387a121e549be26592118ab203546954deb842a4a026b1c33306210ae610880110ecd07ce12392f7057207cc8c08d6303ca080c77281d3246a4f3483c4d63a78a46e20f9ce111c1e18240fb936103c20d9c2ff921103e607240e38ce3867609b41d24ce199c633841d24c8d9ac635841d2487d889610ee4168c6a85734bdc6468247190637ac0f293c703a61f2c3e387c9249a1f6c43e820f042618f41f991a3087e135421d82b906a21a8a6f5c247191a320c0e38215041e1f6491f923503ae0ae415b91a309aa2c7421d4c8d848e06b46418deb09aa32340fb926f041e18f49398d151fa2323c857526f8fb21f7c91f930c991b320c6f584d5038e072410a833b041e1f643ef923f10f2493441b8c39191a2c74219929b277e0fd413693370a4a49bc304887103c20ab41b382e30d420e9436085ed0cc21882937c26d1fa242bc126803d06c20db404d8067029d37ae6f48deb22da18240fb9361038e07240f0826d06760b8c93753cd801a1d6a9e5c6650d161c2297dc1e525f5074615b81d0a7930adc14253c7856e07443e387c90fb649ac1078cb105094f1615b92faa7871d9c10753c189f2040a9dec29724514e9e15692fb8392071c1458215050a1fac10752f7a5ee091c11b9361230208fc80191b9035a4bec64790e2a72709e433053138516072297dc2b727560c0c3f38c61246a085494081d4a5ef091c11b936127264ef426a92fd277e08f421dc4d50dba10ec2ff92f7178242fa97bd3a7106248d443c92f68877091c26a93130bfe21fc3e581ad191e10ea97bc4d5056e4bec93292f7082e14bc232443b89aa1b747f0900d056e4bec93286651a664bdc20b843b07e54efe9b08fd109aa4d849a48bc1215d4ef68b6823f1fda091c0d68c8f219a499c8d153618c124d829d3c4d525564bea97ed2fd24e54e7e98b86c8a73b13541de5393846e091c30393611906383c7089181047e400c530928507b2114422c92c4a6c307dc0ef4c838c0e320a9abd3050e694d260d68c8e853b080414e81c898ff121c63f5267987236463ef87ed198536366d785ee8c9720943b5882124d6330a2a5d26710164e72123c5ff1b1a091c3008d910c964b8421e84451b06361c89484c3274e034c6c38d8326c24d242a552d7a5ae2092325c24701a6364430082471b1a08dc1208243272617fc336864b26ae10f46928d8322524e7c261887f249a152a9abc3f3103a207c91f8879273e18240ef81fd277a130c81a93571d454ef633684a7099648ca9cfc1af0cda44a430484c303c617f425484a7055a1bd426586a10d821a32325d101221610f426183f3094e2074265864aa72717fc20b841d272606bc9cf93bd01a6492a9ded2a31e814e7e9518fc2a7274a8c88553619f72492c79b4d8d9b224d846c6860f046e077c0f182ad273e0f649428a6103f2132c21983f3103a21e49c9539f882e4dda6c6c5ff048e18046c8939f1b194d761818c46a693209411092d69b1b4e8488542478c02364412383ef1b1a448c21e92e1046e090412191051f7a18240ef81e303fa0ab474e934907e62084935911505120bdc9ae830321314d2620b83ad079e0eec817933d9af2204a970d3490c5e18f4326820f0ed621a26c6c6011b22091c9de91050c1e0f641e484331b1a) (ReplayFast.packedGroup 6 0x12b414581411bae0c1492183a2828301743a887550d6a01841d0839d071e1c9c0538113028218d45c282cb049a0c5c1fd83f9142a17f25c2c06100ba1d441d08397035e17f41ff8891176905c60b88b8b01f2179c2ec8727074612449c484f8955303e45c78e3282e3132c07c805d0eaa1d4435b82ad1552374c9af81711c292aa63aa805d0ea21adc1cb838f06261d4c2f085d907421a342568bc3049a05c407f80fd178a2e142b08aa917992e1603085e1072e01040a58175170a4e12533ca67014d2f160b8805d048248b46a18da497871d543a987f3a7221a3a07cce270fe64e246fb8e2700ba1d5c3aa83a1073a0e5c1c7861f079e18046cf938f1786386c6ee87cb01f220445e283bc979310a45e34bc38eaa1d5c02e862103ca21c46e081d5055a318c71c4bbf88aa10525dec221041d2ebe2d4835d267d2eb61ae87349667190c32292d696570ab42658cec963f4c0c39a4b1181aa15640a64af9955e2ccc0918b2a954f01f403d92d690cb17e42fd8701028a1c0a3f9c5ff1c691f360b386b90ee21ec22f5c8711b1d106611b8c468283501457c4061a712018207cc05d0eaa1d4c58f406181f207341d0838f049a018209ac309042501860a085d9026a10649a480f926ca17ac030845b15522f2a030c5e10282176409a84192692158c07c936500c21d4c6788e1d1c5e3334626862d174d10661d080f9039a01743ab8755248d050607c81350282073420c413581f201842f585d908ba1f340e683a1071e092c3ab8753026a2f645ee8be11bce18d45df47cd80c234345de8d1e828303e49a48c1e81f317ac2ec845b01f104be01b81ad001103e60308141083206b407c87cd025e492c0d68061270e034c6a78db124ce3692097cda91b660e841c7824b1a0610fc5f48bec81f305046d48db3071e0e8403080f90496340c21f8be9178503e60a087550eae0174310838f073a0e5c1d08419040632ac07c820f0fbe1d9400692ec81f305040308db3175a107466a80370eae01743aa8621071e0e741cb83a10832080c0d6924b280a36a411b80a11b7203b407c812f087a1fcc32292ed10ca2c4460280d9154d2eb60a08da90eaa1d5c02e80610c3e0f3c6dc875d887a1d7220cc75700ba49220a0c87100c210640a08bad0c0250225d6c41900c24fdc0a0441990e24a64030875700ba1d5430f83cf175a21c420c8d8f196e379c0078d8c883321c420c880d179218046c34419872e0e8411687530ea21f6c40f83f307ee107420c852518520bdc048870527e22ebc1074c298426084412c8c6f043e20aa5e7c4cb055a18525e4c05d0eae1d5491c4bc38eae1d4c5f08bbfa5ae18cc5ee489190e208b209acd2527e5018603088711b1218046fd4061a5720182036c03d188901866d6806104823802030cdad00da01743ab8755026a18840f281d30f8e1f6c3e08d5f183e018410941358bd617649c4845a80db36b46fd87570ea60e841cb838f1a22092c11f806d1c120c4c6e38305179e18b45e9406d826a371c6d68d11047e0e841c7824b0bd617641ce85f71c02118403682cb185237845e48890826b371c6888dad047e0e841c7824b0bd617641ce8e0108c201b415682cb188e0bdc09a406d80ba1d543a8806d265e381a036c757056e2efc03686431785504e27b82caa823313408f8b1aa81f0c14623540d855a1adaa05c53d06124aca3c7c78f07a150266c4843d1b0d501e711821f1b39501605386330225500e3938694a80301042ab8412974b2e9404353ff8dbe2d825e5c40117954ff601d842908214fee31b8635186d4fe61e784d0a7ef21c43008d9289a310fc3ae41498bb2179c27c84d1029238ba9fac63f041d4fce5f48d1ea7e30e841ce8397071e389c10f8d9ea7df00dc11853ed8e4e38aa9bec19f065a014c9be53eb83021dd42e853e9856e101a958d2b107e54f9e0058766a48b3554922531383ca4c4a96bd2d707e54f9620b83a897bf0e5c1c7813517be0c4244ac66d112904e609c8212a7c709140e953e1931e190c4c44a678eae1d4c5334beb8ea62e9c3228beb17994f7e9b78804a7bb31e43c686b897d719145f5525ba4b61f7a9d8d3b110652fae3708bea9c73370471c82b71bb92f2e5e587570ea24f745ea4e199c321c9c70d53dd8c862f3a9edc7e503a94f6691f83ba9a1b111421e8d0c9a4b090c1208d0297af2f5c10747f38eae1d443f94bb180161d925cac81711611fce5d787f317292ebe69287570ea22ebc3228bb0a7ab0c1463053c58afe158a9d3c097266d4cf61398660a66f0db40cc52db805a0bc408d52558cda156406a84a89b1b202c1dd4d33879e188a694c3671a2f0b9c1654cfd8142026c067c271019d192e11b8d2883e710f41f941d183e6091c67e82b11a2e07446c6864b1a65322e12092548c97192c1818c8b2467090493b4c8ba2d210f41f98c8b0c7a4ec44064d8da156340486441d1848e07cc1588d1719fa0744699d15b233e34061208465887a4b820e8cd1719fa4f3468081e50406119412092e103a210f43e58ecd1aaa417a232c1ad08c9345e67e938914c24a141ec84330b660ebc1d692e10a22161c23d82411b1934060d693c508cb323c7e642b1848e07cc67e82b108c933f630481f710e24d840f081c7039208dc13682e306ce0cec9708251074a08c42198c83834a06ac01b809a88cb))) (q (ReplayFast.packedGroup 6 0x1c1438586650e452f7e2d5814917bb144c28883ae97b70aa42d983af0a2205225ecc3b108260eb428c85ad0afe11f40a44a678b56299a5eac53726fd2f4e9ef8712979b163c0ba47a98f5220925e5c1c7067607225e2c1f7038d2f0e29b849a976f11ec2304bb5867a072a5d5c5b90e852e9e2dc874497470bc40804ba1895a1a425c7c53718312e2e2d685b309552e262aa8d2a970b07f40ef4b27891a2aa613f866094cf144c18b4895888a0fda1ebc42707ae0522448c275066a044a438c1f70c1218920fac1ab035207d401745d98c161762437c395073e08b2436c31302951fd62f883db17020ebc1e583c9085e11ec3f9c5110fc716cc0a4476d8aaa104a3abc037016e310c038875586824d0a3a9c62908251d4635593b68b9b17242e585cd0dc20d446e6474781a613bc33584a68e5b0d2c167932c8e5715f4029863f02ce2bd438a46bd85b619dc362462f8b6a0dac35887408bdf0d0c39045eb8a460bd408d45e78a26148408245e1978e046a2ecc4f70799150e436811089b70f9c31244018bea18821d2c5810b0e12a21d0c07500e209dc06641fb83f60b040f0405d80ba338a1cec05d24c10e5e02e92c482db01740b6438f80ba136a18dc05d0a850c6602e8d6a862f017463b42a980ba2eda153c05d0d7905c602e933a829301742f7411380ba0e9207cc30506124062049c319070e0c6a030c2a907220a9a02ec05d0126199407c81131b2e017404986650226374c030862917be38cc71587530ea221c46dd874704820adc5ed8704822717fc07cc05d00c218a45ef88950bce17641ce838f1c4603e46c7887127124d8c95c82cb09f21f8a07cc05d0126199493840a78d3e1942049c06100ba18a43a98751072e0e3c38087030ab60c42048c06b0065017602e8113014e18b41cb838f01220c4c02e85e10922372c04980d100c201042fd800881531494219841480bb03e404887570ea60e841cb838f0152198c189814900ba372c710830502e2314c3228bd30c0617ac126417180ba03e404880a91b960c142f086631c420e5c1c783130eaa0e7436f92870cfa0a945ff405d872e0e3c18980f902e2017437080610eae0e841cb863b0c722e8461a8429046105c6316805d812202a402e86630bfe33aa02ec0f902921cb43958397071e02a4189805d0eae1d543a983a118a619143218bd3187a093412881cd00f2025c5af8c0f0ea61d5462b869718220b5415e81850f7e1fd20a4c0910152198c91e40a982e238b4054869b0d320c5c2f0849101f20e5c1c783130c5e4a342929389029102a618b80a902e238743aa8753072e0e3c189862d18ad0c5e07c8171062d02a60b880f901520c5e1828dce815305c471685e101f21d5c3aa8397071e0c5c36f83130c5e314434c80a8862f1d5c3a98397071e0c5a0b8c0f900c21d5c1cb838f0e4e388c189862f060a05c436f862d174e1db420083f90c7230d23b6c0f902e21c9c711863b07420e3c07c87271c4618bc18281710c5a0e5c1898a67049a1d5c4488ba082e303e4393862f060a0e5c1c783131c461d5c3a983a118a619140b8824d17a5178604880f90fe61784333866b10de1db470e87271c4521be9f68e328edb1fcc04885e10cd603e431783050e1e1db2317c62f1b9d1db61cb838f01221784189866b0fe61d5c3a983a1073a314c3b68871049a0b2c5e98c110c8a2fba3b6c397071e02442f083130fe619ac07c8753074208b45d1821f280e1c9c6c945e18fe60244706876d0bc11fce04880f902261fcc331866b1c2a1c3c70647f38226029c3f9862d1c191fce089809101f21d543a8839d072e0e3c33383131716372c710886f060a21c462c82a30cee30023b6c663164d18be3938dd68bc338647084449a8222dd2204c121160d024e07c8d67060e1122048c09101f2024c3b68dcb060a102406880d30893359c07c87510bc2176470685611755102604880f91c3a024c3b68dcb060a017400385fd0eaa1d443938e230d6e0ab414487e90fb6084c03087570ea61004322840518a61b7c5d3420d9bd60832049c0930122387407c83a1072e0e3c6e58313060a2f2c126809101f2372c1828397071e0c4c02e87550ea61d4420486b71c461c9c0898c590ce61fcc710440980ba1d5c3aa8c0e8127024407c806100ba0e5c1c78dcb06260c1404981af0bfa1024004443ba5be0a2210cc21917a50e8e1568c4684332f5436f8bcc81273874030805d0ea61d441d0838f049a4d8c5ea897b17a61b7c2fe840517d5024607c8091072e0e3c189809300ba1d5c3aa87530742373c18282190e1e38ac34783a317420fee6b7822c874718b410cc09101f2373c1828397071e0c4c049875307422e8c118875301f20c143ab8c53074610a40304141972a31aa049c0610eae1d4c0a0924f1b9e0c1410c862f18a64fec1fd83ff012631342cc88710ea61d5c629846d00c20fbc95c8bd317d210ec224462f80c21d5c31a863f014e30d436f83ff174d050602e85fd035a493a048c0f900ba1d5c3a983a1072e0e3c0a080910c5e17f40d6822d062625844e28635139118be07c81410c5e1b7c5c4462f822603e40a0809100c21d5c3a98397071e0c4c6298643187a0fec1d1c62f186d05c607c81130e4e21c40b843178626314a0b8c6011b3905062ff80f900ba1d543a9875102e21ad4554868d0d1e) (q (ReplayFast.packedGroup 6 0x66c1c285c30c3a30c22e1d3750eee143458543fb8ce21a14a08857d0e250dde0d58a7104ce09ac5c186191891045610c81ab034a066c0d3867307f6047c1918a4b022a170c2e585c90a12140c286850f16da2dbc5b18b7306ee1cbc535879d0fa2313c133826b164a186c5b847d1834a0b7430e8b248f3b17a41cd81a5116a229c39986970db619c43428b168e5f176c1c683d38d4e1d121bbc1a5034e0d2c1a88b4d167e29aa08ac1a507f6047c0d58a4b064619cc1cd819b034e0e541bb8b25003e099c16e872f14d6374c5b8874f08f221dc1a58b4d167e2dcc08a9383016a03643c48b4b262e1f3c36483d30ce2222208ac2dd04ce007c0d281a7072a0e7c022804b02b22be408a82350f3a06c43e883d290ef0b74133801f070a2c643bb8af28e5f19cc16e81ab034a047c5258267003e0c8c0cd85ed073e1d241a88b19070a05643bb80b508f22c6a1bbc1a507f6047c0d58a4b0ce608640cd81a7072a178c5688b1306ee0b4c17082d9169a2dcc5a5861916e211e459f8a6b0e5e1a5c3558b6f0b421ccc459885510ee315634387228e5f06940d3811f167e29ac0d58a4b08f20c8c2f4819b18aa4edc43b8b750e0a19c471b87131146229440b88550e5e311259fc5db071a1aa43a24b1387f6047c0d28b13069a0d2c59f8b4d18e30764638462d8c5a3892638c39f071a093262bcdd50e452c4e1fd811f0356069452585ed073e2c4c1358b1b8cc22dc2589c3fb023e2b440d581a514960c8c339819b044a0e143cd877716162d8c589861d16e52c5e3898b7496270fec08f81a50ce606ac525819b15a20c8c112879b070a1ddc5858b630c362dc462788a7111a0e542f18b130e4619c43644b1387f60c8c08f8219034a069c43b8b7510961c4c33b86350ce22d2c6388af89617008423b811515e7056405a4ad1834a1d3c3a68b710c322dca1fdc673035606940cd81a7072a178c5618a3d069e373458d872307f61a1c3428af316260c7c16c80dd0a12324c58c8ad10c322c5c13582250f360454010861d16152c6600f826718ae04521fdc1a71b9a2c6c3398b1905c2143c0d38b190e9a178c1ca87210e46199433881a515860d3c0d58a3d1226066c2f6839f0d9219844468b1704d6313c190831f15ba2bcc6ea870b0be20fea6eac5db071a1bbc6e7cc1d0e8937360d281a715860d3c0d58a3d0ce617b41928dcd1632373c28782e10e96069c1cd819b072a313c44686c90ce219dc1528af29ba717b41cf86609b9f098c1358add27262c5a6e6c70d0ce636cc3828219034e06ac51e8dcb1982008400f8b0b0c3a2b426e5c3eb1b8f06ac0d480309b67176c1c68745034a06a435486a7020d2ece426884309ad2d762ed838d0e852c160d581a5148e09ac5ad4a91834a069c5ae8121160910260d281a708112a2e0d281a703522a2c0908a909527066c2244a8d8d72056408842198dba176c1c68743043121de08f857d16e919ce0d281a703522a4c08f8a8c88931d34170850f263108662f183950dba1c840d581a5034e17b453584491b6629c410c867304c609ac5d99393189119ce0d38b010bc60e5436e8721189a15f419881a516b216a41ae81a9154a06ac53887490336371c627888d10ee31243398c4b0c2e30c423b850d100d19ce2f183950dba1c8462681a9154a143c33986c890ef066c6278877035631145384dc7834a2d642d481a9154a06ac538874903360b741708b831896186462484790c3a31ac61888750a1a215210cc5e3072a1b7439081a5034e29ac2248db3160231341988b590b520d740d58a710e9217b41cf8661189219141358479043206a455281ab14e206945ac819b073e0e34126825100f236ec60681d91706007c16e80b31b831dc43ac4dbb85a636e69938184889306940d386e50dc211226d9c1a5034e1b7c204c40916bd36c66ae8ccb083a35926d6c42927fa104c60282a7075936a626a8d7a9b4b0c1c29e8b3d0e4e208a6cfc0a90931094e1b782530c1a1d1238cc5810e3136762c2875480ab067c0d180549b330bb46cbc51d0235364e121864c9b1f375414a8d989b13131426381489b0f0f2c23e83cc9adf0cec1504ba5974a084a6b5c41308f610526b3c5810861357e1ed83ca9a9f11145c94d43845e2592692c5bd0e812f7e2c083af09062f7a42bc0d510ae155c68fc5f709553446214840e9a1b18a49dd47f388f619b41d2866d1a561fcc2544d0389760eba678c58919db16341d84ceb8c0e0f643114ce38356069c0384cd5873606941c681a90202504c0814ccd8356069404d4cb7834a06a406882c9020132ae0f2862498ef06ac0d28455013531be149828697f306940d480d317f1318e365868e98b7059462cc18124761eaa62bc79b04492dfe198871295431b2c3124a69835606a45bf8aa1003e29a21f0c03d030e30ec068814b0b0a05d2119c3e1079108be11783930465314e21f8a6298a300d4017851309160522622c26b08f231aa61ec2e10a1e04ec9c080b2986f01ec1ac8184986b0b843624c2988520eb260fc5190a220f2a113c2270452044a608c36b0b6a1ac43a24c0f867e316a602c03f08aa1042600c60d25f12ffe245862280bb07841b382e300b92fb65f68bff088a111c8ce4bffa35e10fc8d14bef86e216f40cc4bed9fc23f6421e8fda97d707dc17781c897d3147c28d83ae97c3) (ReplayFast.packedGroup 6 0x17b41cf838d0e8a1d0c12986690e122014427862926de1dc438a86330c6a2aec57c8431045a01140e280b5003e2ab211ac15b034a04540928123034e178c1ca872315920c942b7815f035628a46e98ac508f209ac3a781a9150a176c0cd838d05b208d43a2869704a62134403931706961af455a8b3f158d094e0d381a503522a14281850f15821cbc5634235822a056c09281a5034e048c2f183950e462b246e98ac504321c1431641f182be069c08a815b024a06ac0d281231452374c562847904d61d3c0d48a850432066c33881f1159215bc1928713114a215428485030a1e2afc5608ac70d121cbc5598a6b05b217320f8c67102be069c08a815b024a06ac0d281231452374c56284790e9e06a4542819b03e21a1c3458ac7157e0b84287856b182507c62f183950e42057c0d3811502b604940d581a5024628a46e98ac504d61d3c0d48a850432066c2f6839f071a2acc18f82d903e229ac5f083510c520e146278777116a1cd43228ab104a201e435c8045086208c455d804f15f107c60d381a50bc60e54390866511f605f637785fc82bf04540ad8125034e069409188fb0bb60e342cb859b0a6a14cc2cc8ac114d608d455e415b835606942f6839f02b6291c0af84790cc22d6a0afc5ed073e198408a8a8b02be2a44287819b034a069c0ad8ab70ae207c40be8a6b0b36215443a888b05c206ac5238b5b0d9217fc63c417d822a2a2c0af8a91034a069c0ad8ab70ae2176c0cd838d02fa1d1434b8448846b1d143a186af0d5a08d431485fc846b176c2f6845b09d637e20bec15b034a04542cc8b531ba62c142cb8b571516057c548850f05c2249c0d58a47034e2adc2ed83950bda178c1c687450e861a5c35686c71116170c5a783c127a618a40bdcc1d0e461c220afc1f1034a056c08a81a702f605f40af85970b362d5c3978a6a83e306940ad89270432069c1ca85e30e921d2c64b8a6b18ae2d7a0bec1a502b6069c08a8a8b0a12140c2868b5516ae2d3c3978a6b02fa185c58281a516b605ec0d58a47073e0e3430e8b23003e0b7405a87890eee1f3c43a81ef18d60734322824d167505f60d281ab148e069c55b804d074e2d420bdc1a50356291c23c847716b6185c5a7415f822a06940d3815b156e15c40d58a471516066c42a88050ba222943e992cd26122e5c6f7815f16b6186430b8b23169e099c16e8b0a82bf04540d281a702b62adc2b881ab148e2a2c10c85e907360e542f1865304d6057c33887230db61024302884b0c6618d45a88af902f62d540be8b4705b22c2c1d38b4e82fb06940d58a4707360e540be8045016a007c15581c5164505f61ca839f046a07141d3862282f706940d58a47034e2adc1ca839f01b619fc3fd8b47008a08d40d881c51646007c16e81f082bf06940d38ab7072a178c5bf8b5f0e461a145aa80db0971056e08a8a8b035606940cd81a7072a178c090859d1466057c53587491ba62c0c23c815b0e421c8c5f086710c5205ec54886850d0e2bfc576856b0a1203744028d3f261214e425b417b834e04540908dd30b3a06940af8a6b0e92178c1ca815b0e4619c43908be115160b8428785f10d8206ac0d38a33160611e40cd861f0d92222c42a856d0ad62bf41d38afe82b706ac0d38115024228cc6e98b0308f209ac0d2815f14d61d240ad859d151608640cd84090e0a15bc712817b15220b84287880710aa1c4444586c882f706ac0d38a331b963304010801f15f61874567417982821cd20afc1a7022a04842f6839f02be1984581415f822a04840d3815f15c606ac519859d1516176c1ca85e3071a1d146d986971522143c0bc856f160e1c8c3388c35110248ec61b415f82b604542ce81211516176c0d383950bc60e7c1c687450e861a5c6d98a910a1e05e42b78b070e461bbc338815f186a094c4408079247606120bcc115151606ac0d38121146611e42ce8a9282bf069c48383950bc615bc2b58b0715fe1a0c391415b8356069c08a812114662a2c0d2837906ba05e41ac835514d62b8c57b8dd3167e2c0c5488479187a007c6388ace822b04542f6839f02b60fea0aec5a91759056e0d48115154a0ddc625850f05c217240d38b01035629c40d28b5903360e542f1839f04d611e40be94110e421c8c0bd815d06520cb40ad815f17fa2e7c9c1801f17060714116417b938606945ac81a706ba3754535415d82f611e41358807070a05749ba811082f709ac0bd417d84d6143c17083310b9605ee0be817b070a1ddc9ba8a8c8b970cc42be847904d6143c17088070ba205e45cb86b902b21e2a1bbc5c9022a06a455281a7160206ac53881a516b208642f4839b03360e542f185cb06ee0b7416982d9170630345fe8619167e312453584790b5219cc39186db0c3a504434b8c310afa14345d7467383522a940d38b01034a2d640cd86710d121a1c62094110aee14245e945c9822a17b41cf874f07f719846244377822a19cc2e5837703522a940d38b01035629c40d28b590432066c1ca85e3073e0e1499682250eee4dd42e1936f0f9e30c42e48b83003e214c62083fb0e46504430b857d109607c462481b108f218d405a8b9f008a08d22e4c1150ce6172c1bb85c88ce706945ac81a706ba0d545358b3f1819172e0d38115160206945ac83950bc60ca41988bfd18aa50422e4c1a9154a069c58081ab14e2))))) (q (q (q (ReplayFast.packedGroup 6 0xec01f8ccb014a33ca055c4170356069c1f78db100ee08540388037075a33cc03d820f0fb21f7c91f924d006e33cc1ec93b51aad011e0d281a7029e04546b280950356011c10a821f04423524665806f006e00ec6798d5d00f601f40e383f3103a48d40fb81e50555011e08a81a5034e053c04a8d650bda178c05580471aba10c4553804519e600dc5538cf3035606940ad83f5104a1dac0f8820e82b7056c553859d0bfe05fc320856f06f20d3c19286e303062fd43894379954e33cc92c8433199905fe2ce817e82b7217442f924d0ed60fcc0ad820e82ff1ae43c2923b02fd011e0d381ab072a0e7c02392c104610586101802e808f06940d3814f022a02541e08ccb06f2058456b804725ed0de61e08ccb034e2b7402383fb06f24f0a1fdc1a715ba011c679807b27850f060d581a72581058604a859d069e0fbc0d281a7029e04546b28ccb02c233cc0c187b90f7a211c3b882dd06f2083c3ef87d710b619041358479176202ca1bcc03f035606940f842dd8ade1b8c29f4161822a06940d3814f199635940528ca70c023524056c203038d02ae0d281a7029e04540d583ad07b20f3c6ab80ab19964b046718d5d006e134467940ab822a06940d3814f1aca17fc6b683b11a5a0e341ca839b073e130c6468bc7194e00341d683d91aae12b404a8c95033606a402280ad015608c43838adb152a2ea45cd8597099a05842b8810d069e201a155c1d31a99094e365861e846b1b2c3104219a4820efa0afc4d527d1025608a81a5034e053c10c8235012a1bbc2f183950e4635942ed81a5073e0e343a286051baa32046a4822d043e247a04ac15f04a60c8c11a8219012a06940d3814f022a35942ed81ab071a35a43a286690e1218a46ae82ab05ba18cc1bb8cf306f200dc666843303e24b5a1bcc1a5072a17b42f1839f086208c45974377888a090c96b42dd8bb606ac0d283950bda0e7c5ba8a4d166e15c411880450f9a01e4222846116d10aae19181ab034a0e7c1c68635041608845ba8a4d168615c43e6807904a1094e0af81a516b215c449381ab148e08d410c8095034e053c08a8d650bb617b42f1838d1ad21d140bd86290dde35745af83310c6618d45a892590862111402287cc82f719a41ca85e302f508d610c809502be04540d281a7029e0e542f18be10e0a35a4314823516c219141558b3a846b06940d3814f022a025410c8d69072a178c5f0862902be06ac1cf838d0646094c2b88235149e0b7412880790f9a0114025823116710b760d28395073e2d14120820b1a9a2ce49b0822c846b35746b282351ad10aae6b486431aba06ac0d2839f071a094416e8a49199a00dc6658db105550b761cf838d049a35942f183950e4617c432985db034a17b422d83d919d6187c0fb86871a5a35241168d510526087c59442ab80962cca129cd651ad235740d28b77046b191432192e0843304540d281a7029e176c1c68d7504321d0c11a86e30dc22dda11ad3ff16b108660d281a7029e04546ba85e3072a1c842ed838d16ea2d7c372874316f9056e11b81ab034a10cc0ad4095822a06940d3814f072a17b42f1839f012a1c846ba866116b62dc43718b78812b06940d3814f022a35941c68219012a1c9411a82371ba62d9c5d38d6904a619a4386864f0e12219c4348629249a1dac6ae93f507e508d60d282351ba62d0211ac095043206942ed81ab072a17b41cf838d0cc21d145ad8b670cd2094c38687090c5208d42304095843204540d281a7029e176c0d583950bda178c1cf8be10cc235a43148b5b16ce118404a8b41046b0264105803704622cd204acd5d0356069c11b809517e6105c0388db0843304540d281a7029e0e542f685e3073e0e34219823504a62f843308d690c522dc45bd86491aba2d041f8825104322d92129c5ed073e19840d283950bc624d462b8b7882b7027c0ad4235886604540d281a7029e176c2f685e3073e0e3438687050cc235a43a28b710cd21c243148d5d07e211145b28cf30433320c218415f834a069c2f6839f02be1984562415f834a069c5618ab7029e04546b285db0bda178c1c68d6902be2b2437186330c6a35d455d8aaf0e0a1d1433487090c5235742188065043210cc2228ccd19e508662ed81ab034a069c2f68abd25ae11840f8c2370131057e0d281a7029e04546b28d6911f60e542f187210e4637545658be10c8a190c31492e11ab9056e03f8cf2822b06940d3811502b6049409188fb0bb60e340f885f1046a373c11a867103e217c40af81a7022a056c09281ab034a048c5148dd3158a11e4135874f03522a1410c819b072a178c5358be106a21c84564856f064a1c4c45288a70c12181c42a8c4f1b7e37cc281850d05ba0b4c30a423583e2057c0d3811502b604940d581a5024628a46e98ac508f209ac3a781a9150a08642f4839b072a178c3918235159229ac2b7832506a2094c28786050db62b1a0f8c15f034e04540ad8125035606940918a291ba62b1423c826b0e9e06a45428219072a178c0f88723159215bc192823514d61c141a88e250c662aec12985090a1a2afc1d38ab884a706940d481a7150a17a40cd8803100e4c0c16982e10e662ad45638697276d08d60d3811502b604940d28123046a2acc2f183950e462b24192856f02be06ac5148dd3158a11e4135874f03522a1410c85db0336) (q (ReplayFast.packedGroup 6 0x87c56e4adf8e461c0a56ec30315061fac9364adb860a084a20fc41f07812b4683580d520392b3e0699076959741dc06a901e9583034c5604ac9904a07ca563c22100b52b161108210958703448724ac181a2438255fc58f02dd2aee14c91c0951b2a3435f4ab981a242f255bc0d121812ad63b2830315292ace1498f1c956304b43d387ec94670a5c5194aada5aa0eea552c55b08292a8e17182a0952b1f7c1084a938fbe4a7a548c2370a692a363928650951702dc0374a8581a24062541c30304211066156841894ff034480a4a7d855a29e6292928c8153204c41c80a894ef03448494a7581a2407a539c0d1217d29c60f2802e94df034484e4a6d89961f4a535c5390eed297e639870894bb09c40894a5b84824f0a3b7c2370edd295626a83be94a701bc039858f2685293e2d693c4949b09e413f80729497105420885ab0b021582524c06f1ae201d2523c33b0459290e0d381ab00dd290619982a2947f4a2c24b4a3d87da00ca51dc35f02251f4621287d094731d540394a35866e4d0a519c303050d1f8e20a8d6b0fc528c67d48faf087a3e9a513c43d1fed22064408f9b05263f8a512c36f0e8522ae39192e50e0522262c1871c910f1c9435b4881852a0a647c8487b8a720c0c92148778a720fd243ac1fd006921ce184923087bf0f7c27083ca90bb15fc2c3841281530efc054849a90b7155433987f30829214e29c9268909713dc1e547fb86064b7c93647d7855a1afa3e9c7250d7d1f4621581488f9f158402347ad860e14ec921479d94ce10523cbc27304951e2e0ab821500e91dde41a84988edb06846dd437983420de20f8c1a303e1178628e85e08ea306745d7472f8af64df21cec607073905b601c816c8e5b00ec6d6472b863e1cb21ebc3d507ad1c465ec84108dff1434443456b866221ea268c47b0ad5097e12f84d087f70cd41fd46c9835a350a358c00b1a791abe197872a8d5b1d2c43943c18a1e0f02129c60504a508d630282348d4715f45bf468b87ce340a341c03b1a2107ee30281fa8ce718a43b646578afa212a32ac03f18ed08ce30382328c9f0dc4692462d8a2a1d422f7c58d0bdd173629092da8b97164463e45c98686162439045c3835e4bc22b5c47d0759159e2238245080d15962b385d30ac914d630682c903c514ce12f8c6a89a3191c63544b784de0d9c0ec824a88c30e641c982a0857b04ec15e88ab0f2d11262f8841b88460eb423e8410881316bc3a143fb8dfe0c4a1e0c2e10d8d0de628782e118590aae2be871683e309ac23c8aa283370564571417f89aa14e49ad417b8076104a0adc4d524c9045630685fc81570e7c1c68250812b1c9c351406584823222023c5ed034e02ac0d58065042a01bc01d80370bb6025423081a700ca085405581ab034a053c08a806f0076357403b841707e620743bf803719e6011c537820b010902560d281a7029e04540558065042a06ac037803719e600ec6ae84451ad101960558045008e02540d281a7029e04546b281ab00ca105c671803b1aba106c0bd8a3d14e20c8c1a7817f02ce29e43d585a702b505ee08a81a5034e053c0558065082e338c01d8d5d07e2359420d8045008e02540d5817f146e05ec537417f80ca02ac20b8ce3007600dc2ed85ed08c105ee1a7859d02fd019602381a7035601945368a7706f228d2032c395008e04540d281a7029e06ac2f180650e4235d40bd8b5d03361b8c36f8a74833729cc3728a8282f704540d281a7029e35d402381ab14e20c146a8406585560e541cf822d033607c403281ad0bb60e34314817b0e8901960cd82ab015601940d281a7029e04546ae83f5104a1dac1078d69046e06ac0d28377013233ca0f8c047022a06940d3814f03560e542f685e3073e2f8453f86611ad218a41fd8a7c83370aac1ca839f045a011c0d281a7029e04546b280950356178c0cd8a33042207c41e087d706622f8453a885b0c8235a431483fb966635721e0c1ab034e28cc0d683950bc607c41988c5714e507c60d581a7146615c40d48a270b3a354410887dd24d60a1c63080d906aa316a0cdc0950b3a02ac0228047022a069c0d581a9069e066c0f88a22833702ac08a81a5034e053c0d5819b258235720cdc395073e011c08a81a5034e053c1cd81ab0bc60e341bc83c1033615bc2b58527148228e464684c30e450f0617c8d5083370de404a859d012a0d3c0238115034a069c0a78d65192a176c0d5819b0bda0e7c1c683c1247619846b48a3f06ee2ccc32a86571b76290c4018a310e8a140c3588a3a878304540c0809486f302541a7859d0156011408a81f0855702ac0228047022a069c04a81ab14aa2974515834f0b3a07c62b8817f864631640b3415ba4760602055c047022a06940d3814f1aca06ac1ca85ed0bc60e7c6658231044202ac2188db114ad02ae0d281a7029e0454023839f072a08c46b28ccb044206ac52a8a5d01561b7451583230ae202542ce81a9144a0e6c1f786290a7e21243da816501b2036c5298a5b27960a92055c1ab072a178c3908d750dc6297a023c115034a069c0a780951aca06ac0d48047015635740bf803b007e056c6658cf3194e088403d807d0062083c1e7938d0fb24f646ab417f882e0e542f1838d0826103c31487211aea2eac6718d650356069c1ca839f199608c402682210f5a2b7436f8ade82b7) (ReplayFast.packedGroup 6 0x8c3c780b28b9f173c8638ce323a5173e2e391e30a7a43222e3c5390a6e434a29fc3f10ada2014423853e83df07bc36343d1876a0f421c1c3b508950dee2e7838306f6171c32181788fab00ec00441ef83de1f54446536391d2002252ec36714b94d7e13b822aa69314741d747f1841624821d5c4ad07550a6e45087f105354d1e4938008a67f0cdc188528980d24a222c7c48700d2163c218533ba73e2282997c59102e904a629c8128a4e312349385323867a0a8298cc4ad26d54bfe2c584c8a5f313049304659902e090432c52f186b2060a976c0110eb528ee1718a3aa5cb0c0c9d18a82a5b709040e952d586061f7c3f68a83258b06f41434be189662f8295cc2c903c140161f186229f573eac7fa853d20094ade95b90a3213214dc84b52b7a5fe14f429d912ea5334654857853d22ed2fce5f99187215614f48b94bf397e614ec29b90a897e72fcc85a524f90ba493a94bc58107f2158a947c31f250d4a362c59342a513163c0b9528785ae1ff2938c27f0195498633384a8a4bb0d9c1398112a4b3199c26184a6a49f14443f152498afe14442d581489f533ea43464e279c4e0eba923c47d248311fc30f523d93d21b2491cc63513c948c62428483180548b608b917d823243e6312907d8c3e09f49924fa9867e0a8236bc6d70a4604140818e3986d20b2a71bcd6b26a21052551c68f0d760cf45514e3581260c4c1b1814c9c670ccc15040578146015a717c6890c4938b6533842705521052715c5b50e15389e1d88a67095138962fa82eb05de1892711c99513320ed44ce4e218446258a70ec5f52731386e11f8243230138664c4895b0c6a263270ac1af00112f8e9698be29c230c147494b9b8c0a2e6a5adc03916b51db61aa876c83e31d3c0f847518e921d4208ac1af0229195601f865490b718a442d4bdf97be0ec22b5c74b0ad50926306824884bf11b412f4b3580822cd2552c04115490f7e30383de9c1b181c6af484b8c16212a704c0b70065218601f88609c0f0bdc0aa4e0185da0a8a6fdc0870a4a0bdc0bb81549bef154420a4c95839632540e34c01835e30026f8c275068608c26f7c335062121864308ba69bcf375c8944de189124e4a6eec303256d32fe7528cbf00b9375e30481af1bab18a499c4dcf8c1207f40f04dcd8a72481a5d3c03f08aa2e9a6dfc1af26d9325e06890f88c9b193464b4dbb856e4b3a6d9c43d172136c6407881324d64abc638d3c918e24a3a64bd23f246a0eec64b81d2966b18a459a4aa58c522a926d6c60525f128fe26a8a3f092e20c441c92350fde31c49e44d7581a242d26b8c0d121a535a606890b6990b09041064c7185160a046384a3f89aa28fc947420d990a0a2c14387e70fd248d43ed820d03a532160e481cb03ca085464281d29acb034484a4d5d81a2431a6a7c0d121950926162824903c535362428d3c9a9307943114d438c4a34f613e86609a67034480d4d2589aa455a688c4d52805318e3318c6280bb182402e4d038cc61b2c3464cf3895a198c5a9d26b110a0a1c5a986e8822b198c08a4ce78a7614e48ee4ce38a764772668c7cb27c5332e8e286292359332629c83f6998709ec06641398e4e04e2660c5252521329e96f93aa992f07946994c958516079493a4877882e21da649c2e5059532361b887449907090c09a464d8ca6193263ec7e5251131e6668929098ef0adc9444c738fca4b3a638d297039131ae06890ee98b303448594b978eca1f2c3f68b9698af157c0234b5d860a2d7243bc53926f621da62ac83717a1312e12182129893132c6f84c43860a10ea620c6490dd530f6265935a986b14dc18292b29863210426c4c2d906a2f42609c5391725303612092b2968b0c145a247cf84820c141fe4315871a178c1ca83150f9d2d0630580d116812fd629b8d4e97e714e48be4be1852e1eb2523c277148d2f669a386c497a716d43a14baf81a242ba5d6c0d320f92ea610f8cc8974f0f2432a83cc96272c4c35a4b9b8d96094c312827d27152e5e0ea931327912e0e06890c296ff03448504b7d8b0e2dee2c583a0910f0ab44434b7984860ff25abc7610eca2d5a5bbd10d0cc6442a3cec6630f392dd639b8b73830a2dc63ba88b496df03448624b6584821d943e587df16c92db631492f88f3b1b2c34846558caa11543ce8c0496d32f445aac83316aa20e25b3c24116cb083c6f581d296c71b2c35a4b61847e503a5afc53d07e92d766aa87df0fda32e22e4c6cb03961a442e4868e96b71f440a48547081d2d6618290b480bb4d840fb81c900ba071a5abd26b0fbe330a5a5c3650e892d065a08535169617642dd933696ab1f6c3f78cc296a71c345a947298c521ca25a9c28b0d252d463b39230969f034c82f4b4d852e44a25a5c5d91682025c29a47f78fee22325a3c36f17552d163b392b696830b2427b8b4110952d0e17b8288968307842e68106967f0a5c1424b3b843e083a59cc45908a205223d4c3f50f5204b2558cab105112cde10a8ce6966b156c2094a938eca2a4a599c21f16492ca605b8070964b090c9e14b23860648c258dc36704952c66120927a962f087c5414b138d760dac5d54b0b81a64452583c4b309312c1606991aa960710fc5c94aff81a242e257ec43f24b92bee06980d121312be620b8c4295ef034484f4af381a64102561c0d315852b8e11b932295bb))) (q (ReplayFast.packedGroup 6 0x6ac0d392c107360e541cf838d05121fb43d3883701fa358467092911a8103f624d849909aa38c42598d4681e3035c1d980f101a22a3c0788cb701ae03f46d781a9034a034408184cb02020ab40d5839f071a383c12685671a2607d601e809881fb06940d480d10202040c26582ad0bda178c1cf8a7900720104330843124c6094a078c1ab035228b46e980f1062a0e6c1cf8605046a4c9452840f1862a035c1d980fd01e22a3a0cdcb6d162103f62f485db073606941c681a909f20b2c08340f19bae1bf206bc0fd01e2034400380d70c0e288a07ec0f101a2001c06b839b034a0e340d48a2301fa041c3028609059503f62f485db0c0a13e2078c1a503520404078819b145e34e406b80fd073606941ca81a9055a2a3c331810309961acc3558a79062a18a464082a11b060a4c5d081f4951f17a42ed81a503524f02078ca8f055a03c2547c1a503520402078ca2f033603f40d281a901e22a26265810281e3377c2ed85e314f2355c2af853901e2011a0cdca2f1a72035c2f485db034a06a4080810309f20b24359819b1bbe2a246f2419b9b4e00140d38395073e0e349bc803f0076355c685831116363364181823f03352a260028a23007a37a49e68d0a945f035c07e81a5035233540808103055a132c5178a8894f306940d38a789513183c0d781a5034e288c9c28a8914f3052c0a682f714f12a260d7860f144617b42f18a81808228de21883b0945f06a40d28103099604041568cd50c1e06bc06b80fd0bb6069c1ca85ed095a125c41c87ef05120bdc511938502960f840208a809447294418a41f5834a06a40808103055a132c63440d78bd2178c26480d701f634e206bc0fd034a06a406b80d1145e0a4c14b8d951bda324466a8ce90202040c0fa8011055a132c65d8a23092e20e43f7828905ee011c292935a944706b40d581a7035203740718a23014a323c6904a2f81a203f42f485db035606942f681a9145e37b40808103055a132c14287ed106e126c292816d271a33a45d88cba945f03443bbc1a503520404595810281af0e541cd82a50bc617a426480fd034e06a45178d6d052e12cc5788a9d01ae0e541c68311008e14943bb4a2f81fa28bc14b8ded0bc617a426480fa945f0e541cd82a50bc617a426481ab034e06a451b84b31bda4e3465d8a8f151228bc01083d915dd2a6696f8286951f176c0d581a5034e178c0d480db02b22a3c67481212582157c54f4a37834a069c5788b490242047c92140fd8bd20e6c0d283950bc606a46f18a3717ae385c07e82ad0202034418a8d411532384c26482a5052e2a5e6b081a7072a0e340d4831106062a6c5fd80db15d903f66a08a3717ae385c07e8a9715322bae18a81a5034e0e541c68c57062601040a54a998c1e06bc99c86291c1607446fc4a978bd20e6c70986db07b221c4534c6031b15294699c8629162103f651b860f035e034407e8315267218a437e43158bb60c5207ec5e907360e542f18e1309920a9414b8a5101fa4a12528c1a70352294251bc39b071a33540688d611a82291470b82cb07b228da528cbf71532036c5754a379b5e0adc0d481ab271a32d41d784ad146e07940ea93ad0f9128de0068a69146e0a143f387ed246a1e540ea802501d129161ec884a946f0a2c14981c91b1518560d581a9005e00c40f283cf0c2928b61f58030945306ac0d28a37152e28a40298a4501022942514c1ab034a069c516808114512a5e0d281a7009e01f40268aae946f28dc0268a96946f06ac0d38a5900a628da5ebc1a503522d0427b8102828f21bc1ca839f27de051c4378bf92701051e4378b11007a051a1fdcdc51a7e0a5c7014377807a05320a3c377199a06940d3838d276e2c440a5814d07f6051a0eec1f70c120772437c86f06ee02ac9b04a71882e35121bbc377279608545388003034a06a40818d1b099636ac6db8da7163a090c5eb4dff9bfe377c9d18de89bff10fc2238dfe9a3706940d48101055a343e94f9237259d29c60d581a50bb617b422d839f071a093404f8cff14e2346a666d38910da315a572c14d06212af6068814c952f06940d38ae500f62af21bbc5db0bda4f2c22d8ccd073e0e3412682150356069c1ca823100e2105c1bb46fd81a64eda1bbc3771bd237fc37e8d1a86ef176c2f6845b152e0ddc9be8d0a952f069c0d48ddf1b56343c223824515262b9454b80d71a7d315e2ed83950bc60e34189855d008d2c462ed83950bc60e3462b486d834a069c1ca838d01aa2c444364a7199de090410787d9246a1f7c0d581a91aaa4b6c5388c9ea73f000c2ed85e300724e7a9e5cbf919aa4ede2ed83950bc60e340688c56a74710f42228d0aa73f157c9bf525ba4b6083a9ccc2090c454e262ed85e30ac64e2262bc31118ad4e4616484f88c27184c347538f8c221a329c4c047072a0e3418953818bb606ac0d285ed08b6026a9bfc5e90bb606941ca85ed071a011c0b68310a6fb1bf468d8cff048210f496b46fd887e0ddc96b823f1b6d170e1888046828f1bf42f485db034a069c1ca838d0352170c1888147162232dc9e0537b8b0e13229bac51b094d07860f0826f03c54d9628b851d094d4c1e30481e2a3a73f2c7e8843d1f91432618483052125338e2888589029122a61c382a0911b0da408248478b4a1d241358643260d20162d086e10e6622a4389478f8a16) (q (ReplayFast.packedGroup 6 0xe542f6839f071a0c446e2937f1b4633546568c8f19ae11746e18d05049610fc11f80a514c905860558047034a069c1ca838d062205b455e40f18ece04d2055c077015603440788dc5028e06ac0d385ed035206b4647932119ae076c6b381ab1b9208840b08a56835302ac06880f100ee37140a380771afe06ac0d3932119ae004c10e81a903b710746e441a98a4a01dc0d581a507ea206c41287790ed60164107823703ea058629283f5104a1dac107881b0ef206ac0d281a91a0a1ac45538cad00fe2cbc9c68c7b166103c62ab855b15d502ae0d581a701e22c44960807719ae03c42ed85e30ac20ee403b81611afe335c1ca839f04620e6c1ca81cb054a071c0d68b1100ee35440d581a5073e0e345118d3502b202ac01f809903b60932055c1a5034e2abc0d58a2b1a0a02ac03d8ad282c301dc66b8b110c520e541c68311073e06c411581b100ee35441cd81ab034e0e540d48d350542056456a8a2b11fe2a1c14c8dd10cca05846568021003e0fec7028acc82c306ac0d4802f1c0a371a078c0770a4a06940d480d317f2370c0788cd702c2371469a80111606341408184cb27021acc1e78a7a877308846e4416180ee35442aa8ddb0612354429292b51a6903c603b8bf91b8614940788d7f077234d4006816119590fee0d281a717322cb408f8ad881e301dc5fc8dc301e232b40078525077306ac0d392c1028e37145218b03006e3412078c07717f2370c06981a50352040c6e384cb079e34d404fc01514f501de0788077013e2fe406981a503520ee408082ad08160fec6ab84a305ee011c2ac83051be5128e15683fb1aae01e465785db035617b4436804110de00e46ef845d19b202942518bc51b0608741088a590fbe0fc43be86b089470df46f243fb995e0fec21dc3030875102e0d78d0b0816355c6f2830318c208849258cd8881700f443643fb801a34e21dcc09f01a60e6c0d2838d035218540814315852648a20cdc23f24ed03c604f80d3073606ac0d2838d03520404017810303fa159a03bc0f107d601da0b6c395071a01041884077813e034c0d281a900ee05b424e810282db027c5fc819b02da034c0d28395071a06a402382f706220c4c4368041242204041568dff0bd101de04f80d30b86027c0698747073606941c681a900ee0b2c0804077813e17b406981a50bc606a408184a301fa01dc18a886d00722a0218ac5db0bc60c54205856280ef027c5fc80f1035206940698103094603f42658101055a18240cd816d079e0e6c0d581a7072a0e7c1c685550ab21bd40a38315008637fc128807707724d840ef8417101a203c150861d103e49ac34783f307f60a120cdc09f01a60e6c0d285ed0bc60e340d48103020213bc16581af2496066c18a803f146d170e1ca838d008e12a43368312833706941cd809f0352034c08184ef071a040416581af072a127464785c282db03c41e78c9f19de003404f80d3034a06a43b4881315120ef2078c09f01a60e6c0d581a5071a06a40788103020200c426584ef055a0b2c0b686b31a4e33bc64f800d0eca1fb443f82850d42066c36088708d670e541c6803d0d6505b604f80d301e206a40d2810302020ab40b6843f075e127402382f70bd3132c44e828882db17a42ed81a50bda0ebc261849d0eee05b40208cdd1a7e380c00893bc8eef0e541c6849d0b8503c604f80d3034a06a407884ef020503c60788315013e0e6c0d28395071a06a416581070d67170c24e83ae8c2b04042b3c4ef05950c5604f80d31c29066e677829319f103f60d792e681e321b404fc09f01e2384c2f4839b072a178c26482a51a820a5c54b80fd01a206b42f180f10bd213242f6938507624de42184161835606a40b040fd813e03c45348e1281af49b400792de813f03f404f800701a218140cd8314813f28a406b809f0eee03f40d281a902020b243598103055a132c07885e90bc634c430a84c90ace328c0d58395001e002c6978cc5076206b465e8a52945303f40d281a902020b2415681030996027c3bb80d70356069c69886150ace328c0058cc525824e7a359c1a5035204041568103099629e401c8041007a1acc30a8d308d670e7c1c6824b0d66334c6d58cff1952002c62946b38766176c2f6845d028e159c3598cb3193e326451492728d670e6c1ca839f071a003c0058c95199d159e9ad87650a4a1fb45a18046813f159c0688aeb0ace1acc06b80f101fa32dc1d9809e8d6703440d281a9000a040c08084cb055a29e204fc60516da380c2ed81ab034a17b41cf838d1c3e38a422d824d279a027c690456781ae03c407e83150ace06940d4810301ae03c407e83151ada159c0d28395071a06a426583110202011c1818a7c8acf17a42f18007099238a41d783b1079e105c2b3875d1c05159e3348629183503f607880d7076617a42ed81a5035213e408382ad151e03442b384330d66178c2f484c90bb603f414482f7008e4c041d840fd872a0e343f6883701fa14942e146b3835606a47098d41167e1f9c3f6923f0eca0eec00683cf006232d22b3c5e301e217a406b83b3035206942ed84f9020e132415685671c26350459f87ed0eca4dac0068cb48acf035c1d981a9034a17a42ed84f9020e2a3c068831500060ab407886b30c52105429280fd0ace20e43f783031ada2cfc69646b381ae0ecc37e8a8e8acf) (ReplayFast.packedGroup 6 0x5a42fd81af10791c662c881690bf606bc08e871905260c0c481899302b21eac41ec69323151eae04985fb035e00142fc85870afe1c041b28311066a01d47a74719835e45722c8c60302d2177c2e985fb035e411c437869282d317ec2fc81ad15de2cc4578868d05de2cbc38c81688a63255c35688fc885708fc0f5893e82d314c42158309165e16045d38169000a001c5f1815317be12d6022883c885714c45d38b2f0b022f7c5f181690856164425a8045000a001c0a985fb074a241c02588c70f5620f61108b5a8f57270c00380050bf214f429d815902424d1c5f7808d082a41aa25ac005000e054c48d8a151396048c37184b48b2310ac5d38b2f0b022f8c29886e10dbe270a298cbdf02d206b4110821d229512d60d684b4885705a40028007174e2cbc2c08be302a62f7c59881ad1232272450981230856288437284b5843a428a215cb3115de28045978581142600140038ba717c6054c2fd83a5139224640918a650926282c578868d05de174c0d686a711521d020b4c005000e2e9c597858117c6054c5ef85fb074a2cc45778af10d1a174c2b48169123228044e48a13065a048c0b38a65096a1eac29884930dca48ec5058a210d4e1d043278349030224e20b4cba7165e16045f18aef085605a44df89fb02461b8c25a442b800a001c5d38b2f0b022f8c0a98bdf0bf60e940d6890712261b8c25a8bdb08564adc181821f238912d60028007174e2cbc2c08be302a62d245ef416997be0cbc59785810bf62cc45778af10d1a0bbc2e98569035a05a425a82a1070e164437186e1126628541a7811f0e82059c35387ab140a48ec2d181808b2306b42fd8b3115de2bc434682ef02d212d4150838717be0cbc5d38b2f0b022f8c2e985691386249c36f859d0242272c0b387410f561a5c35388411382124c27e84d6896b05a4597858116622bbc57885910dc61b8425a8a148b232e9c597858117c62cc45778af113861b7c4e584b59a06193a0b4cbdf065e00140038ba7165e16045f181530bf62cc45778af10d1a0bbc33885910bba174c2b481ad0d462284452883d0f66059c0b480db05420e1c25a89c311e2047c08d893303322f6c0028a8a896b001c002812302424d8c9a380f51382124c27e84b497bf2cbc2c085fb000e0e945d38af10ce22cc42c88aef12e625a45fb8bde97f32bd43514be3800e00145f14bf796622cbc2fd8aef15e21a3417785f9035a1c66719871897bf001c0028bdf12c22f8e1998e3497bf25b447f8007000a0bdc09186e302a61a8c86290e91136229417e849324761ecc4b5882701b6238407a891f0b3a06025edcbdb1ece0c0c7984bdb86120c147934bd786063d7a5d3c5fb16622bbc578868d05de2e860d6932297333e141828f5e96b706b4596909a969306b4878821f21452d0e4e489c70cea26fa59fc12321f60c148604b39843e43b2598c58d165f2bbc1d84b2d843a087c795402d805a4c92523c04b009a25922c8c1ad15e22cb42c68591148d2cb619d8aef0bf606b434682ef05412cae2fa8622962306b41174a47948e08ba578c1ad00c1291e00281ad00e2291c03a4aef8bbe174c0d6886f00c12bb63018f8095d7246431f890a90f73dd47bc8f5f10f6059a56cc3631ac52b5613580b295a70e4c1cc82a4959b16b40a445e98206042428e85e8957b061c0814aaf829a0cdc1894aa7856e49e20b0c4d50fce1fb491f883702c12a7e2c8834526852a7654e8e971d460a5c7344a9d953a3b1414c8e6c953b0a541498e7895370f8c1d64a978b660eb423d8396951f003c3b44a89855a4c72527c4a7149e12aa543c6671503130c0234a7d875a29e6216839694d3144427c4a67a1ae180484b4a65a1d20c1485d4a5d847e2e9252cc8e310a2262a52bc9ad001129463148ba6808f011c2534a4387620ebc20b93f894774ab40e94047808e389a51bc04714b928be0238ce2945b011c92e4a2b808e493a514c0471c6d1f8e02387e29447011c924489d808e28ea448c0471c590176023805c90eb011c5ad4871808e2ce242dc04710b51f4602387d090df011c6c4472d808e1cb2113c047044d21b60238c509037011c53347f5808e2f7a3f9c0470fe51dde02388908ecf011c3fa4711808e2f6a1ebc04707ad1bf60238710873b011c1ce4397808e0e5a1c7c047071d0c6e023831a8633011c18c4317808e0c5a154c04705510a9e02382a68d83011c9a84149808e0522089c04702251ace1ea8423075903be6e780ef10e91ac601e818f19f91a8621f8d8c8c2b061c32d85ed820617a6173811a8bc7463c2ff91988bb701844c945c38c0e223a2b3c66d0949128e11b83fc8943214c6198a6a881710f459e43fb8a6e0fd21dcc4a107610e7e22283f28737087466d439583ca4afa1c6c05302550dde29e926883eb2f8c3af41db802a4d6a0d5c0152451069e99a8a94834b08fc4ad4161a5564e720a3c3cf274902ae33486ba803300640e940778fca074a023c0770156058437e804726fe335a023c3950156011c1c681610dfa051c18881a5034e0dda0b6c0130355051e0a380ab008e0bdc6e5816d193e33e400581ab843a4bda0b6cdcb02da051c055804705ee01dc6bf8cad043a08443ef877d03b61ac20b6c16100ee37120a3c1ad02c2051c0e381f7015a05b20d4c00d16c905b60b086fd0156011c03b85db0356)))) (q (q (ReplayFast.packedGroup 6 0x8bc45189728e1f3d040a180af035a3c3414b8f348b27050c05781ad096b444c89a82972059050e6788809261e4ccc40488450e1e1b740b480071206266c2fd8693134a02bc00281ad133e12a42c9842f075e08bc4ae88a301b623940a1814d1246048425a8f22828702bc0b481af035a03cc4508991059a0bd44d186750a0e050c88582b72235228e81882211e19228605781690bba06b408d80f500522674461849300963cea387c169000e266c2fd8693134a02bc0d69333095222841c8870f2072455425991428e1f05a4481899b015e06b445188e501b640d43879030914717749b5811a908b4ccc422487ba19206b488f8303214521160b489931206269405785fb000e00142fc81ad133e054c38481230dc6428a404c0af02d217ec00380050bf206b42bf858b108a264c40481530e120c0c18290a2908b05a44d281690b16240c2c38997015e00140d687b512ba01d431f80531e79209e2fd8007000a17e40d681530e124ada404c993120626942fd8007000a17e44cf81530e12048c37190c48f3f088c20e86c88e3314f42b446ad92d2038c47f45698612270a2a2c545082502be30080ae8983408c14990c084571f7c3d3812a815f4c440d6822b015e11c66ad822e815f05a4238822b0bf633c434989a5015e257410e84c11ab63e02260c99b0cea268c30e83ae845708ac678816908e2269400285870afe1c64356895d00ea087457685f9000a217425683310ad219c42608717114a1ecc43d4719933e26942fd8007000a17e44c9870902a6048c37190f08d5b17ec2fc833511421c041b286ac88e305a467885df0ba611c44378300845702bc0b48569120608ac67889190c32186c48b89090a16196616d88090cee4cea115c169120633c405784710b0e08ac1c98391178e4c92238c5fb0d260c02115c915121611c40b4890319e2246419580af0ad217ec0d780050bf20c0433886930d1e1c5c2bf82f3114608ac384870106ca1ddc089807511fe09bc10e89010cb23d3a115c57f0bf2001442e80071142054c422822a815f33c40574591868614c60d6827904590c06180829315750c068298295210508f682d8295211d08ae80f906d210e14f407c89c2815f05a42b48007000a17e42c8853110ba161c2bf830105ee08ac4d289031282265c4cf8331033e079c0f481eb0e3208f404988a1023a053419a817700ea257410e8f7502ce0fc43d88a5d13321dc40578f03011a230a11ec169134a1d2c2b485fb035e17e436e87010e2a0d944538c4f047a09344bb471982d2240c1c5839311421ab6188811d0e3108ae18085310afe161c2c885690456079c0f481b30f6a25cc47f89650e960cac0cf86ad06ca1e7c1c988a106221b7408e8715114a229c3d98c4f02ce08f4026895b04e222fa356c96d12e617ec2fc89750e021b7c04991c5023a0a4c14a86ac8f3f0cac2ef8365035e1984126896f12b611c4120879e8f6b00140d68335162201c413b822c845717ec2fc895711fa0cac11587b5104e0cd445086dd0e021c541b288a506221ecc08e81669143001c0028e34904f001403a8f5e8f6b011410e8b1112790c06298857f0b2205a42fd8007000a17e43848153060225044ab88fd128a254409186e3218a08ae149829504550c0600280070afe054c2fc85fb0e12161c0b481e703d20c0403a87b5036625cc47f896112da209c09186e3052643123dac99312ba08745cc430183d2079c2bf81690ad21ed40dc89a51206264c19888a105fa0c02413c005000e15fc0a985f90bf61c242b4831f06020c0c18290248603001400381530bf217ec3848301104e1d2c45089130dc61c546ec87a091431d2c0cf932d26de4b3432b830902c9209e48c8a13033e048c4138d5325dd1ed62bf81e703d21ed4002800702a617e42fd870910ba05a445089a51232272450982930532048c85c90c5167e14dc26090ba914307a40f38005000e15fc0a981690ad21d2c422819f066222844c9899f02461b8c32b90c5114e0bf462748a18e9607a40f3829305321c5c4538c4f047a0c0441e897a86030bfc18090c4908b0014003857f02a617e442e81691206241c489829305321b8c8da90c5239e14e426091bc8f6b17e42fd870902d215a41a48b11008a1ed4422874b1142240c483891306560a4c14c86e31bb21e8438b48a18e9605a42b4819f06624cb49b792cd0e2e195c0b3885985320c244c94845800a001c0a981690ad2269448c89c914260ca4149819f0246354c97781668f6b001400381530bf217ec38481690f6a269448c89c914260ca4091889f1aee0c146a947b5800a001c0a981690ad21d2c42c8903120e244c19586e30e2a229c6278dd9060635ca298c6030a6115ae3da88448a6316440b485310ad6250447e80e3129915ae0b481e703d215ac45088a9934a038c50048a1833e05a42b4874b06621c5c4538c4f047a228414982b305fa49e2450c5fb0d26470241ec1af04da09322b5c1690bf61a4c4818293238114c60b485fb0d26420a115c1ad12ae23f4298856b023a0c0c022821d128a24f419a8311071608aa2c8c6030b211eae10e8f4e8e3305a44cb89a5066215a436e86af0cae25744528b110f6601140b345918b22177c2e981af0e321eac41e829310de458241ec1690ad2269448183310e2e22943d98167008a0874588895c8f57) (q (ReplayFast.packedGroup 6 0x1a643994d218d0a1b6a596cb2d1e46088484d467b80f6097405945078a0e19ea68dc19d08de01f468544938926165c5d94d138236052417385b30211342e2d38aaa8e5f047c2d1872e9a0b161c67fc4830291163e1d680331852163a17ac52305ea1b6a67cc69f0e650e0e2cf838295ab1a9c961447988f22b52678ccef224a088479b4cef843e08747b64ced8cd6139c2554ce99c363f32670d26b1856221414384990cfe1ba266cc4bb0291335694e8a230d0531061538412981b10a437e4bd5887a3032174c537060a2f5424c88330fb6224c620821281af0ba417a8cd301ad333e34f8984996b147c659c47d02911b6666e814881af035c05785f505e61b646708148995b32b465a88b6993f09a4130896e992326044f9864513f1035e06b8cd490d70c7c19589c88f0f21ac0c240d799660bbc17a8c9101ae23943c380251186122c4ca4c9185e617d464f8c91091a188a648c2f505de0bcc46c8ccf05d226446488cb2993f0bd417782f311b2333c17489911966122c648cc91118626640d7800512ee02740e7807f1ca932460d7839911db0e2412648d9805e122c01a46d59f6a180c7e940d785ea0bcc6598399071206bc12682e9193e32442eb86d5000a17e40d686d10e8a33a41e7848b09060f7404e841111da32dc46c88c117da1924140919101ae4422476c1af003e23b466c88e299d306bc00285f90bea188c1e4848d090a32b404e841111da238c45b8cd980fe474a64fc8e7193e007c24588c4992332440e78025003e25f424588c099af09044bc4ccf8daa06b454e4cb38daa02bc0d781ad05e60bbc17482f507320e244a08cb30da2333c4a58cd50bae335c436824d0e8a24fc4ac86491d4233647614ce38292334e0038cd319ad333e67182f30bea0ba417a8ce1199d338e17482f50a2a335a670c47d19bb11fc3114cd9852a3bba659c6d105e60bd446f8cd5199a252c2eb82e9128606bc2fa8399071209343a2893f12b2192466c8623128e12346594cd9927e252c0d780050bf2122c24183dd117a0274208807f17da3f4415b900e99af001c0824cd585ea0ba400381050db20bd417480af0292001c669c5b70201333e0578007029216ec0804ccd890211f445e8cc58042251a65dc94912a622f40028073127a013c31b8e48996f273424588cc996b008c4754caf835a32d415b8caf1d4932d60d781ad1d2a0a4c7354cb3804222f2657c293056e39ea656c01f004a2322654c5b50e011426284850d139d328e49f81b312b5327e4a18025135532664b383b512d5324e4848911076a2432487c0dd01b2243a648c8df039e238a63dc2fd0b5231ea640c1af192531ee181830516e306045b8873298af1d3c13487fc98a3168c2d48a0c8cf719ec16d86c497ef06b41504be3800e2fdc2dd85b302122fdc2d685d7015e175436085bb0b662f8c2fd8007095610cc0d78005055a3144081824105ce484c1658c0706be055487a4c518bf6001c0d780050bf2040c55d82e705960d7c4bd81550e1630ce181830521f92f8e00381af17c604240818bfb86be345a5fbcba7032a2fdc5d38005157602825f1c5fb000e00142fc870b02aa2f8a5fbc005174e16dc050809b04e216d42d585fb035e17e45fb870b06c209325fbc5b70b56001c0028aaf02aa2fdc5f190fd09d20c0c90a853913852abe003800501260d845574bf78b6e16ac003800502aa1c645f1830509d2270c29b90e6974f06bc1278ba697c7474438c90c2974f2f8c5d38bf709e63fc25fbcbe3174e08fc4c0844509e647ba5f1cba70bea0f347f8823f17be260422291ee974f2e9c5efc1af049d2e9e5d3823f0482403a5d3c981087e10f48074b5b87c6052259fc30715312bae2fd800715d52cc61499274965f132c51d4af1815e17d41e584e110e12bbe173836b05952bb64d783b513552bae28c8513094d2aee00381af020634a408447a98a720c0c3d44a8b8bf6001c25385ab0951255e2fd80070bea13941e685ad095525360f5800f00ed223610e801327851e1e010801f132a18744a0447388e615e4058871526de1e1a413c0e301ba236a404c0050bf21094208870f890201c2356c6ad12b919f650e8a010cf626922c9c5fb035a01841768fa88b13001c00289c302424d1a25ac275264911c64fa83b513ad05a6446819882870ce418940af82d2161c2c48471101202bc25a89e912e6014c2c940af82d216242c384711012162c0a180af035a23fc5759117098e451c14b9030896b1c3c2c98143015e06b425a867d228d12d623888090bf200140b4885d0b0e050c05781ad0442259420e84b48e1f131c0b44593800a05a42c3858b08e2202403a80af035a131c387447182d215fc2388827129a1c6400381690afe4be42fc800510ba164a4a6c00702d215fc23892f90bf617e42c48709028602bc0d6911f20720a5c8aa48a1939619244bd4827800e05a42bf847125f200142c58153028602bc0d69093213e0a5c80a480982d2162c2c387b488e317e4002816910ba162c2c4857f015e17ec00381530e12209c43d89c282d333b40a180af02d217ec0d68693261e202481a88a108e21ab2450c80902d217ec34980af035a451c0d681690bf61a4c05788090442356c7a048099ab6202243dc1ad10f520269878143101219f45004845852e445a404c143015e06b433f891901c6) (ReplayFast.packedGroup 6 0xcfc5dc89a7008a358c0b145538aa6283449d89cb13f2276c2d1834f023e0ed427f818109b2210c3dd45538b4a17142a989b90b8224a22e2c9311382170608f8b708aa7001c00284ff0aa64d1c4968351076a3194399455389fe2dc471b811f115e26f442183b509b10a6e2fa931f0bf61afc34b80af000e17e436e87030e020d7c08185230bc2206414d813d0aa616942e085c513b2282c49c89f709fe0ed46328e368b8323ec48885a51926242471b84ff18c904f609e933e8b4b17042d245c5853617d405785f90bf61c0498f80070d7e1c0c1af81030a46178440c86970dba055c2be85530e2a16962e285a10b4a1d444e847158bea4c7c2fc85fb0e061c0435f835f000e035c08185230bc202bc40c81570aa615f4198819f05361d2434b86dd14922dc41ae8e37115a22cc9b787bf0e2a061408e83111bde0e4c03c81af035a17d458d8b211c32188c5ba807b0412009c4664a49926224b497789288aa702bc40c83170aa6153c1888def0726120c0d78005049a359c05083a726d6292214dc5f5015e17e42fd8701263e001c35f80d70e060d7c08185230bc2206434b8a0d127628844fc85a3033a1d2c97583111bde0e4c18e8333066e25d44d3891b0afa4bbc4ed802d12b20b5c0d992f905360e9c50152f98c6a185c50d52ef89fe0ed42358c30a5d71d2c057881913f2154c09e83170292246c4ed84670afa13fc1da8c319862200a5b8cc5106ba2dc296fc6370c7e2862422c1ad060240c44229146992332449f086490c8e286a3a8c9ef125a27e427f87508bc317d498f80d7000e040c96f85e10e8d4b9e0518481091632dc49489db16ea25f2520c1ad14814b7e2fa931f000e040c29180af076213242fd8b62a59f15e42bd89188b131624091811f12654b0e3a7874d142d4ab639a815d0b4224c2955c36f06c21c0a93cc5b106c605140cc4bf186a60d5c5f84b4b8b6a2d2a93bc1cf0c8e3f42225c3b5089549d61af82caa4e70dc40504e1f923624045ba890c96e716a45b987308ee716042d581488cbb099423a865c87830f042878772858b387c2a6814885830b141608112a4df18a42aa840ca4db3be41108fbe95672acc14b82951e1949a66e183ca98f314ec63c8bd0a4c71ffc184822aa4c309bc1b381d9049949762a88682a49f0adc0ea52498c0e0f6430f851b01f537fe1ec8dfea46f000c5434c65915e210c26c4b15820e04140688198961f10fc61a4b0d962a2c342ba8577161d2c3658a8b0d0afa319258ac5730af215ec58a449580421252177c33f05dd481e4d3899912462dd44bb4fa9994606cc48f897512ce2dd61ac8b749ecf036406d899a9e4f247c61b88be9d8b1d249ab4ab39e822acc7b14b1f9eea087c79c46878e920d4458f928e85df0bbc34382a29c6f0d743994bf997f235fa60ac4110a9e32d25dcc3170a9e2ee253cc81b0b5629e237ac6f5182938d615483ac9c67108c0a440898c524ff4614929d08fa0222718c5ad0b620282716c6cb0be2094c312827d041138a626192609c4f00fc42d4e1f895612a470bc4e51b3b12fc0a4489d80e23674039446188c2227242bd25501aa215c59a4e158bee1a42709c5f30d21383e23e848b013538361d78253090a21ba705c6630d961aec2718e0589ea05225bec5df16f9380e22784109bff0f2c6fcca97079137ce19b81748253067c0ce81289bdb121c1d64de98a3a05226f2c1050bd61aea6f1c4ad01f5377e26a849695fb149457e42498c1a09240f081129bb716ac2b14dd9887e4efa6e9c305275d374676785ff1da502e601b80b89b970404271811a83fb204492693b480bf07f402f4dc9879a327466a4dc782ee132c0844bbf807e2efa024c049010915fe1e68d870b5a15fc60f81488e570c7c140872b0ff20c2a1c2c261064e0e126e2c52126912276199889c903316b423d8148853719fc40c80e30535370e2d983969b6f38349b58b81046614442c385b309a20522275c3d90c0e13ac1e54d738076216a5b1c60516c521de256887681df13cc22983c6811318a443783a70a9e104a02fc60903be0fac5e380ef0066121c70a808900be35ca6d7c3870726092a42bc5570852108c2138041097605245e685b70b76215a5e6c155029a0cdc5e64daba4ae111c99540c784f6031a161c0d705861aea6d3c305240d368e93791389b2b0e4c1cc82a2945728ac2544d8b817a026a6c4c55509511c1600587608b0b2a7c9a185850e09349e2d08d2699f3168467c4d8384fa0b94089454381b615dc2a181648a8b18a42a2438388d60e0a5bac5a9010219245ba487d85e208223c3c25f01020d643c3482d88da21f2225c46d0c8e097c416844a8d8f166c1ab869b0e664bac3634d7f8afa0cc40b34d7786aa169c0c24d7384e2032a6b6c3d914c24a141ef85b3089a21bc0a4842707511d061b787409ac70a4c14b909e9ac342546abc6012195354e30090ec9aa318047954d478c064692598c2b71661311615b9228909f144c0a4478d86be1dda3c4c4770a1a008416c80d92705125602680d91c7511e641b8494870331143c6847882771e243b8879b109e0e0409d42f385e6044a155c331055535060cf857d27be195a69fc3e7075d34e62428d3589120eb2698c6cf02911bb6369814882fb1bb40be484990921dd40c04d2f874e2f1a696c34f030534a61d3936a9a4f))) (q (ReplayFast.packedGroup 6 0x2bc51a428f80a20a3c0d7916304ce17ec00385f90dba2aec08182e706a20b2c381834906160474343811f157606bc8b18c510e2a38dc45987bf030a08fc54f8900861706bc003810305ce0b2c1c3834906a231445b8818113961ee45fb87f9134e0c7c185428f80a2001c14d828e86f717d41bd43238eca4b52147c0070896014423a828f23fe06b43009136851f014419185f90bf61c2c1338c51035a171421d85e10eca1f2c3ef87ed050a0a2418f834f0ea2366c81b828f0dee082c0eb437b879614841bd46f7833a2a4c37b820e8ea31d943f682850526180484246f784724c9c97845e180a206bc0d6910d0c0246322e2c1af035a17145f185e08b8b06b437b9037035a00342e28ea48def003c00a8e7b0b8b0ec41d783e9062d11d62fc85fb0e160c8c13380510dba156c23a81af035a171418189cb06ba2aec37b85e1a21a005482445c5835a4284009929d1e5d11d62fc85fb0e16156c1338051035e1b7421d90b308ea08fc5b88abb131d11d62fc85fb0e16156c02881af2166099c62886dd08ea34b43df88b31c6e2aec4c7824121e911d65b889ca8647001c08485f90bf60c8c38585250e0611d4256826700a2001c0d786dd1576040c173851d059634841a48387071617142f086f786061a1e4e5897b048208fc5b945e1835e06b48868303231a08b410f89608b8b31440ce81af035a2dc40c08a0d131e272c50f87bb24761d3428093171086135c24c88390fde0a1418f82db0ffa1b1411c829522190c8e02883228a670c6c6954475800e112e156810886f702bc2fa8d87159a0f32133c267125e24ec3a489310b4201442fd8007035e00142fc86dd157604240818921055a0b9c28e835b06a21c0c38593471a42149449b86990a02349c45788b5262e210c26b837b22c609048e4437b835e06b424c88390fde0a1416d831f0d8a363c14a8c4f04724432133c0510bf6001c2fc837b04ce0a6c3854385800e04221bdc0510bf617e4191870286a306bc93a4323800e0a6e0d7828d17f60422146c0070205099e00389311276001436e86f7268e0d4413389370d32349c45793170a0e248c08184ad0b25099e0038103263217aa12fc1af089e093a028c0510bea4c7c14d85fb015e001c2fc825f06721c2c08185ad0a4632d440c83ac84bf17d498f829b03cf02bc1914051835a17d498f829b05de035c2fd86bf0d2e02bc00380050bf21b741e680510e1616fc20a833906be0c4408e81030a46052412f80a103ce481c0ce8c5116e227e44c78bed06b202040c0923b0f7e099c4ac82d7051a16444ba8fa919f60e12146c2d713f2263c0408359035a32442e282911f81099e1af811304ae06b43c68d8312ea32441938d1d0bc23f020f3c005014217e42fa835f022610541e681ad126624c449d892d1246165c49081e717da0d6c324891d0f1a360c13d891f126a22ec19381a300fe211c1468fc084bf06bc0028a370136093a0f3c92d1276119c12b81af000a06b4050892106b6192439988b10ee2205c0f388bb00fe02cc7e081eb1fa1079e13f92e718da24d2028c5f5035a4c7c14d82ef0bf61afc34b8007035e001436e86f700a20d241c583670142079c9a38931127624b449189210b421ccc32488b1102e097c48e825b0d0e346411f8db484bf186412f893483cf035c62881e7264a005c30e86191922099c71b88af116222cc40a88170f7e0dec4c089cd13e611d4299437b86f626144be84ff08d60f421bdc37b04be2712133cc51141a27e44c789db1436020422541e798a206740d682ef03ce272c4fc89a712b2263c12d808104ce4a3c91d8d2d023a047c38aca9f1235099e0d681b919f5079e0ce81af035a1d2471b88b326061efc1338269010219241bd8fc11fa23f844c989450522079c2f0c28d0ff909a64bb893f0e2a09a413089890b22256a1bdc0810c9234b41818fe084cf26f44cc894b1302096c947405185361bdc0d685f5263e0bbc06b85fb0d7e1a5c0d786dd00a2099c0ce8c5106f617843a4835d1c6e22cc98187bf030a01e41278e1f240e0d1408982570e2a2dd44de928f12951c564bd928f127d17864e589a7123625641a7831f068a0b5c2e28591145a16922e2c9f9033a06bc50d8c572476061403c8081049e263a1bdc267053617d498f80d70dba0dec4e5891b068a044c13a826f0b4b25d42a9c20b131d0dee62885f50bf61afc34b80af06ba38dc45987bf030a01e425b8e1f068a0c8e365872284cf06b42fa931f05360bbc06b8697000e001436e9347126224ec47d892d12460d442d083450e66044c9818267123a09d413787f1123d099e12b874906a24a3c0d1837b117609fc49a4051800e17d498f810305361bdc34b80050dba154c02885c50b420c8c1338697035e1b741ae8e37023e22cc4de87bf16ea06144bd8079049d0c8e36e86970b8a16842a98007020617d498f800516e2099e9a383510e6622c43b8892d035e00142f585cd002e00a448e88bb013611bc133824f016601fc49040518d2e0a6c37b85f5263e1b742a98007000a055c0a581030a46283449d89f900a213f45018d2f0bd5014637b89cb023e0d3c36e83230bea17ec35f8a0d0b4606043dc87f906164b3491d819f055a06b42d289eb0af611a462d81671006014418a8d4a8b4b17ec2d28b630b8302bc39145a58dee272c19181ad0e36) (q (ReplayFast.packedGroup 6 0x5542fc8d6b08ce0dec24582df0a02284449b89c7131627d44f38a17024a0fc432390d885bf4b0c002800702aa0b7c00280a1062e24ac4968935117624841f8864700fe3fe21bdd2c3000a02841ba800702aa0d6416f8317125624a44968935124215b41f886471bfa4bba18bc19d062e26f44ee8125069e15b49f54317833a0c5c4bd897f024a14fa1acc50109fe275a18bc19d06b202045558a310a5a14ac7fa42df926627c45078787130d06062f284670bf617e43848a13143a099c2cb874d0a021a3c0c0847b090a09c41bd41819272067405789e90ada124c2648a00823f01440038109035e0dac08182e705961aa416d81ef0bae119c01180af000a17e40d686dd0de21bec08f82df080e0c5c0c081570296157c208825f101211fc23e8481045e4b0c1bf8939139227a4397897286ff055c586837f0b464f94495437f833e17446a087751c323c9c31f9238862f101c2f285d708ce0c5c23d8485090e09c41ba92c306f60dfc49788bb0aea068c524437f833a10ec1bf89fd083627ca21dc9cf12fa2734464857506b2346a1bfc19d06fe260c4c0841b8aea4bba1bfc19d06b21e1c4f688cd0aea01ec555437b927227dc50c87871319060620380070212040c1738467030224e45008919143a27a40ce85a30ae62e843a6884d134a4c5c2834181880e001c084810305ce0dec0c085a306ea24dc47d892b08fe2e8449a89230c6619620c0c0070212040c17385f50bae119c05780050bf2060408e855f248e10420c0c5fb0d1a001c00281ad03022e8497a814b00ea2cb447f418186f606040ce837f126e24bc49186bd0cea220a203c50109fa27fa1bac5a30b3e24b20c0c74b06f6174442688550eea4c5c4528181126e1af4491418183020dd41a78b430e250dee2ba857913bd0b7e2f285d7015e17ec0038005035a17d416f855f02962a8c26442df800a17e420d411f80a21bec3788007021206bc1b5810305ce0b2c35482db03de008c248921117121d1c08f82df06f623ec48c819d0b46245c3a6846709ae210440185792462242a1bdc007015e00142f4816f018210b444e42df815e001428084ff122e275c2458483113a05ba08fc5f51b0e119c00382df06f6168c08f834f03021eec42184d70a0213fc4eb83e50bd10dee0cf8467126e24e43a685010afa2ecc2cf892d08f611fc2408255125624d445d80790c6601349ee42df833e249c4e389c90b461d34280857d17650b6e0288007035e1a5c0848aef020509c60d7800504e107be0f7838484e309341278271013507be00392bb00a20dac0578007035e17d416581030e721aa40a481218a4248b2011c051015e001c0d7810902060dac17382cb0e72008c21d8148804701440038109035e0dac08182e705961aa450486970242008c13481ef264909a62fa8625091210020f7c393130a24c40028d8304f609d450388cf013225ac918807b13c201cc31b804f1e05008e23382ad035e001411b824f24c2093413880791c1e026c4a78257119e274421982df0f1e142c011840703dd08ee16d81af06f5048602881af000e04241b58269130a048411d82db06f70dec7e342db835e08fc121915e847700142a9412192620144003810906d606bc08182e7059609a44c283590d5228240d686dd0b4a270437986fb08c2282c502899d0ade0cac33b859d02420b6c11d45a5802e119c504874d126206740d682f7069e0c0c17c820b12d635bc4ce82db0b4a044c12b80c50eb2233c3b8867a8b4b267450485fb000e00140d683430682282c347814b0cee358c8114269835e09a41264553817a02621bdc2411fc109a606281af000a093c1378e0f0065099e1998bf684771d2c0ce81af0e26226c453923b189e060c12b80790476099a090c11d02420c4419b891084cf044c6d7898480a3099c1348a0d06ba0dec62880510bf6001c2fc86dd15760424081898505ce0d4438189c10606082c0c0896b0f7e16444598a070c8a1cd216bc98f0d32262a147c9cb0d32271a134c37b051e099c62880510bf6001c0d785f9035a1b7455d810902060b9c1a882cb0e060d241c3838b045a154c2d282d705de09a44c942d78b4a0674145826912f6258412c83270dee057476288b305ae1efc4a28c37264a009c46346f792f6228432289bd27162712134c749033a0c0c0c087bd24761efc3b8881711661cd437b826912b64c9401680270c32005c4be88c1131219741318477044202d237bc20b0c9219144b3938b12dd16962d289ca8aa71bdc38a86990aa6272a38ac9c70416262a343c68705260a548324687969a40aa225c9a70d32268a1bdc051051e112c1bd8007020604241738351035e0b2c1c3838b0d0e17e42fd870b09aa06b411686f7000e040c2fd8005035a1d4488b91b7043a4844253936506361c547af4751800e040c2fd8005035a087c11091151e6a4844253936506361c5652980c10bd11bde4ba869912e11a1e2fc85fb0e06135400381ad0a46348425385e1a36e180488a45c58d321a744db4475943e1a7c4da437b80a217ec00381af0bf206b455d810902060b9c1a882cb0e160e1c1c5837b222211d48d0822d043e256a23ac1af22b209048d1444b80a2001c0d781ad15760424081898505ce0d4416589c1070e0e2c105822d12d510ee0038dc502050c7e28f83ae851f001c14781088617) (ReplayFast.packedGroup 6 0x67c41e8343013a044c23e82750066046a0cfc5f9000a35ac2bc853f08f6243446689f3137a26b44f88999033e098c3a7812306b115e64b7895f11fe258445f895d12da1d3c135834b033e048c395453f800a01bc0038153035a2cb41e88b1f0a7e14e47bc8553843e3cea29fc9e31386283c31b8bd68927008c1b88007000a02e437886f302c6054c0828bef0bf617d41ba86bb01ae17940d78433013a09341378a3d02350f46249804b07a1124e45c804f121511ce451821d043e3c6221dc8c50502231a0b1c37502c602e20f3c0af0d0a1c8a0b1c5f50bf61aec1a281e68173008c1b880b9023e2fbc0b180af087602ec0b7443b815e001421d807302dd10ee05781af000a11ec04e824d08370e4c9a141638046047c0578754823f17ec2fc8133087502e62fa8471000a06b405c81e5023e058c1178bff00e1058e23885f5017207940b1847d0c450f4602988ca865f079459541b5a5be106a0b1c6dd004611c42fa80b9023e001403a8d870bf206b42088163079e122c2a981b5117223fc486891919e2013c1978b1f087e16920dac5f9000a10442a98075035a014c2e885f9000a10442a9805300ea06b41e88cf1163e18fc7bf8f3d087a06d46c643d18bf20014208855300ea1b7445f896f12ce0f4431986fb1eea0dfe1f8896c80a7291c02988be82c711c42fa8d490171047e0f285f5018f120c31140b98bf2001408f86fb1ad617d42fd83750d76035c238869700460dc46c386dd018e11ec2418487017202745f7811d0632095c0b1806f066309d459541638bea361c23381ad045e14b4203819f06621d2c2be816312d6259c4b1859f25dd058e0d68cf10096058c58f4331835a08bc1bf89f682c7012c6bf87b10f661dc445280b10cae10fc31a89f2818f001c2fd84ab01ae17d46c38467000a06b43da8075018e058c46589e513c227a448589e30d921d3c31a8a470b2e33c47bc84cd1a81058e06b800500ea031c2fc8d6b000e17ec25585f51b0e14fc0b1825500f2025c19888ff1232098c96f804f065e11ca198ca47092625bc4b9826b0c660cc42394493835e098c96f832d1efe3d3c23982411319058e06b800500ea031c2fc8d6b035a123c30e894b11fa24f44a883f1148e2c7a063c3710bea361c2eb848b0902058c2498b15004e031a29fc1ad11a6235c45c88d1117e18cc0298b1f0d5e14e47bc411f8bea17ec1ba86bb08e2008c1b88d87015e06bc00285f90dba1c2408f848b08fa120c60a80710aa60f4445e82670af10f460d6822f0a7e23fc4868cf125be013c1e8453f835a08bc523853f0ba325cc4fb8cf125be0f4229fc1ad045e06bc29f8079049e2fbc08e86af12ce01fc4ad4553835a0014038822f119627944ee89e912161b2431a8a4719e20f4658f843d1efd047e2fd85f90e1211c42fa8d870046001436e811f08f6120403883d100f2025c2a985d1137625fc10586c88ba306b40028071045e15e42e888ff2696246402785a48ba306b41178a470a7e25cc4e492df17ae2cb229fc1ad045e291c96783310b4a25bc4b0853f0c662f5a2d2c26325be11ca2bcc1ad045e2304463820b117d154e011811f0bea361c2fd85f90e12061c1e8453f92de23fc52387cc8a5722fc01088e087a32fbc2ad8254823f17d42fd83750d76035c238869700460dc42eb811f090e058c58a834712a6253c4a4894b128e23f43a7859f259e067c9774347835e06b413d80270411058e2fa8d87035a02fc05e80bb264a08bc249411f8bea361c01183710172001404e8bef023a008c00285f51b0e0dc41ba8471017202745f792110bf61aec06b85e508ce02bc0d6852b002e14fc089831d0d9601842648347023e08bc02281630f5e1ec440a87710aa6233c46688c909fe0f422a9c0b504d609744c4416382c635fc454411f9172243448a890100fe047a29fc205006514b60d688ff192633c205cc1af049a093c41e826f0172124a295c5f50bf60dd435d80d700460dc42f285d7000a027408d8b1486ff06b4505897306fe2762283c0d70bea0e4c992862288e30dd401183710bea17942eb85fb000a11fc2468461013a197c16184710d762c540c0811a88e31aa40798470858717ec2fa82c2892706b44a7893d12960dfc4a34471891a1224018932504d111860d78273049910ee0988708883725bc3198972880f06b446788bf119a23241bfc3b519e10dee2fa83e30c3d0dd62eb8c8d00450d661a5872a862f0acc6e042df83d60e0216dc1af000a06b413782091b16092a133c26f049901f603e892100fe22ea0f7c483082101f6040807d118106062468b86823f191c1c04051800a026424080a080470b6c2fa81ef1b0e1794233802300a202bc2fd8007035e17e436e810902060dac17382cb0d52047c25582df0e120604133874b0d1e0c5c4998a11133e06742d185010d7a222c42a8575099227ea18bc5e508ce15bc18b83750a0213f41ac4375833a15bc2cb874b015e2134249931706b21af4264899a86b302bc26489fe862f24dc491850106561af433b888285bf0dac2fa86dd0de6491c9188005000e05542fc8d6b08ce09c405082df091a12242c88073062e24cc4f889d311a2278c4b683b500fa013c77f4317800a02841ba8317126e24ac494892d11761d342b681a325dd0c5e1ac83170e9a271c23881251ab10b7e1ba8005000e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35c01885d1028a26544c889031186005c169804b193602d20a2c0d7023a00c419681451212012c46441458b6e02bc28a8149042a014c23d8485064e0b6423385d10dfe14340a280210096124c3e68caf121a245415982b70d4e211c48d4145864e047445c88d3119a03643a787f10876051446885710b324c540b2432d864e0b6401881af035a0d6437f837b004a008445e88b90412036412b832c86f706b42498e3d052638ea1acc32705b206bc4d5890911920364131832d998e1fc478782b3113d0c5e38a80310eea06bc3d787b3062e1d5413e839105d608c4196835913ae23ac4d589091192265402580d90fe20dec78743598eea1c543d787b3062e00c43aa82eb04fa0e44118832d06b223d446a89170f62268c131878886b31dd438a80310dba04743d787b3062e1d5416682eb04fa0e44118832d0dfe17443a6850b083e1fe445b871311ca098c1ac88e9028a23c436388f90a7e1e1c33b88f68ff306bc0d680211172230c06c87f106f63c3c10e90268fe306b4788821d20510dee15b837a8dff239c46289051322036437f441f8f9a124c285874d0ba2107c45b88db08ee02d23e6c1af035a3a5410e8e3e892706b474b821d1c81107e15b841e865b00c40d6897112c6124c4ae88e10a5639a4736829510a10c5e01885d1035a25544a1894711be22f447e874d05c2008423b80b5045e24f205ac1af065a098c02580b51c7e0c5c72047b38e2a17d465547b1835a235448b804b045e25c23d7c71518051e3e4b3896f0c8625d238ac023015e16dc2898b5a834b06b411781af1e0a11d40d28f508c7f18fc38a89028f1b0fb40a4478791ee2fe446d4777835e0db4126477581fe008a228c5f508a20f222f3c5e702911d6634391a5100244423aac5f520f9005e00b802500422504461827b26491d464d689790c9226da397c4b50c491cae2fa922c8e27236c470804b116d1aa634887228ba3068c0d088b68a5b1bdc08240b9868a047a011c0b9015e17440a480230a5a03cc2f3452d817202bc2e8814907ce001c0118713020a06bc296837105961aa42fa861f017234f400380230e2604140d7852d06e20b2c35486588e2717d405c80af0ba2052438986cf263d1c5631f8f6711c91c4e01180b9015e17440a4852d0dee179e2fa8007020a179c291922c8def06bc71c4699815e195e5f481488ba3008c2fd85f90b6216f432b870106c60ce40c583108a5b02e401180af0bf606bc2fa83890732035c29682e70d761a642e88521029216ec2de818f154a11c412586af0d93198464846af835e464c5d392028ba314b417885d08d3314b41c880b9004602bc94086570232052233dccad117a331446f465f835a42248e38293229918d647988e10c6a23da32cc5f50c49195e2fd85f90b6216f4385463f904e243c477452d8a5a035c1cc80b90cc210022e8c5f501ae18922e2c5190c4914b600382e502090f464378690817334e405c419f835a380205cc0b902e7122c6f640b987a2120c05c819f01ae17d400281730a5a01bc2bc85a58c4617ec2fc877704ea1c0c1a181128af306b4979452d890611ec05c85d7004602bc002857d0a5a02740cc8387268514b601185f50a5905ce1e88483004617d40b9852d84ce188a0b9c0230bea361c05c83d108f6120c2bc81ad045e101c2eb80af000a02742d2804b0a5a15f40b9838703311696648897512d625bc4b3896312b616841358c9900fe20b22bcc1ad045e2cac1338c911ede15e423ac1ad0c7d0f4601180b9033e035c2f285fb035a17d436e84750d7e1b6c2e2822f0ba2014c1e885a50c7f3cfc10f8f7e8b4b06b42fa8d87045e014c1e88cf10bf61afc23385a5192211f431f86571436281c46989d513ca26cc5f889150e9216840d184ff19f215ec65046578c6e27ac322897e8c7f06bc7c18f4f1ebe0adc66b45a5835e00142fc81ad049e0dd403c8411163e10f446689f313ba18dc9ee43d18bea17ec35f897512d625bc4af869f1f121694321837512cd014e1e8805312c9174605785fb0bf215f40b9871b066e1c0a2e2c5d7000a06b42fa807300e20d042be822d071609d413681990c4611f404e4597896a188a2bec5fb0bf204cc098870a88eb11d4247819f0bea1874802447580460da42fa8d870bae11d412a8b35033111d6011819f01ae0da4079847d006217e40d782cb017202bc2fd81ad0bea061c5b1862304120e4c4554375835e17120f7c47d090200cc1ba88de833f02e401185f50bf61ad42be847508e2067c0f785d10b2e3242319c1eb043a322a2e8c47d1805171604b824e8b4b25d44b7864512b507be2cb84d103dd165e133840083df001404e81ee88eb06bc1b48d1683df17d46c381af000a17e480791ef232608fc4c28981076a10fc4be81ef240511c62388475141115f62fa85fb01721ad4011800708020f0408244718b8a283434d89ae87830da46404267835e0db4133437b85c20f021bac47b199a32ea05cc37501721aa4238837a8a7f001c002853e8af332644b1453f8de21bcc0a9449391fe257406c88e080a70f4402988fe833f17d40b1c48b0c3d02e61ba80230bca17ec00380050bea1aec06b80b90de21bcc0b1815317de04140cf80bd0235067e0118371000e001405c86f10de6058c0a9810517de17ec25581ad0bea0dd435d82ef01ae11c42f286dd0926) (q (ReplayFast.packedGroup 6 0x25e42d38355033a0c840d781ad06063e8c7d08cf503060abc10b932684fb06bc18182411f4502d64bd8241035e06b436a4027804e02d40028017014204f40d6820b9f6e08ec4ad821f1fbd02d605f8027016a001400b80a1027a09f418b837312ce082c4c04373a5860dcc49a8a1712de26cc4c4819d0b4e0d5416a832104b236e21b9c1ad0c8e25e4140806112ed0c5e4e2897b0c8e26f213ec1ad1f5e3f048068add200d02d600280170142008c0d680d715aa324405a4027817e047c00b8023015e17d403e830b004e09f406b8ad506e6188c13d811284fb17d40578023017e047c00b807d0616187a013c3930bea02bc01180bf023e005c03e830b000e300c13e8623004e0402185c5130916052208fc0230bf617e42d58e2a817f001400b80a1027a008c2fa80bf062e047c1858c9106ca0f4c1888393066e01d421d8c5d0c3d10ee0028075014206b403e80531dfa3c1c77c8f0315ba3bda185c005014206b4185807524e201f40298f070c063be208fc317017e005c09e80230baa16d40b2833906220e2408f84f50db5047e6488751015e17ec2fa86b7146a0014050807524e201f4029811e862f02bc18b93b902c90c5e05f8023015e0c5c5ee8148862f1214648836507a648c205fc317017e001400b80a10046107c03e8487087605941cb443b815e4ee21a1c977133202044914317875a02fe09e801706860e4c19c8337017e0c5a1a1c023002e04f4188838b0685107e0d680b486f7180c80643438a26001405084cb015e001c2fc9343062e105c241881b074e05243f18a8b068601f40668363805204021a1cfaf1ff234548014317800a028403a8c5d00fa014c782413d804602bc2fd85f9162204f40358067062e144c245834286b324944d6808112f10d0e0a485ab0b6a1ed4385433197da08ec4c04317962204f403583ac827b008c09e85130a2a17d428b80310c4a144c28a85f5096a187c1c8853085bf180c8ec427984823ed20ccc2411fa504f6011813d0b2217d40578199055206b41a1862304ea08b20ccc13d0686164400b80af035e00140d6809b049e01f40cc8c911f823f447f08579045a33dc1cc8275046a0b2c80782b7118a26cc16f8942833304f42c880230bea16d40cc82790c3d06660578023027a16d40a483430b220fb40cc80230b6a12d420082798af20f4a0ccc1ad073208b20b9c15d0e6224dc34d8924827b2c440578005035a05940a4813d090a29349d4413d815e05940a480230bea15e409e80bf2462035c1e985a4827b2c440b28579004600140d68071068208b413a813d07a6100209ec5fb0bf21c0409e8702817f008c28980be82cb008c2fd85f90b5632a2061c359180502fe01180af0bf617e4241881b1952052203ec07d125a233403d89808173249c463807b12f502d680686031f81005e00b80b9004602d405785b702e602fa05ac0b9016a49e400b80230b6e02bc00283170292121c0618075026606645f783870b09030e01185b70172030c2bc81988187005c13c85f5004616dc05783170292122c1e480c3016a1dd42fd855909f206240b286f106861adc06b811282cb008c18b85b70bea005c05781490916123443281650c3d0c5e5ee802284f302bc011801709021c4205fc1490a2e0c5a05ac0b9017e005c1b8802301ea09e42db80af0662319c13f886d040e02d2198c0bf002e0dc401185b7015e17d464683d309c6058c0a440bf8bf209e401185b7015e17ec38580bf0292005c246848b0bea0cc418c80d70c3d0cc6246848b0bea09ec31143178196032413d886c817f008c28985b7017d09e605c80230b6e17ec2fc819917de0d8c38540b9804616dc05c81458a2602fe2f283968173005c01185b7015e0524245848d017e02f418b40b5800e001408983190172054a00bc02301ea008c2db85fb0bf206b400b8279016a0bbc56c81450e0509e638a8031002e17d471290f8823f06bc77d8efd056e3c2200bc017004602bc2fd811f068a09e42be833102ca1aa2198c017023e0d1405787230046005c2db811f145e0d1438a80af0d0a05d40028331246201ca198c5f50b22187a13cc017153e047e00b8715023e008c05785fb0bf205bc51a870914f20eb200bc7150062008c2db80af000a06b42fa801700e201bc1948279090a08b40a483910a2a1cba194c33106510d6606b8596865b17ec0d6868d00c10b6623f8485082109f60d781ad0bea0b6200bc27d002e1c54194c031062f06bc0d685f518060b6606b939884fb1c5401185b7015e09f42888149090a0eb213ec715075d005e00b8715004616dc05780050bea0e2c0cc82d904fa09cc04e847f0292145431242d9802e0e4c94080230b6e0e2c38a80af0bf617e460183d30e061c8c34283ae856700c42fa90f883cf180473a40178e2a00c43ba81af035a047418b80d7016a005c47388b711b62394167832905660854131804b06f632b446f8619041209bc479839311c61d3c1a9889f03e218fc0f386348567005c0d6822f11c1005e38a8317016a008c3ba80170566219416c86cb01ae00c42fa832d0b22165a196c031035a258c4ae852b15390b66011851501ae04743ba81ad1a421424117895f12ba23fc4b482d30652150a159c02302cb16dc0a2c37107a502d601180d70b6e06b417782a110ca0e1c1e940178b6e02bc28a814908ce) (ReplayFast.packedGroup 6 0x5c01184cb015e001c0d780050bf20524028823b02c6216c3f185250ab609940cc8263048218047e74263a00e400c1318fae84cb001c002885b0476008c26581af048602d411f8e1b215e4624131c49b26b22c5a05ac243035e06b405a4163815e0524011826304ca005c0bc8237015e0524028813d0046001416783cf0616120c03e807303320b640b1864712ce32dc02789dc85b3401c7fc879f03490b3e011802704ca17d41e48653075e4e941298a68859b066413cc601200d099600b8179015e052409e802304ca09e4166861b07590b3611b8051015e24d44b78e350bea27cc0408199193a0b3213cc23700a217d45db84850906121c4f9896f079201f4166819884cb009c05781490046001c00285f90bea216c3f18265090a20641674265815e00142fc8e35082105e60138023015e001c00285f904f205e442d87e30a9e052413282d91311099605781490ca60c644c082a9089a099218cc653015e052400285f90bea10cc20882cf89060f24132c25309f105e600b8279124204f44ad80230dba0b3c2eb85950b6616d44c0898f06ba34f44c48c9104ca11b40bc42cf827a09e44ad8017015e17d40a48051059e122c243848d090225fc4c48981079218dc16fc2df0632479422291d48633111c21f91fa862f4514898843d22490b7e0d682cd1f7d0b3e028895b035a17d454d8bb70906260403e83c9059a3f047dd843d1f710b36166821f1fd50b3610f82b3944e401a13cc1e5004e04f400b8023099602bc2fd81af000a17e40d685f5049e09bc05f824d070e0e241b783612556047c38581491c1e114405e809b08664e2c12f8b9b1032187c0398d2105de05d4029827914763d547a782471e9509f618183fc84f306b467886ad1e25098e1549340844b089433e8675134509669a081488467001c2fd8046844b19fc33e4207802e008c00380050b56081a0b9c1650672047a07bc47f1805009e01180af0bea009c31680f705ca05cc11281650292144c312422581ee0e442e04217933219244bb420795ca047a0b9c0f7004e0b94011862d04d103de0118027182218b405781af02e60e2c16584f501ee138c27781490992081c1d8420b8bca0b1c27c417382e602bc2fc85fb004e044c1af8ade833f16a40c24173804e008c3168017015e17ec00381af000a17e41c382cb09ea03dc27184ef0292067c19c83450e16052c2af820702e5067e0d78027070e0b2c01184f5015e138c0a484ef01ee18b42fd85f90e021c0c186855f033e081e24384830565067e0d780270596008c27a80af09c6052407b862d000a17e40b9c41105521204159404b835e023c1274027815e008c01382a900960eb20b1c1af0486090477d40bf835e06b413788ed041102d611f910880f7247c03d88be8097008c01380af055211ec6e14027802e02bc2fd85f9004e09c41c387232555009e09e8017000a06b40508027023a02d405f817312b624844c08979118206741aa85a708de098c0c187bd24761dc4058804b1202067c0b18977064e0b3c3fe8d231a0e0a5467d419f800e04020b9c0b5002e0014050817282c70cf40cf40bf816a009c5528005002e028401180af000e17d405f814b023e0c2c1e4833102c605ce0b9819882c702bc18581ad12f225ec1408977067a389415140bf802e009c05a811d000e0c3405f82cd01ae081c0b1819f020105ce3018172840f02fc06b8005002e028405a81ad040e3f0c0cc86791315081e05f80d7016a009c0028017014204f4105895b124226044bc82071316328c19385a70e9a0bc43b688e2841708ec14a817282c7001400b80a1027a25dc4cc8923132225744d18199033a0d542d382590e9a4bc491d821b0ff902fe05a8027023a001400b80a1027a06bc520831904f609fc05f816302e6066414a89a11332264493b8940833306bc0d682791f8105ce0d781992019058e4ad8921130225e44bb893f131206741aa85a7059e0c9c62b923b030502fe0d68fb70476328c4bb40b5804e2a9400280170142008c05785f500fa02d419883c9061605949dc811e816b005c1ac81ad016a0a040b140b5802e0d6403e8027000a028409e80b5124226044bd83550416081c0b980bf059a0b3c5208342840f04f44ad825704c2099418c893f1312081c633420b802e26044bd807d154a008c05781ad0bea111c222820b02ca0c2c1e482df2241082e00b807d000a02840d686f31922319c11980610d0e0d0a0b9c95b035a0c9c0b1c061068502fe00b89210b4e067401180af0dba3b144c785b516961bcc37d86a7061626344c3898b12fa1d2c2b7846b0a16201a05ac01706b201f40138aa5027a008c05781af035a17d436e824306a602d405f892d123e09640b1891d039e0b446da9177221210fc221821b22da3b141e4893b0b6a0c2a0b1c13d002e247c03e80230dba09ec18c82cd01ae0bc4175893711ba0d0c3a681a10a1e0c9c3fe822526064c5c0b9893b16961bcc34b86bd127102fe00b835900fa009c00280a1027a17d40408967017e082c18c80d70802081c0b180cc8417090c03e81af035a09ec6ca894b0686073c0d99108817f005c00385f518ce09fc18c80d7040e0d8c31240b5817e249a013c017004e02d4593807c817f02044de40b5800a005c050813d035a082c05f8005002e028409e841f016a09f44ad89211302))) (q (ReplayFast.packedGroup 6 0x107a307c3c9111e13cc67f45d1853e044a2e0c6650e361a3a2d4c3af26f60eb22d2c4b516de42ec29b8afe85e709d41794599838e072410a828b1ba5165e26a8b1c8b23217428c81488b0b132c1e5457d886608dc3e04579888e2f9c6254571801a15be26a84b30e0d156615b8b608a631354054452ba4b238a42658afc8a1f07ac96d450d8a2e1dca285c93f001101ae0358c7e88db00f405041d985ca076203bc23f00ed01be0378071042a29c2224c44504864aca202c41d078705640088ac6823f000c214929d1852047c3cc8b810786307c1ea845508a62dec0a4411f8e5a17c42028dc8804b17c40018449004a30a421493fd0a863102012c1650a1e009428584ad0a1a12cc29583eb000611241d8842707ce052430283cf0be214c4752800d1b1a11b42198fc5032a047a298c00309aa02a42988d791c7914c60088a7a8a573cdc29891290c0a18441f58e1322563a64145870524d64f24888450d8a1a18143049027205240cc91990368a1700941e7850f02ca142c81586050abe40da285c50f0a1a059428585310c0a14ac2ac450b804a0f3c287850b0abf1354929450b8a1e17c400186051e8600443b48d8d1072367a236cf43229e004402bc4471b190096287850d02ca0ebc25680570abe009479b85310c0a449c895902b002231f415b9110804b15bc28586050c123d0c886914f08da00440ac92a7048a111c3c98d8d01ce1f2c0e9810b03ca009401a8ea48a17135410c850b088e3cfa2b7c56f0c0a40da2b7c4d50432111c819455f9f723be43028fc509aa142c7c64057875e12b428681650abe015c302852b075e12b42af80570c0a143c00184490a1a17c42b8856f1e7e48cc7a1456f895a000c00887690ec220e43c98ddf093249fc2928297082a15bc8a945718a1e0ebc256850d0be215c42bc84330432135481b457980061054292849910721fbc18182888ae30adc81b456f88ae21ba02bc50f0a1a059429883af095a0eb420b8003089218143048f33220e44346ef88330bfe1dec885886f204e115c0ca801102b2015c04d455f8a1e05942acc6052222447426a90290a163cd2287c50f1615150e001929d18524ff42a0c85d0a3214fe22b81488a1f143c0698609220914c630491008a57449c919912a8a1f143428780d3246644f2287c60501a64502286cafb0be2059400180d1212a1814304909d2142424426a80a9255e29dc15b922e89bb12f426e84a48a1700443834509912e1ba2278c00f00263902272c015209d12d624991bd0a7a46aa249c5390a7646d2237c42916690cd619a814e88db00443b0446b96461fac5194451987e2c1a226c2ad1519110e3128d4d0c3d10ee6a1861e883f15040a444098d960c8435d836b081110062dd816883b309bc0ec820887b70b2408443d38c1e0e766af83db1bf10dfe2688c9c8277068409d42bd85a60af2192c32510090cc612a833083df11fc0f743738c0a382a044c03b01110d8e068861486c3175c3584225895a0892105c5d704150d66022879e833f0d740cf43278b5238da190c66316c50c663368d888623146c69042df81a22af216cc35719f10b3e2d69296859b034c1ce42b18a323412141c609170909962de8c8c84af1b2c331868d067e1e72129c6bb0b6a1ada115c0d1020505e618182828057122c0158cc282cb181c6ff4163875a181470682530d96175c6a1415d8a2a05220a0c60120d904fe09f8682823f000c7078cfc818f121c06740b18c023e5a013c2931f81008e2ff9134802f008c00b80270a2a17ec28886910d1a1c6c28981ad1c4a0a8203dc3030456084a00bc07b018e34d403d8265016201e400b80af0292047c09e8aa900f904f60d782b0818f01ec13280b100f2058c0138017015e06bc2fa84850292059408f80c718ce0ac403e40c7a6d60fac167407b84ca02c403c807b02c604f400b8023015e06bc36e80c7029216d4127893f124226044c48c91131e327c236814102b9031e13285d7018d02c60b18023015e17d40bc80b082e717d466e40b180f604f400b8023000a02c406385b5023e05cc050818386c209c20b9c1af035a093c4ad8c911f82087c80340c780f6058c09e8017015e17d40a480c7000a17d40b98e0f0c4505ce2fc8005082206bc2fa824f12b626044bf89890c6e327416f40b1815e02c469c8148816301ec09e8017004600140d685d70b2a16d408f8173267a19844ad8921014226044c7838b04ae09fc1ae83111182047423781830f7a1dc40588045040d0ac61b08796840f49b410e821f1e0501ee0028017046e0994050807b02c604f401180af0bf2066415881490b5616d40b281730fc60b341038c911ff2401c10f896706fe2592103c17302ca0014330838b149a4cbc10342cd804e001400b8237014217ec0d682d9074e0b346488b210732185c150869085b317d41d782cf8d0a1892158c1630bea2a6c24280c684cb058c01180af0bea05e615485b30db101ee1218079027a008c05781af000a17e411f807b0b6616ac3f1917704c6462427884e50d5e0ac470d407b847e02d4121813d002e02bc0d781492312087c48f807b010212044b34163827a005c01180af000a17e42fa8179046e058c2eb85b30b5616d405087e31a7a3244166807d04f6033401583c904c702d40d7823f231245dc8b6821f087e259a0b1c179046e) (q (ReplayFast.packedGroup 6 0x22222b4c4c5130a12d43d785fb0bea1ad416b83092185139600b834b01b216b400385fb015e158425383f904be05249b2851b009717d431280bf009600c2262c0af069616ac2fd80170ac2001c26044b58696005c05785fb000e16bc2b084b50983127402344b5869602bc00b85af0ac203642fd8007000a17e4253822308220eb41fcc0050bf211f42c84223802e17d41a580af0ac2001c2fd84a70afe1c542ed80d9035a0fe415884c10fa212d43cc8bdb045e088c64c44c1802e17d41a580070bf6129c2bf8715035a12f403080f91c4512d600b81ad0fa21e645ed822f1c410f964c08985076a25f21a5c01701260f944e185db01b217e40028413082a1ebc057837f12da17bc50986e1069628521f2c01701261ebc06c82bb0bf200142098415035a0f9425a8237168e272c36f89c90bde25842609093043e42f2260c1af035a14ec09a911522b61f6491a81b703a512d61f280d905761ebc00b8093035e25ec25a853b22b609048dc44b587ca005c049897b035e429412090be87cb03642fc8005082610543d780af0bb61b94371837f07ca0d2e51485b906950f9600b8a210bde25d21bfc017043e1e621a5c34b01b217e40028415002e17ec2fa873f17d22c4a1a5c5f9015e001406c8415055216cc6b58396857717ec00380050bf228ac255410f802e02bc2d6856281b3036400b80af0bf6001c0878a4f0b660aa42b184a904b3144412c410f802e024c2b287af021e20044e187b5053318043cc410f802e159404990b9021e12d44e1410f8f5e0c2485c40d9802e02bc0d683e501b2444c3fc85630baa1f3206cc3e509ca1ebc00b8093015e17d4260856510021ed44e189f101b228141e68715087e0ed44e983e307ce05240878933032a1c647d2410f800e05dc2f6410d815e0ebc1d8851319fd03663d78801015e0a642b4810d133e043c06c891326860e4c1c88341264a25b40d9895081b3005c04981af01b223c407a8d970b120bc485281eb12a1043e4cf85fb13f61a4434980dd01c617ac54f88da821b005c04989c30f5e02bc0d6810d075e0ec44fd8513090605242da8a150dc2284c54f82ef1226164c06d88f0821b19c400b80af0bea13146cc8689181e23c45088a13021e04343708a150c5e16d44d8814906960dfc5f286970d8a1fdc15d44c187ca1ebc00b80af0bf6001c0d680470976130c03087cd0f6a13042b447cd802e02bc00385630b6216ac2f640f98bb61ebc18487fd01f1176e00b887a89cb1ebc00b8093015e001c0d68e831d7a1c6418485650ac616ac92c8a9d0bb50f963d78017012613943e687f9100620041f289c2900314dc29e90ba87cb0f9427287cd0ff2200c3d780170126200438c89f1100617d485d935b0996357c85b83b507d6274a400c01710090a662b487af002e06b403082991002267c402c5370a7a2992401c7af002e02bc00381ad1c5215a403084c190020a644cf86e30e3a269214cc5690f5e005c04982990e321302400c7af002e024c4e189930a7a1ff614c90c08ff31ebc00b8093000e06b485c8309138612d4714904f00c21fe48d847cd87ca13943d78017012602bc00381ad0aca158c2d885ab12ae496403087f10f9a42e4827885923611fe614c89928fe306b4030801701261c543ac89928f9b1ebc00b80930f9a0c243f5c60321811f360d68061000a26f44c9843f1102128c05044e5802e024c0578007035a21ec3da85650ac616ac92c80610fd50f9600b8093000e06b41f284e50aca16ac92c80610f9a21ec3f5d11b132617fc42247cd802a1ef630190568f6b1ebc00b8093035a424c38c911289cb1ebc00b8093035a13942b480150e32424a2b4c7af002e024c38c901889cb06b4272911287cb005c05785fb000e158c2b480471c5212ac25d86ff07ca0eb424284ef1c3915a605780170ac61ebc04987b5217212d42b447b5835a1ed4849801520311ed63d7801701261c623d9c43d172505a62fd800726ca137c0b481028f6318048e247af802e471400b81ad0c02447a3ccc7990f3f0c1418190f08f33471418490bc8f2f105c25683f525b24d4a3c9d28514c2132c2198b8e8f13087495f426d83160522126c26d1b4209323c3c4c5253913de27b81088eeb00ec44e477381aa347ca004771860e0a1a1d4c3e3075114fe227853e8edb090c1208fca8eab0904674474f81a613a40ca85e88a67123404e43c58ba6175426442c5897e385c29982c5149e0f122f6c5ed02111cc606985e88acf161c66c431b8636159a045c08b266d1cbe1568dce8e5b12ec20f47238bde1c8419f81ca8e2b1c54181830923511c5685b830521a50cee569833b04611c4e0ac92628e23130c33384a48e130234018470197d21b1a37fc5111b39154e2a98f79043a44ea2a9c2210aa51bee13a8ca48de70aa4614411f823e1f522c1c5830d191bc636a81488db3130c95186d519fe0eba36ac4bf1ab50f561ea83ae8cab4eec5a5933081df18a4602865501dd1b1e30383d908751af6928905e8d6305d40a746af8cfe12fc9378cb307591ab691b92a311224e92354c0170c0e4ce233fc4271c6510362d585b3081919e601f8e028ceb08dc1414581980a16045df40ef88aa03bc21183c709c20522329c3e5075918de3368149063613a42554635861214ec34a461b8022004c0058e688c2b18047bc441f8a92) (ReplayFast.packedGroup 6 0x5c04981af12f608fc12190ae85630b6c0258017012606bc7d98fa3060a0ac44bd40b985b6005c04981af17be0fe44bd80b91f460ac61208fae81732f7c00b809307f225ec03f80b9047e12040b4808105610fe603f82db07f2005c03f834b009616cc003830510f63ecc08482ad18e606fc687445d860a08fc7d944078096248463d898e8697012c00b81af16b10b6e1a5807f05b60fe626882b08697005c03f80af05b617ec003834b26ca0fc60a4847d05760b3e16783ac86970b6c05780db04d10b6e025830300fe005c04980af000a17e42d685bb0b12241c16d8413085205ba16dc0170126012c181807f0b5a270c04085b90b6617ec2fa816905b61c6429d8ff5033634243eb91f885b701fc0408169000e005c049804b060616ec2d689c30b6604241568d091ffe14e47d542b1815e17d40a4845d0a2e14841e542699b8a052211dc5ad0475036e00b80af000a17e42eb85611ad502062fd8007171501fe025807f0606020403f8017009606bc182887b1f6642d411f89811b5e48ac0258017035a0a8481282931331020603f801701b61c54040804b06060c147d9843f21bd036e06d85f509e60f3206dc07f00960c0c025807f002e020406d83051f66437c222825e81b7005c040807f009606bc06d826902d20c141588fb284d302bc00b80810ac6036c4f8807f009617ec00381af095212ac1348fb3216a0ac611f824f130109a600b8007000a1b9437189f913ee18bc6078a570502266206dc07f0606012a040c07f01b6012c00285f9035a104420a808104d208ec212822f12ce0c0c5964269810217e4002841500fe012c00b81af0bea15242d785b10b5627e449683cd13de1c545ef898104be1d54119c4d518f502062fc8005082a104403f80db002e17ec0d785f50102143411d83cd0b5e16c438a838505ce2f7c12f8c910446185c35a82cb07162c82111c57f0c920f92040c5f9000a104403f8017035e17d4212848509060f2438a824f010206b4117807f12b6097c2238206810306b4117807f04be111c323820712dd01fe06d8017012600142fc81ad137a088c208841517be25ec11980810476109403f84e48103005c04980db137a088c00285f9082210545ef897b046627042fa83cd000e15242d785b1139622849a380811fda400c26a8b748477005c05785fb000e15849b2814880ff08542fa83cd000a17e420881ad084a121c241807f080d08ce0d6850d084a121c11788c712c201fe03f820684472f7c11980af002e158c2d782230aca001c002809305624d1c4de897b114202040cc860324b24032119c007000a005c04982b1268e26f406d80af138608cc28b823b0b6a0524134897b01021cfc35382db07e248c44dd42db835e1db47fc42698b6a005c915874106de1a9c16d82688477005c0498007000a0ac411d93468623005c04989c3009617ec00381af0e6a1cdc36f8697056e1a6c4e48bf3138e0c44254423b97be08ea119c1af049e005c04980070bf612ac0b4897b048208ca158c017012612544e180db05622fbc4e589bd0bf617d407a80f3079a270435f89a90b9e1a7c1fc834b1b9a48521fccfb1087e43721a5c7190a7647e2158c5fb000e03d425540db802e024c00381af000a036c1a583f917be0ac44de934712f6228424a89c3253208ce00b8093047e08ca24ac017015e16c42b142b181b60ac21fcc017000e2fbc08183b58c5e04021a5c0db002e001c0bb81030202088c3178bdf04760ac612f804b002e06bc181830521be42d47d98241088a260212fc04b002e0c0c18290f68477005c04989bd12f6228404082339f5e3fe438c90108447005c0578dda82d3005c2b2804b012606bc5f989c306062d6206dc017015e001c00285f9082a036c2b08a4b0b62040a07ccc9100fa397a06dc5f9000a105420885490cfe17e400284150a9205a206ccaed1359013606d89068097012c11d804b046e0d2c06c8017015e17ec00382330ac2088c29f9365035a13141a580af002e012c11b82330ac20364111853f000e17ec25384bd00c20fe41678093000a097c384808d0eea05bc02689bb13724d8c4638993092a241a026c0af098a0d2c00b804b046e08cc2b080d9044614fc167877502de06b400385fb094e12f403080f917b6265c481804d1185097e262828c8447131400385fb069602bc00b804b046e08cc2b084a701b217e44308093000a104404e82230562121c4dc89bd138205241da84bd0fe108ce0028e3081bb26fc06e89928097005c1a5804b015e16ac2b0849d0465012e00b8093096a25ec1a580d9015e17ec003804b0b2216b412f856126ea05222c8c017012612d406c80050bf210440d68429045e25842b48c27222d15a610f821d1ebd139611789608097005c04984b512f60d2c02585af1449012e00b8093096a27044bd834b01b21ebc05785fb000e17d435a828f218604d43ec923509ca16b412f856102922bac9b2804a89cb06bc8b181ad223a270400285f90bea10441e689bd234e0ed40e989b903d634a476344b5898a13942b484b48aff28341da89da8ad30d2c00280d90bf2104411185b104e20d9c1c244b5802e139400280d90bf2104425a85db0f5e06b44c785690dc226342f782ef12b606f44bb44e5898a12d41a587af002e02bc2fd80070b5a158425384e5131e1b844c685690d0a)))) (q (q (ReplayFast.packedGroup 6 0x90412f4051802a36f2026c04d0bea0484002807f013a0284057813b02d2052402885fb009e1ad426d80070782041408c83468243001403f804d013a09fc01780a1032602bc09d81690292014402580170bea144c28884e301fe193c12f87510c4a0a0404c82eb02260cfc1964099842e269a026c09900fe04ec0b48051009a17d405781490242005c2fd85f51626001c08286f707321982026c07f015e04ec0b4804c834300bc02583030695026603f813b00a205a400280a101320684057804c8343005c2fd85f503422c4c39f41a18bea17ec35a80af0292001c1c281450712040c290819f868e18920b4c05100fe04ec00b80af0bf6001c00285f50baa022c050809905a62c4c1c281450712040c1a386250052344a028c07f00a2065403f86990277001423f853282231b3c2964051805e097c03f8017015e17ec003800501420144219861702161b04169853f10e2293c0b4871501b60ebc256821909aa0904203410b800e145429181028167383c0a4408b832a01fa026c2a9072d00be03f8007009a00bc04580bf0211022e00b8093011602cc39f89cb009a2704085828f0d3e035c37b89a8821705dc045801701661cfc0178093137a01fc02581ad0326042c87a9225229e4b5430187a724420ac4096853b2425042e4e588a10c8611844e240b380fe0654026802f01660e1205cc1bf0382374a045c02f009a01fc2fd80050bea022c05986bf0b7a1cf413880a0816701fc0ca80be81171a5c00b8093005e26f4026807f00f217ec00380050bea013c4e586bf0d6a02fc1b480f326c602cc045926108c2231c0d089448167005c049807f005e013c4e5804d138226f42cf8079015e00144bd809d11420d6c39b88b1105e0e0c4dc848b0a3e0522027c017000a1d0c5129272805f013403f8017015e17ec2fa802f009e1afc5a385b917560dc402880b90291013e017804d000e013c2dd8108809f005c049804d138200bc4d4811113961a7c2d08749021602cc03f8079015e32d44dc84ff027614fc0a4810f033e119c240847f08f6270c4bd88c7138a26ec02781a304d615b49b3413b809a001c2918104822316e439f410b802e0d241ab8bab139502ce00b8093005e271c05988e9009a27044d4869d05aa140403f804b015e001c0848097011a25ec46381a30222067c12e810b0a7e04ec4c9419f809a005c04985fb000e043c527816906fe270a09dc51d0b2504460d781ad221a09048a7410b8e9a0a541488bd881670134003810b020900be00b8093009a270403f804b000e06bc00281ad0222025c046836912f6231c5d580f304ba272c9b1874906b602cc1658c8101ae0b8c4a2802f138e0a3c4c9801f06f20a4475240b3802e024c02689c1000a001c08880f326c6140c03f809712f60da45d589cb06b6168404688c704ba16ec03c80af0bf617d434b8b13196a26e423b802101661e1409d930310821ccc26b84910a5215844e14111855a005c049804d138201fc03c804b015e17ec00380050bea4d1c2d181111756272c1ae819f0f7e22cc0a2869716261cdc08185230a7e293c58c8168828b001c0d792bc8223005c049804d1382001c00293470b4601fc03c85fb0bea0d241c3838906d60d9c0c289cb12f6014404c923b0f7e22cc088810304760d1c25589c3028a14842918624828b01fc00b80af0a7e21c40b485cf06fe090426a92ad21c614f48fb411193961d244e085a3033a005c05785fb035a17d434b8b130e6e19144e2861906422514151871f04b6264c4359286817f0014050836704e1013600b8093017e16d44e585b70b6601344bd82710716175c4de81110c8619844e24111802e024c026897b017e16cc2db827106ce26a41c485b51396001c002934706ba16ac2ea85f9015e1f8c2ca807f00f20c4445987bf033d02fe00b8093009a25ec03f80af0bea05140a48111091a122c05e80bf0c45044600b8093022226f4026897b144a272c03f8079000e001404d88c70326099c07a8461128a4d8c0d0c9c5003e190c1c04111815e05140a48017012601344bd8a25139601fc03c8007000a120423f847b06ea231c4e29347009e1ae43c2923b033d013e4dd81af035a013c1268960809b01fc03c8017012602bc00380050bf208dc0d0862f01fe272c050805101324d1c16982a90b6613ec28b85110a2a4d8c4df89c705c20b6c1c38af109be067c22d85610f76104c3cd9289009a044216dc515015e0aa42fa84e3190218920d0c23700fe005c04981a111d2145c07a82d3815e001405080510b6605220d0c017012626a41a9823700fe012c05785fb000e06b42fa810b03420b4c0808cd303262f4c4e58749028a052416d82dd0ac60adc0e789c3128a166c1bf84ef0d6e4adc12082390e6e22d4627831d04360bcc4b0437f802e0dfc12092250a7a43d21bfc24124050b7600b8093139608dc03f80af035e0b6c2b189c32532228432289bd08fe271216dc0050bf219e4227848701390ac62fd80071501036e02580170606299205cc5fb0bea1b3c35d407f817201fc00380db00fe02bc1548a9681b7100408140b9817201fc2dd80af09a209a205ccbdf01720b6c03f804b002e02bc2fd800705620fe41a5845d1242036c9b2808107e1036e02582fd002e21ec1f780050bf2036c11d841306fe261c4ad859d0bde263442482dc87f3) (q (ReplayFast.packedGroup 6 0x17d4045811901fe17ec00b8369005a062c04087430d690206057802d0232062c0a4808b01fe061c02980170bea193c1e086f717be012c17185c50bf61a3c0178007000a020404b808f0cbe252c4ac86490a15022e08c8053005e00b400b80af0bf6001c0d780050bf206b40c58187020a052428884e309c21a34327806117be025c059813302621054198812101ba022c0888305233209049114121802e06bc823908f1f36156484640b3835a17ec3468061012e18fc0594067835a0d04033935e823300b400b8007000a043c0a68155066e0c4c1af8100821f0a3451187f4821b0c148b040dd81ba23a2085c2931531033e2d5884e819300bc01680c9019e11b2029c10b067e005c087810d0232014c05785fb07a21c7208cc5bd0b5e0462086c121028604ec2db810c827704ec090802d015e062c2f341438276048401680af000e054c0c58de9020904ee090810f00a600b4057814305ca04ec0c581490a3219620a9c5b7145d050e2fd81af0bea0b2c07f86b48277005c05785fb07220b8c348871e8243005c0028007005a043c09085cb0295048600b8142823300b400b8007000a05340aa8345062504464c7898b0d3625e2087c0af002e0e1c39040f7805a062c00b8007035e001407b410b815e005c39040f786260b2c0aa85ab0211036e01781af0686036c1498ca3047e411206dc017035a44cc05a912722a22c3c89e4027804e3e62061c02f005a00142fc8df680a702bc00b80530e4101fe017802d000a063c04d405380a600b40578007000a0d1419c814b02a616c43764053802e02bc38e402f802e02bc061810b00a613440a4871d005e001c0d785150d9a1b5a029c0530186042c03f80db005e035c01680af000e06b411780f70186001423d870e80a7014c061810b00fe036c01780d7005a02bc00380f782921454088822a80a7030c03f80db005e035c219802d002e001c0d7847f08f612049a2803100a6013c1978b991e9e07bc07b9325045604041c586ab1901030e061807f01b602bc08785b3005e14540a48481006211fc28340c380fe036c057810f0b6600bc28a8149090200c423d847f000a17d40ba80c300e5043e03f80db005e035c01680af000e00142fc822b020a062c09986f7021e35ac698410f80fe036c01682df0bea0f2c12a407f805e02bc154807f1969036e54b802f0a4602bc9a0814900ff01fc06d8337021700b40038005031616b40a640f782ee061c52e8f0281b700b400b8007031601fc084835f0625025e1128097133502ce0d78a591f3608fc823402f81662a5c01785d50bca02cc01685f50796036c16f846281b700bc059872a805f17d405980af005a036c0c5802e81b702cc05780db009601fc07b814881b702cc05785f501b601fc01740db816602bc2fa80db0b6600ba081c38b07260c4a06dc0170bf6001c2fa810916260d42059c02d015e17ec00385f5055211f41f386c102921ad40c5829b00fd027600b83330625025e112867d0cee27fa047c5f50bf61ad434880970116023c16b8984812f17d42fd86b50d22270414788e901ba4232047c1af011e458411f8fe2811f005c0d6830503724552045c017239a0c149134081933a264c4cd89770896269c4d28225069a15d4192407f805a001c00285ad0b760552027c1b5247900864be88e300422302026c21d27a9012e00b838907220c4a017d241029100b6026807f005a025c2198237034200bc00b80af000e012c1e782a90212040c1568521173a21c438a404b80fe0134016808f0866027411b81a1005e005c57887150096132c51d81e503d600cc045404b809601fc026802d012e005c5a380af0bf6001c2fa810902062aec35a8523029249840b9404b80fe00b40268097000e17d42d9810906ce49842308622805b01fc0278195017e00bc00b802d009e165404e804d046e068403f80790096001c00285f9032a042426584f50b6a13a42d580db1496020405982b703ae24944db89b10f961f241a781850dca049441b926b0f72437c24b82852612149c2828295052612e2059c1a1005e012c00b8be31b4d02060d0802f0096005c49489db13a626ac3728125056e43f2016c09d034200b40f583eb011500b6027804d00fe00140d68081005a07640ca883a805b0204026826f005a334c027402d85e200b2040c0b3009e0134017825f04e211842de80808167252c027804d034200bc03f8079009606b41c3838906ce065c1b7825f128624740408281056e0abc6bb89410f76185c151931712aa19c4361409d8bb600ba045c02f0096005c1818e10809f013403f80af000a17d4027827308c21ddc1c48367013612340a4810b0116189418583848117001c04e404f809a013c1388389000a01fc04d80bf000e022c04ec3470201022e03f80af000a17d43108623021602ca027c07f009e00bc12f804d0096005c1b6883d0f1e0c0c1828b488103254c4ac864312950136017807f000a013404080a10116097c0278c9081030274017808101b601fc0258017021e022c2d985b908b224844c2898f04661c52087c02f002e21ec04e8081015e00142fc8561021e2234209842917b5043e00b802f0866097c0258303060a437c9708798813b00bc04e81a08103005c05785fb000e0204087801700fe02bc29f82bb15d60b3a087c10f149e12a41548258813b) (ReplayFast.packedGroup 6 0x14c212826280a7008405a81af049e069410e80a5117d012e013802f000a17e4208848f07ba098a010c1af049e009c01680211182120c05293450349007e0d7802f005a01b41278029004e175c00b81ad009619ec00f8483268a081c03e81890e86324423a821d014a02d4460404b8052009c46c81af005e00b4036824f0096062400380f8809706bc12780270bae00bc00b81ad0e86324472f8eb31d423b0c7798305047e25ec651809d12ed007e47088bf003e24f2003c029005a005c00383b5045500a601380530906012c2438033005e0014014809b0bca17d4057860f0bae00b400b8007035a0ebc211842d045e2f342ae849d274a042403084b700fa03fc103888112b9014e0258653004d012e0148027005a001c002804b084610b40298bcc809700a401385e5005e00b400380050bf2104402981550096046a029c02700a6175c00b80af0bf6001c260855c80a7001c01480270bca17b2014c0270bca00a402983990235014e2fa80f5005a062407980270bae005c2fd80530e861afa029c02d0312061c0d7824b005206b443e802f0bea03d41e680f3004e005c327805300ce3f547e88fd71f921c9c64889f90912088a033c02d030e03cc07a8029035e06b443e81890496005c327805300ce0202029c05300ce023c11f898f199e25e2047c1ad1de210ac8a74067805e17d41e68027000a17e4648875104861224242898f130226141f28411088a1a7c8ed4053805e17d41e68027000a17e40298c910ea21224242841106620adc7f8824107c9014e0d68e5f201e3f047f081eb056e250a014c02f0bea03d41e6802d031203cc0c380270bf606bc01486bf00a6092c033847103020fb4648862303ca02040478fed1fc20adc06c408f805e17d41e681ad011e449c8318b312345023e017823f07c9020600b81af035a457c8229109232a01fe00a829300d30c1454c4067805e009c0338c91090a2f1a033c017035e06b48459193244a403c8e4914f002a2d12029c027018a081451e4029804e175c00b8742804f00b4057800700d2014c03f80270212045c1364027805e02040148bdf011e0e2c3648005000e01a4079802d011e0d7c0a582e700fe06b41c382a1005e00a40408bdf0bea014c1e680af022e052406183310b7e1534013807d00ce0d1c06d4027805200bc2fa8053079a2f7c057807f00d2045c0a480c301fe0cc415681ad004e06ac7cc408f8bea014c2fd8081035e01a417382cb0d6a00bc057807f022e052401680f30b7e153404786cb0789023e9b5807e811709e47e0408180d20b9c03f802d015e001c002811701e605242d78155029a02cc0b8407f80fe014c03482c3023617d403485230a4245f203fc053000e01a401680af00fe14840a4818b0bd901fe2fa8069015e01fc1c58393073203dc0a4852322f901fe03481af035a21f42f5865880a700a42fa802f00a60f2405780690a2e05242da85ab0b6e005c003802d000a055455780c300fe01f407f80b30cc2324413c407f815e01a428b8149005216ac2db8007005a00140aa80530096053405980cd01960d1c2c74053815e01a428b81490b5616dc00b8007005a00140aa8aaf016600a40178053161201f2029c0af00d2145c0a485ab0b6e001c016800502aa012c08d8029015e01a428b814909e616ac2db8017000e00b40028155155e030c07f807f1a5e001c01680af00d2145c0a485b7000a16ac0aa804b029a0cdc5fb802f0b6a005c557802900a617ec34982f51102025c04c900c80ff02bc03485171c0900a6034802f005a005c0578007000a00a428b81490b6e16ac2368aaf02a900a6034802d015e001c04085210292063c03f80290bd90206034802f005a02bc00380050102022c2918149031e055423685af157600bc2fd85f5017e1afa045c08100d200bc01680af0bf6001c00285f501161aec35a82e71876061c3e0806d0b5e052c51b814902d6045c064408b805e00b4002808f01160634050408b811e0d9c045408f80d2022c17386f70289022e32d802c810301a401680af0102063c1344081805e17d4040804b00d200140cf809a810301a4057852302620522034c0af0102043c03481310cad01a60d681af0102035c045810f0166082430e8031005a02bc0038005011e145408880cb029216dc0a68069178d023e04580810c3a0204016828d075e023c0c5886e8167005c081408b810202bc04581490d9e001c04080af0116052428a810f01ae0d44082408b821e020406b8119021e0204017802d002e02bc06e808b08da2abc088822a8117020406e808b006a043c059802f024204f4633867b00fa1b2c73041219656022e08780b3010200bc00b80af035e147c0a483eb0c2e04c409086cb01ba093c045833706260e2c1b280cd192201f4806408b8102035c0878a410166022c047863e826300bc016818f030611b2090c0af0102147c0a4810f01ae04661a88cd2821f001c0168005021e0554057826d17d20202087c081015e043c2d88656822316ac0ae40ff805e06b47e081991f763ee421e898081bb062c01640b3810219c404780b3010202bc18f8ce2816719c404080d7005a02bc316822b0dee062c698408f81ae02bc003851b011e05242648ced0db5023e01680af0a3605242a684c88117005c0d781ad20ae39e48239035001e423c5a28f9a8103))) (q (ReplayFast.packedGroup 6 0x47c0da81d901b6017c29a82371d2630d421e8e8c81b7036c07c41d9a1a61c542e38adb0fbe1f7441b8ce126a633cc86741b5836a017c74441b581b643a208fc09f023e06b604c8535046e428c84c9095212630d421e909c813f026429a8237059219a404f8d57035a017c74584651d1906b600786010eca43ac433843d14c629b4328409fa12a426c232909c813314d41648b410bb213dc2dd93a6802f026404e80172142430c87e80db00be3a4200bc09d0132005c04f805f0c06430487d8e8f01b70c140da409fa1464324849805f03b239fa00bc09901b60274049804b0412027c2488565057e017c3388601044a43c429b8305002e2ff40e081ac802f0a846b7833d067e2e7c5808c4d043a005a112c491218a3a0c40090b7001e02be26a935a813f082404e809901b6027c02f8205015d027e87490d301a649649d2902509960f3c04f420981b60264025909521460824111c0f52139082684c8afb150d036e025809901b60824300879321e1085e20b83aa84130e7404c809d2126428c73f90c903b306b4006901481b7026404e81d9041207bc06d4209a13207be276928483b34e841ce909921d202be53290bb036a3a2204cc04b03b2059405780b30412005404c8601076e432a0ecc04b03b208140f780f301650826123901e840b034c54341ef81e642820ecd0e7048e43820dac00f035906be18281ad9886192c1fe41ab9b9e106414141a594c64e6c5c9406d89de01b20d1c82307ed030600a8764813b027406041a18cc6041498f87390dde21bc346418f848225320c6c66b09ba1b3437a411f8c0242f204ec04b013a063c079818f031a1804865811f21d5063e84e909b04824b84219843d031d067e21e810325410666120843d031206ec51d4193a19a406c00a8188831f298484a403587d600d20c6cdb707b2025a0c4c75b14b6061691a81b725b5060e41a935283031da4564411f887a090406287d9252a06fc3ad4005800a047a0bec005182d05d60028dd482e700140be4171800a32f20b5c00526d905a6002937882bb00146d64155800a1ca20a9c00516d9052e0028c0a828b00149aa4143800a4e1209ec005191d04ee00293388267001460e4131800a4e1a087c005249500260028008820b00142fe4103848210f4062c7b70c99027604e80c1817e424204ec09d015f02bc850409d818a0304087804b026602740818104821300547854103820613546ab4103821214dc30081b902064dac25684790fda4f2485e41039d0604c494593c8813b431486982b709aa040c749936b095a027481241339b6e0f6409981091d06399c14993c90fda20dc2c28bc28267040c74941319d0a13545e14121882e2f1a08cd36b0f2e2f1a08bc4d526e1044607a9020821f030407980dd09864dac0848e831cce0adc00a8314821307ac082c601203e2cc485e410383d64314598902481ff180474540f98c0243c2060c0c50182428a07bcceb184249249cb40f5887a117a06cc5ff21350316062805180a202be30090ee80a3031402580d9015e03d45e384170c0243ac865901f087a014207ac6011d1643ac86581eb087a090426a8a3a815f36dc05740f38c06354a057c601203e3a2c875801503d602ba06cc0d901bb180487040db8c06439206cc04b059a032a06bc4cb24bd032e3018601219643b487584c3087a09049b58ac11d1649640f58b2e81930f541c740c5a14202cc02540c3837248a2060d093056e43246238241213902f612080bc817f180485640bd83ae10f444c87c6816b091c85640b3848e426a04cc24721d5012e533805d0095013e30686b704a6289429a404b809e02645338203009502667438099203a003485490d9015f1f9496d409983ca435c04c804b8096181453381c7046a1b2c6f08624813317fc86d4035806a045c2d44097800a181433186cb183a38b4312838905ca0bac12986b718c605f43a1404b812e026402590a921ba42e40478db7218d02761498c688133425c04b804b21ba4dac6db84ad218e377c41c8769002a407204bd0dd012e299a047cdb1011d025e743809721b60594863901d0ae2012a04bd0b92152012c04b81e5249e1f2c408808f02ca431a04bd0a90096072414593c90fce48fc04790c707b203ec3038e2e811f28fc954939c81170adc5cb4081800a2ba2036c0050c1a19ac069874705924b1c03686be80fb001460d406d8b5e4f1437c85fc80cf095c029c2a10f39012e025804fa1b617fc86b404b800a435491b8ae6805f00143ea402d87d21e32014c23f1779009e26192a3075e105c1e7875c8043147428c8030803f19b421884c3097618a45148d0c802f35fc57a82aa800f0c1493e4005804e34e40148007003e001401785f9004e121c20885f5091606bc0d686230c3e079413d80d7041202f4060824f19222c440d28017200e3f041ac8ff8802f005c0d7824f034a02bc0d68021009e0bbc2e5871d0d0a18fc0408789206500860d781ad228a1e248c4401f8052009c00f83e30651007e01781af005a01b41278007192200a400f8021035e093c00b81ad0bea012c018861f1cbe3acc7618ef301ae08fc1828209016625ea025c3e3004d001e01385d7002e1d0c1b88006804306bc017802d00da093c6488021035a022a010c02f035e00b4036824f192200a401385e5015e17d4010804b0c1e) (q (ReplayFast.packedGroup 6 0x1da403b875b18fa086c1aa886903d21dfc6c981f10109020e079813d02f6020c791826d010605ec079803f01de18a43b480a909aa08ea079c0ef02f6020c31480f31df23c8c11f8aa508663cd40af82ce81e703cc146c041029503ce0bd808301e609b6008901481e7020c0bd8fa1047e03ca11dc15d214103ce3b287df177a426a077c17b010603cc0778223827a4252079c17b04462a9459a847b01e609b479b40f382f603cc3148fb91f7e17fc3548fc281e705ec1118291047e1d943ef8bbd01e64492111c17b01063e8484a8f23212608ec84e8c7d056e088c850426d88a61c0433f423b801636dc73f417b82f604f411d817b01063544314815d007e004c3b4860101521354877423b82f6020c0778d5682f705ec11d82cd154a10cc141862902ba09b411f815f05190b3611d80831dee0426084823f0eca1f7c59d8f2a8477004c3b287df043a08ec94a827884cf004c10e823b0eca1f7c94a8fae82f7020c0bd80f3010605ec126826701e633c45498efe84cf03cc11d819882f70594794825d1f4d03ce59a8aa508a60f5c213847b0ab618a4934884b075e17cc43780f31a19029611f87808107124416681d90922020c166803f004218a405282d302f600fc314800905aa00441338f4285ab18a4133903685a71244041802106061d943ef8b23228a08441108f3e859f05747a142678cd20492052c02109220b3413380ef0149099e04180210eca329c3ef8b2304cd0b36131819a85974dcc7df42b1801a40da0cdc2b10042066c77c80111f190aee22385791b8e29720cdc08303360ac401082ab05750b0e314807c85773d0c00890368563020c01087650fbe2c8c7e08ddd01050a460528db70535099e1338669229d099e314808104cd020e0418021222e008414886650bfe446a148c0210c520a42151cf3f002240ca14dc61b1c7a00347864291824a05aa133c15d2255020e1318083004218a488a8f3502ba44741358769002240a2092c0252729020e01081250106099a092c0a51b6e186c79a40a59e6e00448154083804218a43ad87610efe30ac88886a91b6e3edc79a90292232446c74b823f16f22c1c05281250105099e7de8f3b047e1d943ef8bbd2275076631481d8805b00ec314802d082210542a787d0805b00ec22b853f0fa21512010c0210c520764010803b0c520474016417b8a621fbc9d5402d88524ff4268817b0a8a1dd4016820f8742106c066402d8c5210a40bd854f00761514016413b802a3c7a076c601241900c60bb81068043099c01080ed027600fc314815d041e00543b280310fda3d749d58f7c841f3c5c0188291001e38ea076c13b04ce008401f862902ba03b400a87690eca14c43f68f65060631ba076c03f1e3e3c6c29882410ed611cc10740218276099c0108013007e18a40ae803100261d943ef80bd194e2c5c906405985263112018c80b05350086133813b00261d943ef821d252a18a401f87690a621d7c3bd87c302ba008401882a303d6070c14991c880630ac482c4021807e2f1c9b583eb02d6105c213805901460084018853f01da026a151c15d05450ac63fd90890266422a155c62902b90a8e10e92951de10a8600a8f10853715543368673003e4da2147c6012435099e314828f02ba099c77e8f09056e2ea478142678c520a3c009815d04cd0a563008fde852319b45e3801f26d50a3e314815d04ba0a0c0cd828d8c023e0a141c6011ebd09ce336801f8846161c2aa82730006007a13fc4e90d5d09ee300907684e715547148b8904de1bfa138c447048a2e32137c5b51a1909b63008f0284d720e44098269a73a4aa46ef42678eca1f7c1338ca703123f82133cfe51646403a014cf890052485a131c6290411097e00786011c91088e30581528277088c09d86290c0e2944104413b844604ec0078015002636dc71d413b8446097c528862902760624131900d0ff63f82131c629027608fc301888d1f0d097e303822281df18a45df854f0b02115460280ef07ae0f1a12ec0130475096e11f8b3a84b310a433c8542805b00b4614424b8c0618048f342238446092c126c0130465092e0c481b48477087454942338c023db2091c12300b508ae14992e4836f2a4c0db8076844b076410442238c06180404491e6841330a421493fd054e05ea0edcfd901963aea0ecc03b18524a749fe84d10a8106d630091e4835b18048d041998c023faa0c9c6012001061630091de823f1ab43884111875e224425240f38e8a0e1c1b28a5e81b7180c8f640cf881a1aba065c1eb266a334205ec601236d02d60098b928167034c087409d81a618da028c0170c0e1814304804b0196014406d809d216642bc85390ab01ea42d204ec6070c0a027487e90f521a2439c29b843d04820fdc92d81851039027630380b3016a43dc871853709aa076c04e40b58332135487480bd056e42ea059c6070325014602580170c0a182402880b52165014602580170c0a014405940cb8096005c06586090c0a181c08880d301e617cc26193a51c5249641f186110b06033a088d0912146428484a909d017a0adc84940cb8c12181405980bf0c0a181c0598491019502ce05990a081b7428c85090990446425204fc61d0b51013e331804e813b4094088901a809f1b2c02740998636139c36c4017802e0274025853500da08dc04c809f035a) (ReplayFast.packedGroup 6 0x2ada0c7c5390f7a00543018b93087a471a0a5c10302ca351a081c0db0042052c0c78103002a2a1482c90550a7218140cf41038eb6073c5c18a730c0a040a0e7c769104a214c092841723920eb430281cd8d960f3c1f18a7b099606820c7c165209a0054172414b81b600840a584d5031e00549b8418f97822a120a5c02102ca036c6b4904d048e09fc00a81ce81b70b5406d8021003e052c0b9c0d100a1052e12d82d30311036e06d8021003e05060698c5e81b7007c16a826d0cca07340a580db0282181409986cb012e0f3c1f181a1099649941de83a7101e3854681926b051605cca0682848283007c76f818f2405036e00f82d504da036c14981408297007c01082d504da4dac25682a1014a000c00f9073002a0c8c0a580508543036c15b8ddf052620c48379235245d09b60b28180846b00f400441d384da378411a41c3906e377a064c1eb001e1d943e187cb0fbe1fb40e981d5038606f414082108043008409e80c8839f3b040f587650f964b6c8df41c3893e070a091c21d0eca48a43e1888d039e070a064c0c9002a004c1508021024619b402384c3021e0bae3018f1c82470054009810f1e2d032600f80510042048c06482eb0a960c8c17342eb8eca1f7c1758323235d0bae1208b23111a07a2064c123003e032401081b50482043c67793c2830318048ea412385e20a8400f805100420bac5e3810f082e1da43b28001104a1f7c3bc82f303020fd40918f7a85e73dcc8d5821d1505048e10e812304210bc600f805100420a8417882eb85e61d943ef82ea85e71d943e587df25b62c8c0f58ebe85e336dc5e3810f082e3dac10e919f15061f7c3be86bc85d746e458b92088543007c02882a105a60baa177c60123d10bae150801f05c70c8c02842a1803e014401082a1002607a413f810f09e10a8600f805105c61da441282a1024a0b9e30091be85cb06248d142e3803e0144150853903122e4c66f91a2854306248d741e9821e3d6a052c3eb02c5008600f802100a2034405240b180260a82052c0a503d2005405841f18c0239720f4c291014b07a40db80a5003e07c43ad860105c61814081900685c71d943e580c305c62f1c20b8181201d07a60db81991b6e1d943e581e885c7398c0f592db201d0b863f28dba85bb130c92a40a5803e008402880a5002a004c0a18f1085af180416b40a5803e0b741d98bed052a180405291be85bb0a5416a82dd1b6e01dc0f586011d810b7e0f2807685bb46849e691a285af180c8e042d5803e099a167c605059d0b165ca8326854f105c952936880b31804830402180b2034c01041db8c0242020b0c43d0302321c6c64125887a332206dc1612791032e00a814080b304940ed800f01b6032c02c802083b7036c0658021023a007c0928059002a0a9c72840598a9601643a384c306f501668078f9900b23f820d2cffb0bfe3fda092c01f019607c206dc021003e032c06d80c903d6003c3b287cb25b63fb206dc0cb0042007c06d80c91cb1036e0658021003e03249b584c30105032e06d80cb001e005416a8021003e39c4301852b1cf1036e00f802105aa032c00a800f019239ba065c2d50042007c06581a5024a07ac03b40cb85aa008400f81db019603243b482c5104a19b416e84ef01b50b163ad923518ee0b5a065c0c91d96032c8eb41db8042007c0ed80c98c0e19b427583d90192130c25d80f7058a12149bb41db85aa076a16eced5019647ba0edc1db2345036e25592590a4a225406d40c38eb648d415b80c3249d0b6e265925885af0adc914829320c50b56010801f023a0a9e3368bc7074a1a2c004809d085a010a0d2c43f0349008601082a705a706fc0e092e4854f0a9c01080151f210b3e36583210f8a1ada166c30302424ac2154c00f02490a9e0108291837e06ec95f427f978e21dc9b541b3848e46820c9c5ff23d900860d981930042007c0d98c5f04f31da4139c813104a4ed2136c605154106ce01081b3003e07c43b48825199210f413c41b3803e008412e81b284cf18048d6425b8c0648020d9c7650fda1f7c12d8077235a2a0c18181b3050d097629c8b02818b111c12280c480430974010819284bb008412e421b8c02086a12ec23f04fa02f210dc6032415008610d80208477180430190088437007c0b2876509421f7c12d91d4804300840cc41f18c023fda010c01f0c0200847fb41e98c0239742879006824b180476c40838c063fba010cde314d5007e041801f1ae605540108024819f19b42aa8629000619cc0f48414803f0084041866d0aaa18a409284ab0952144400f80ce8213111c531408381060764084411187ce30a2084c2630107020c0108111021204f484c41098042020c31481091e76057481791410022329a0cdd13f0bfe44ea088c0210106066c146909882130084041911481e700448174021804211bc010855b154a2cd4079844f08ae18a4213867f07ce05741d7886f0a36110c2f98d0d04ca1d141c383650d610086079803f0c520424010808301b904262aa866d0ce610546b584570ace0442079c263010604245528b350ab603cc0c980830212156c5528b3501e6097430a4109804204241338ef682130084133810883d309cc21383af055212920bdc66d0aaa034c25584a909be09fa079c0d50fe5020e04180ef8c520892054c2a7185102961208a93014a))))) (q (q (q (ReplayFast.packedGroup 6 0xa8c6eb80f100be044412f82cf20723a9c5d88769279e21fc4098237260e0ab41dc809722ad0ee626a93d1077d0b3e18283f082233a749f3811081e3017c6eb8f4504be0d6477c83b9012e0ecc15f80d101e1084e18282cf042505be6eb805f0986106c188929d012605bc12f822f077208841e3830315062b5c3ef8159176239a21e3d0a306c239fa1dccf451e4609f4167c761046e49ac544930682233cec8a18305158900b604a8025059e00b48a3913b07723cf401d8429253a044409890310992426c2a28be122950ee68a3805f1d3e002c5d887610fbe1fb46158373229618a40ae91491b5240c21b9c305263a084c1568237260d00b61678095004a017c1b9862902ba0ee4088802d04110ee62ff8f41227e3a8c8a983898016045a1b9c05f06e617fc214805f227e3a8c93284d5005e454c81a8af70a6a003411b827c859f025401282cf228e40c41c487ed00be355474f4389852e28cc143909b060a215c8a542cf812a0094304805f02aa0dcc01d842902220b3c36a8c29253a0f8c39686f107421a0c2d98313041e28e21b9c5ff1e824554751836184420c145d88a94859f10a46df83b9075a1b5494e86830a3214fa15cc30707a10a8e2f283e70da610ea078c187023617b4078845709f103c60c3836306c24e4408040d9860e14ec9484095a22e009404a84290bfe446c6eb92a3223e445420880978592013a04ad029222e08bc79a82210bfe446c6eb911f012e445497693cf10f208dc98382ad012a14d488e409589aa025204bc6dd1e6a40a4261841b0622024c864909302de056456b402581b200948849119228a007c8a883052066014c01d842917920444614929d1d424a8c1e784ad098e003489e855f24a62d148a784cb1f82198c18f83c680a73cfc15183f0804b036402990ff204e441c04b910f0c5205d40ae8089004a443479993cf07aa090c8828e271f69025e33886dd060a025c79984291792044494e92a31d2a131c882800d24ca0d6426584d51f6a44345bb853f063e1a0a04bc2b9220d014e06c801f00a6447c8a58241003e40e49e78f4508522f24614929d25463a9c1e783e3095a450c006886f07e6499413e91570996428c30286630d962c4c92e405381b20b3c1828241003e03c493d82ad056e452430286630d96029435b86bb04a6025c5e983e3070e0e24437805281e30364167830504820a342188429179230a494e92a3079e0f8c25684c701e249ec156837288630c141208431044232241fe80110c36029481b443184823c8c919827d1e86029412f42cfa22e090481482cf21924f3c1fe8f3517920d4a167c241083644549e78f3518524a741e783e3095a157c437911d08020b3c7db442b88524a74263875681b30f2c1e0842508560a3406c833c8857090481a9147051a427c9e7827d1e8200345e48ea2884b446c2ff911681b311ac06c42cf8cc6111c12283bb059e20343928862883703542ab8e288833452420ac5ff22a5104688e84d50e4e18d453b802e881300349b840f188120904206855f206e42840788ea4881b40bc84c8e9d01e300340784409a12244141ee910c880f0c24688440188ae49721fcc60507d62f1c05284430d9e16a21f9c55f22850fc63b2822115290fb62238a5487d3111c6c943e588661a0a1eec4d50e4e18d21eac4d507a90f5e008856e87ab00449b843d18a764ad21e6c53b015d0f2e8a283c98bfe45321e3c53f081d0f0696491068147028c9a243b7a6a60ed629b84ad27650eae07d84ad26ee105c3b48707104a132c1f984330b850e9610e93ae873b17cc5a94217899610cc3b48707104a085c1f941bb84862232061c1bb01850e5e300917e8727225422282431bf6312a1c7c00d205d0e3692692d4870b087c2a9810f20010e0e1208382805300a48074383856e4bec9e34381a26e48cc899437f8c0245d21bac61d06e90dee133911286f30c0c025437583922f2c36882a486e348142ff91fe86df033c5c4436d8bfe46b21b4c2ad27a90d9600a835f85262cfa1aec30316f10d6e8898fbb22720d661828b7886a30d4400680111c950d5e1ab800d002239021abce6d00163c421a9c26d1cda003c814426d802a09b21a8cf1b001639da14dcf0f001639aa12fc29b0c36097a1a7c23f04190d2e15b834b1a1d0d36630834b842a32521a4c23f060a08321a3c3471ca600547284347801e00347c643459d72002c7ab4343868239340088e7a8683002c0068f1e83770adc0dd81c1184a493a19fce95001a409a19ed0350bfe40c219cc2b719290cde7cd85ff1f2d0cce3e587df16cd0cc684085ff21110cbe6229313249d01de5498deb00ed0cb63b48445048a31f4434844c865318ac08243278fda1f7c1828cb8864b12ec357431f8c0a102218ec6630b91063625e818c81ef181c07b43158b1a1c8a189c5570ee50c4621383b08617183495c4021836200820cec19d1a150bd60ce8aaa85e7181c07b86c727160e6436d42f18c02463a172c601208508f6149823c85ab18048ae42a1871a0842136c00d1d2d096e29c830326ba301c5718ab0839f0b4c191418f843a4b9206dc811249a063a010c0db0042007c0e782d302e5073e06d8021003e0c8c0b940db8042034c06d80bc833f0fac704418f887a07cc64383ba8297034c8cf4103802a128206dc14b0206036c010818f0c06) (q (ReplayFast.packedGroup 6 0x19a07ec7270a7a03f20b7c76502dd066e18281aa82bf1cbc1818675188d050e0208b350ab62f32079c447048603c200ed30d0cb5006600c80d30032007454383ca804b0f8c37f4019803a44f40129133003203cc750827f14dd03ce8198a6f00a7003425040498a72002c3828bb110a61e943ef82a08033007489e9119004a44cc00c804904fe4272024c2351f8204c421f8f3f00be2f1c8848417047e36f4029804925ad006600e913d004a44cc00c909d0606050c79f85390606043c7e0843f180e30640798762828714e495a90328033007400c913c818b00348194019803a3a84012913302864424062813d1f8208fc08f805303fa02143e58018818b00740129133087e03120a1c1431e7e002c5d887df02be453c29a8237177a45120afc769102644cc2cb80c5827a3f0200ec01d018a12445858025003a444c814816100223cd40878fb70486119488b412989de4b1a092c60d0cd60b242778de481eb18ac03e40c5818a007401280f5222a017c0af8051024a14e440e8821104a48d43db87a50ed604a421e8d8121fe09045ea922f25b621cc94a925f0ca20bec17f82d104c24c1416c415f82623cd4814843d033503f618481a281eb031400e9029087a09b408f40c5804a0074889401b80360eea011c00d02c10076011801d004a034c07a80fd00a20c0c0af810f018a3e34813824307460aea062c0d3001248dc18181df048211ac62380c51f85077e0698009246e0f020afc0d3001248dc21e811f067a0044799846b1e8103f6012801d004603d4069843d076600240a28131246e0954127806102be10f407e819b8022047a0afc0611df22acc1218bba81fb3e348138243177607f43e587df245e0a0462540f581ea03f402f80510606034c21e811f068e090c2bc8ba5099605dc2f48a4281fb017c069814304be058207ac05f01a6043c0a28051087a097c5c98d8d0ec2152c29e83cf24d64e9481c8a3322a900b618287270345008e012801d004603d401640c5855a0aea016c025003a008c88180c51f763a6c016804b25ba0d72016ce9b1f76111c01640c581a600240a29237009644d4235902c805b4b741ac8da314c5008e01680d3004603147dd8009048603c479c803900960c0c6238579174a03ce1568dc681e3002c0fa40c581a6043c79c902d0016034c5d88a630fbe1fb4265821324b244e489a92111466012a011c0d3088e3eec0878f3900160514025830304fa2ec411b87ed05120ab4983401d818a0094897843d0046441400e80f102623cec21e80f3023d03c6120912f059a014200ec0c500464414012912f1d3a03c47de8241087a07f408f87cb0fbe219c9948c771896194400e8c7b155903c6120838f04fa03c2062c023018a057c21e802504fe0144098813d01fa376479e811f002240c20afc023018a03d60129103076644c407a8131027a3ce41178fbb04aa093c110827081eb44c402583810bfe029489a40c58046031401280f501fa37648838dd9087a090c61a914b1afa4d3c26581fd22921f2c433922f0ca20ab430286690fa503f67da8d011f7d03d621e813d023e0144181853917aa0cfa062c02522063a6c12080f51f76111c0af91370c0a031496e875a81eb04f40258303248a40b2029d2d30efe203440e93b4805b017c74d402380a6066c029802d004a008c012913107660c5c07a914901fa19a4306853505920784128873b0d7e132c9a740fda26203d407e91488047008c2328237048e14d420a401b80360212029c02500a644bc21e805f1d3a40bc0d0c00d023f36346438dbc80a700b433280250766014c898831701ea45243068535059203f40f08fbf04a2290c39d84ad03be1afa07ec535027a08dc84d83030a724aca07ad13109aa4d32029c05f0cca03f42f88053048e376421e80f5023e17c415f86cb02c6019c1f184ad0342077e2658218823f3f1475290371e86043c0068c1316fd03d620e861b1b79014e3328e9b00a63ce407a82a30d96058c1e783e30342132c93283bd085e0e9c40781490f3a49ac088c30f04a503d674d913709aa102481640539762002c3ef87ed10fe1da45de8813046e078c0ef82ad03f20a141dc828b226e318c38d82c0805b0094315805f005a066c01692e300a60ecc8988317186a03d411b831e80a7014c011843d152230d2029c66f01f900b608a802d00a644bc89d9141087a37646d28fbd01e304f40284053805a014c74d80f51d49014e0299137087a14dc1588b9280a70c1426a940301ea15e495b813d1f7500b689c914322ae3a9c21e84d514c6003481c4025804a00b488c914501e2014c8a886290aaa047c1e44053860a03c41e484c3253a014a078c3c91bae017c8a883051d42025479f8ea122a20b3c89e4095a7ce2b12016c025012a00b4078811086e700fc29f92d0863f14d48a4411180be375c8a5811109864a74818825f1e7a4a9c0b7c7df0425044602f8e9f1bae452c89d81111e7a2ec43ef87ed06e503c60168095004a182402f8dd7054605bc078803b253a30a426383e310de04448a18e9d205e00341ac8fbd0a7e1004341840d0b6208dc05041118852375c02f8111059e025c0988cbf07ba39fa167d29d095a10a46eb860924ca132c26a82cf0cc61b2c18f8b130d050b3e81b800d026230b48504111812e349493240f1804a0254016816f0c12) (ReplayFast.packedGroup 6 0x2168ce91b31a2246ba033c019224500b600c80c6802f059400b80851b7e005c016860d018e1a5c11a80510b9e1c54057806720d2413469d8d3725aa33943d3924d106e04ac0968b3d16be4d4c2bd85a708d213f4618406780ce46a414992e5043a024a057d05d01824672049c10f1ee100b600b802d010b417c89191e3233e0a4c18293af043a043c7b5403d8c0247aa016cdbf002e031c01e808520c6419c8268d3b1a6e41741748727060a14dc0d186950dd6180c2208437099e225c016930b0f4e01442bb812a810b00f46df8017018e08d402885cf00cf08bc060810f1eb100f600b9069018e46a4149810f00be3dc410e92e5007a434a00bcdbf00ce08d4042860d002e024c3068121015e41ac83c9051071a102a057c015015e14f40bf87b3237105fe00a81ae815f46ac149810f015e4b92033cdbf046a021400c860d002e057c03381cf02fe415421e8a91281505fe00a830903bd019e0bf904f25aa180c41b907100ce2f420bfc53b045e03040f4415f82be073c82d81cf002a07e48e5415fa36a41d4060c0c125a902166df8235010a0144049812104f601e400a87650fbe0e143ff4121a0fe00543b292d5237903f621e80fc815f08747b940939b7e08d484c92b722860c248178009006e4ad479d40859b7e08d400c80850126014429c81cf015e474482c822f021e3d92057c4d502423452049c04b02be124c8d991af080e46d2042c08500a2024c1a9817f03f24722049c10f04be0c8a042c04b05520c8c24980af236500f60c38dbf010a024c087803c849318049074245812e3e02117c21d0e25088e184809483c743848db8f791dc62ec496a41d7a1de3e0c842921f029b056410e853b24c504a67958f5f03ea3e12063c061224d019e2568066813700fc050809b018e103a049c1e30aba17541b1403d830e00f461d8df3029902162e985dd09f217b203dc10f1e6d018604981ef0032075c7dc807b010a440400f9121088a095412291112056093c094909501aa2a1c03087591775075e04981ef0032021488091112056051484a812983de11ac1029128810b017c042412581a604a2042c019012607bc144911100f619b40429101003e44840928fb918fa0adc89584ef0c0a0cb2092c09303de0064042910105124444120827d0445021600c809303de0a2474c911100f604940428fb8824b024c0f7801900f644940a89121048e44ac059809303de00648928e9922223cdc09280d5212a0c0c04a4125824a024a0a8ce270c5209640674093812636dc00c81512242075c7dc81d9a79a44920ebc01902a24484891809304fe088a0a8c093003201ec00f805f220102ae1ec80fb0b52146c36340a382a20ec2049c16500f60064888809300323a647dc8289010b02141ae9094810b1da43b2875b104a1f7c3bf9257042a090c04f9121088a0e7c0788085082e028c79b409f966a10a4678409380324444891828901264404120827d212a1d941fe87cb05ee075c61d82ad0a4a30f432d409380f608bc00c90952222448c03d8093006e0764890825b055a4494123912b0c1a0c2c67284cb01561b2c367809e81270c0c8158f37012644ac306912519e22b1497287df0d0e1df40ba84052241024e04991250bfe379a049c093224108be08e80191aca043c0c38261061a08bc18582c917460922117c019021e061c0a1822e84c3061c0a183e1072209841648dcb07b5098600c822fa24206768958093848e449203dc01900f6024c069822e8127006403d81ef222244b40ce909501260c1c0f7902b04c244049198b2322561f7c06981290f4e043c29292911e6d098618381aa833b006403d80d5033a08be0f78fb9225a44441828c4b0fba49ac1438a870d0d06760a2807a827317fc89240e3a5064492049c01900f607bc888912d051209b40a28093003207bc888912d016607bc84a830520563cdc678822f02b24b9456b8687157e4a8a03dc165027200648159111225a448c84a819d04c23ee429d8c8304861f7c3ee807b106e49ac24c80e30ee1098684a902b22462f84894826104fe4482130d123212a14ec815842b04c1067600c828902724254888819d06ba3ee20cec019027242548969111060e0a245a89101003244448159123027242541388019225a448417484b1095e12b45f0912900f214ec6c2862b04c2045401b912b0762096c6d28417056a10dc0ce87a884e30064815912d224604e484a853b04c20064888902b225a448c09c909517c244a429d8307253a12b404b8bd1225620cc4498b6a84c33cdc678871284af356c68182570e4104e600c827104c204e4098825e84c336dc888912d224614dc1828449027a3ee209cc165027100b6182802c827309c400c902b222244b41308019224644b417484b322520c1429b84ad1d32134c1ce81ae805b00b42be813884e30064138828d224240b46db800d1d350a26815800d1d3109c609e835b003209c4142ca610d6635b452283df05e509c6888912d04db0d647dc4261a2221f3c880425389860a9c95140c5818a3a82128c0d302d5009633580d5008e12ec01292c70a9a1bc410cc42d15350096273802514f9084e335807c83fb17dc2f887ed112e0a2444386ea83f70f9c30286cf088507e621e8c1283eb14ec1838d1083c716ac2ae85dd09f107860708bd083bf128c29a406783f6))) (q (ReplayFast.packedGroup 6 0x47ac83086011d9e003c1af805101aa2a1c125403d80be059404f8083007a05a40b7905f0c02180c737800f0a6e1d943b48b9326b61f7c41c882508724d4c1fa84fd0ae612e441f8829012610820b7c08302ca00f48344169a3ba3b2c0078139860a03163b292f70fda4b1201ec07f0079027e062809f02720556261929c8273017c0628165010600f409c90611cde0c1410f81a6827310a41d8803d030a12b414987ad1aae05a421483b1030a12b401e82930f5a05fa065c4290aae0c4c36a86f30d05031602f80c502ca0c140b681391c8503160b2803d01070314041911103de44541e9828522260f649428a6106a6085a062c08302ca06b2041c165010603147dc912703b24482062c1650332020c0b280c50196055406a91e120be005459991de82ab032c0288303036a312c5a787df0fba0a4c99a926b0c0205e43978ece819705fc18192d5266a06ac0aa8eca818b0594062809f150e0612062c05f018a020c0b280cb02aa014401c816f031b00540078e6e82df1d943af87df25a6207c1c981b482ab0c0c29c84490369032e765800f23ae2ccc8ea40c582ca18047b686010376479204fc1650495020e0b2809f01063ee204fc1650196098c79b805f1d32031404f9094818b3cdc18180952249027e59a809f0189032e0b281de818b105c66d40a980c2031204dc00327fa10a405484128107375c041404f802e0064027809b0c0618048e08027237d026e02780d70c1a005c10e815504ce006204cd1cb1ec20c240b6404f802e035c04d860d02aa075c06a80510032032c181860d02da0354335939506460054007804f0daa05bc8408e7715ba1d5c844842d0986063404c416f804e180c06d90830fbe2c5a027c015009e009c17540cb8c1a005c0aa80d500a2032c191406d84a201b209cc00f02dd01b60a2806c81af07a409c801703de067406b91a70366026a06bc017033a04e400c860105ae38a492c852501ae46fa0cec139002e026c0eb819d03de0bbc09c809b048e04e404d81d7033a0fbc00b81af00a24b543d38303021e07bc12581ef1c5241846608f6c833b005c0f7819c8137026c00b81ef043a44440f781ac843b08740d781390032026c30091bf045e017c760422f87de01442058825151e006210ec0190f62026e00b80d30c1204e41f780170c56026c0828667043a026c18286010602180c08783a51f01087630186012439038e00c91268137005c0f7809b0032038a0d7c145002d04e60d7801703de180c00c8138835f06bc10e9135045b18048fe421d802e034c6df41af835e07a60698016835f06bc0f4809b1bae099a0f4c09b1bae005c300805f0986043c15492551eea014410e8ab4835f026c6eb801703de0064890415f8d161bc204dc6090136005c0a9c6670651026e30480170cce041401f84c305464a7402f83110a7e054c207809b0e2216dc33f415387fe0ea420f401782ca005a09dc015001e39ca076c013027501ee301828e802f057c2f0815f00f6019c0c280ed002e18340a981e904f503b60d781cf002e03b40f48ad1048e2b2a0f4c0150c0247d40b0920882bf01ec0af81db03d218048d6805f1d82003c2508ab883d3005c0f1c6030c02375c8e0415f82be01ec01681cf02e5057e03d815f002e00b40efcdd70495057e00b802d0c52300412c8dd70c02180c90d8f8100be057a03dc07b00ce043c11a860100be078a03dc07b03b636fc1bd823500a206b4087856905ce14e421e8b9124b6180411b85352385076e00c911080f7075c6df8235002e01440ef81db00f614e4306830325aa33943d384cb025a05dc1ed407b8a724494181837d00f5077e0ed810f19e20674972829320c2091c83341db830244820ebcdbf003208d40e780508387153c1b941af802e375c10d415f87123bb200bc165002d0486030913c802f048400b8067017a180487080c120ed005e0b28016827f01848a8408595f20fd2026c28724861fb4256924d2765005e09f802d002e073c02684a100be0d4a026c3090a7601340428603012e46c200bc04d02e6005a0a6c60114e9042e00a810a827f01340168017000601e409f91f1235237d48ee8d7119ce0c0c96a825b0f4e493441b812d0256332424d84990b460d542bb843709fa0bd209fc04d005a005c0af81728253000c18487ff0f1604aa027c013002a3c6a026c129009a00b400b929d095a053409f804f0e2a42dc8d08bd1043e4ec2027c601217a1e648df853b1a22470c30182c9009e47020d1cbd126b21ffa09fcc29253a14642148003080204fc97f84c900ea01c42ef854704ee21d4116808d0669053600b804d02520534016413f880230a494e85190006131c437853f027e383a0a6d29d095a068c06883050c0618040a641a398aa4b520a6cc29253a146425690ed14ea131c149853f248614943414129805a1ec4016803d002e013494e84ad005a034409486030c02025c90e41298c0243c490f81c325a901360d78121005a01341418601217a0534829404d835e04840168129009a180c3008244809b0c1402687e10c060ab43ef86011762017c0278eec8253076c11981a30c0204a40eb41db860a0e941498059060a0e9414981db0c02407c0fa81d6835f048401687b1015e08743009087045643c20d1c6011efd05fe3008d4e8243034400b40af8c023e12049c3050fc1) (q (ReplayFast.packedGroup 6 0x2ec4199822e835f054400687650f961fb4199832f045e28cc15591ef027a06ba117c13d045d08e611c8055049e09540058f151dea04847894255848e079a127c23900aa0916006876506660914123c765066601dc2ff9006848b01dc806423980aa08e4006800b1e2a3c4c11dc0db06a108e63b28333027a08bc11ac7651b2217fc875422f9b2243ca116c1fb20c9088e2ff906c83f717fc83041e7a0e23e6c0909064837b015411a81e706ae1d9419981bc83cf0d5c8e78f6300ee47047f18223027a4302023c4bf008d07563b2808b00ee0ccc6c8900f027a43d202ac16500a907361ec816280ab01541ab81cd040a1d9419991b906ae1d9419991a30ed220e4409826906ae1d9419991c900b6468a0e6c05506ae01dc3b2833323963d848df8fe1044604f485f41059eb23d7408b8f6481e304f47ef405580aa08d202dc605039a058a02ac20500aa00340058f131e2e023c1a1835101b63c54302817480ab01543b2808b0666016c6c882ab21e9025633290eb06062a6414581cb0392041490b405b8eca0ccc314866501e208b459a8427082e01042ad80010ef218a4110809500b60bdc0ab870b029e28a40fd826481e32a9421986290cca075411f80f10459075609e900680ab19c43b2833300aa01dc6c88f2d027a3c1202ac76506661f7c3e580010ef21da442f88250dba08ec1108095177a01dc6c8805505fa0be411c81e7009643340ea822e83cf1b740f381d5045e04f47fc423b84763644875423ba3f6479403b811f027a0aca11bc31515c108d60f6800d00163c84119c305190a0d42118c67f10de34fa0f6c0770eca0c9c6c88333202204f487b41d5855e07b40ea422f883a302402d8435259619043a587a10d4508b603e822d06a20e0c1a0422d8eca022c1998f88844b43f409e9012843b1d94250832700ee434c09e8ff284371554092421786062a62108c367020d083e3b0875f060a49ac3ed8cb8826f14dc1828211275e35143ef87dd106e221424c8bc30dd215cc27e8639065604dc38b4209895a2da2103c537060a0a1c9d787ed0fd249343ed889307f60fdc56d86e908d208e4415410584ea18a408282311be21bec2e086a50e0507a63148d0d0b6a19520f3c13d1fd9078e11381c68203061c08041dfa55e1dac5b341c38ba6070a0c9c19323c9070e2ea81c283b3036c0ebd1c7037b17fc8df41bb8c5230320dac3030699048613992af0ed604849944031855a00c20d9d00f011e400a0d7d0f5011e438a0d6cff5011e3ff20d5c3bd0776132c21985be834f0c0c1a781a482ab05548ea4147828e46820ced0cf0bfe432a0cdc36d2361061677185ff1dcd036e06d833282ff002c2504035840600d20b4c2210ffd05562ff91d8828f17fc8d2413fa3e60d2c8d441219bd64a7a08cc1cb039208541ca411584760b2a07fc07b0831035e01b8b288137096404d40c781a205aa05ec0172209013e027803c8153035c01e4097897e0c42030c1b10079005e00b803c80af015c0308fc080af015c090803d012e018488440978032031c04b801f00c202a4899409780c204fc04b9118815336dc05483aa813f35e441c8b06813314dc08c40979b6e02a45a2405783de00b2024c303009100f601e801900be015a041c4bf0aaa0dbc137832480af020c04c8295007a025c04f805701fe00f404b843f013e026405e8d8d079e058a04bc09f0132015c04b841b04cd025e04f8099007a045404b80bd817a18048df91c309aa042208ac0990c02078c8d6409f85ae026604c809f0c0200f40b090068133027c04c80570c023fdc3008dd720160c140b681311e0503fe06a852a813f026404f805701aa2a1a04fc03d04f200f404c8057013e18040628305241e375c8fa409f8ed205e430080c5060a48648fd804102ea18a4298860d242d026611d8603007a026413c822c8133015c04c86030196215c300921d1f020c0418283a4813308ec10d803d00ae026404f86030eca1fb4300921d060a31bc841409f82f22cd420b839b0c062cd42148f868133180c0b44057813e0d4c04f805700a21fac7d28dd7217e0a645bc4057813e00f402b8099030a3f6a04cc09f00ae05fc04c875f0fb6055410387ff1bae3f9a04ccfdd0ed220e46eb8fe706122f440b684ad253a3bf202bc17f013e00f402b80990ed2204c9d283cf09220ef43508b0505b5026602b803d02fe027c0aa81471bae026202bc03d013e015c07f91af04ba46e207fc7650fbe090c59d819a80af05fc04f803d0eca1f7c6eb8601022a03fc02b91cb079a472208ac3ef022a332c64191be81ff03fc8dc419ba35a09748db40ff8eca1f7c1f78243190606ec59d8ccb01fd015e3ad877f0ed2204c3b288670fbe111c12180571906495c1f483ed1676194404382c50cb906160b08fe082ff027c16b40ff84123d7204fc17f013e003c07f417f85a6027a07cc20f14720e8204fc0f90646027a07cc2e3064605fc3b28093060a375c07c417f8646180c3af87db21e62ce492b4147828e015a0bcc75b0efe1da44348813088e090c5bc83ed0ca231ec043416f8be208920b4c6011dd9027e3008fac8107005400781e6807b00f40418165013e44440cd912c813f00f40b29111010644b47dc828906b2038a01ec165035a05940cc805f0079024e3ef87ed050e06f4108403d807a027c0b280830c02) (ReplayFast.packedGroup 6 0x34772808f1de102ce09080db0002016c0068ee51cbe499c0de406b81b6000410c84c305ba01ac345815f0fde35e418d8e8d09ce4eac778408d805202340008219234600e40d48eba811b00a404f8001043200e406d808d1d8500e6056820318464dac1f593930071023606d8001001a35e402d806b2392045c046409f805202ec04f8029019e02cc00080df000208640708ed71fe6003409f87650cc618143658257063a1fb4088886e81c306c4193820f106e00340728ecc81bf199c54392a30986035418a83af0d1a1c54349861d0516071c10a93ae819f027c0598029000218ac07480cf01c2037c0f640e98cce4a8c261817d062a4e3c1d740e1a3c63b5c006821c81bf003406f409f813e02ec01440cf8406067a04fc0b301ae027c00681ec813f03840d88121019e0c9c72d809f041d038603c80cf041e037e1938837249a1e9c18281b1027a03947718e890a7a2d7c095863d01be4b92059c0e1016646a40748099233d03a60598001150e12440a540e181663aec8d480d70306467a06bc205000102ce01480b301772f1c056820307d60242059c0b30176035c03b8fdd1cae060c7f340d7816602ec3b287cb0ed2209401b800104320a7408f8433027a043c2d283f5082e0eb41d883cf1b2e21bc53d8195099602843b78106817700347648ec11d7e048429b8e57027a3a0c18480e1187218ec28440b38002199c95184c3062a0ebc346861102a5023606d91b880d7209440980010cce094a01cc6890c4d00ce1f58203015a2f1c0358032805f086421480f8800300bc0148039000210a49bb822c805f03a40148001016603bc0174039817600e40748029000200ec214929d0dfa028c1e282550bbe162c34192c100ea0854075845501ae023411c800d156a06740a782f7041a09040c940eb88c61d9c1d04039800200a4077803901d200a4000802f807610a40b78c2901d61bf44078813102217dc12a926b255e36443418c71005e041493284cb0232325c2ff8c6a82330dd45894105958617fc56040eb807610a461486fd079e09541f283ba8073000401480ef01d200a400081ed0076003401c80790852025c065805480732f240828039253903a60a38029000200ec21480bb0dfa0954341843318520f3c1dd881303be075a05dc029000202ce01d8429253a025c065803900ab08645e380f8807312ec0658097085214fc341872d01761dd2000c001007200d2000c00100aa0694127822280ab03a4000822302ca055409e804b035e36443b2800d1db500e6074800100aa1b5405981a70096069406a80390d1608640128119047e05241b8828b154e062c2a68e06816702cc02a40e98336000611a80350001027e41b80e4811704c47d940018002022c04f816503f6079a04fc0010116091411c408b81b6048419b8105001a091c806400180aa08d40ec8185047200040b2822c800301140068d79010600043b28b65011620e418182f90f2208bc14b85ff04b612cc04f8d7b01d603a429785270a06059c2b584d884b705948ef423982ca37420c2c055046a076406d8239030a0034087813d04b6499c810425b959e17fc83d423981b607640418765060608bc2ff813d21d506160c29267027a08e474741d983b2051e0b28146846b08d402a8171815a2f1c0698170846b07bc11a822d01b60cc211ac1ef00aa096c0068b6500ee098411a91ec84c302cc1234235816608d212dc1ef1ba2036c12d425d801a0044721425b9dd617fc777407180e200ac1d642599cde002c789425587fe4ccc051c0a3075902ae35980aa81c3068c0709262849f093c0068076849f3b742ff8ed8830700346bc8183104a0ed2111c22320e108ee3158212847317fc74542359ff6036c806402982a200a2119c20303a602b20d7c0db06f232120a8c203015a0fac5e58c2f0065039600882070a6e039424c40958022083a02ac0550051020e54c8cb125ed0156056833b184500a6014805506ae1d941998ec280ab0154014809503de081404181511c86391406d8e4a82a307bc102808302a20044737823b1ce10546102808302a21d941998eda82a307bc102807702a208cc0b08e6f1da611ac0d7423396ae3a320a8c1ef023a03540d7854b027a397a04ac05500520254723815102ca390a0a8c08f1c9a19a472580db0586391204ac095002239cc008815102ca39ba0a8c011011e0d0c334835101b60b0c738409582ca02543b283331ced02560a88233046a023c3b287df0fda0ccc76d82391d1a0c0c54c8a33158a0a2c04a81c905be397a04ac765012a08ba11cc765066604f472f823f279e3baa11acb651da108ce9338077035e036c72f81bd827a3a320d7ce85027a39620a8c76506663b9202ac02900a9041672e85ff1cc1033e7748ee11cca04f49338e9280ab015406780110466393a067c2331cf901563b2832706663bca014c16500aa06f4014835702a2020c314815d028e1da408280cf0bfe414c8e183d7236d0546014835700aa1d9419991a303b246ba067d1cd04d646ea014c055037a08e40a88029010719b40678083063100a615581af001a1d943e587df06660cbc01441af835e08d415b8339011e08546878f94846b0d0c03b8f9c835f3e4c1a5906682a301540de823902a206bc12782ab046a002c1a08f13011e3c5a11ac765066604f411a424f9e3a)))) (q (q (ReplayFast.packedGroup 6 0x2ed49a140e5a316466482380110442043497b40d59ea608848c54091a08e00340088eb517923d4a040c6012215016e10f87aa805f03540488ead005e04cc0e691670102016a017d17b005e45cc0488ead0102059408b9166812303941f58bc722ea180488180ad04060242072c37f02a2440a017c02f22e9035606a917881af04f401340d58bfe45d204cc20327ad0206006903e805f081401740398d96181435d836b064100be2ff9178805700ac8b3844522d900ae223843f22ed009e7c780391caa00340158fcb004e3f248e9811e804f3e3c01c8e55001a00ac7e5802707563f32015c0d700563e8c0408fd7004e3f347e7803901ca12b42638bd110661f6c04c802f01023e3c0158fa31fae009c06a8fcc81cb02047c7802b1f463f5c0138fcd253a035677d82b91f8d00ae7e380f101aa02047eb8fcf0c02015c01c8e5501ca3f5433186cb013e058c18e802b046e31d49a280ea81cb039401c8e551f923f1c0138fcd01023f5c0ad842901d70d8477d40e581e235b406a409981023f5c020803b1f4605a477d408185563f540138fcd010200ec77d80391caa002c08b81651f91020604081bb1df5020631480eb02ba18a404c808101c903ae00580391ca902667e480271f9a045c0ae8fd4807336dc5e380f701e2035407584231f9e00e404c40eb81d63f2a07bc02707f103ae7e480271f9a3f547e8936b178e12b420b8ddf25b207ca02dc05b0c55039635980e481ab0454000805d1fa5009e0138fd701ee03547e38fa31f1e0c1c0858057041e0034075859881ef2a1c06b40f581a619b42aa821b1712025c0f440d781ae3f3a075c2031ca9009e013803d80ba00f2013c0d301d603d47e98fd103de3f24261802706323f2a07ac0eb01e317fc7e740eb8002008402b40e981a2040200fc001003d039607b86c70cc20e641ef86da81c342c42ff90ac81bf009419340dba3d600848924025a49a20dc1db400f948a02c406d860123123ac40078323215a04f47e78179004a45fa06dc3f917921a2c10c86d50cd6027407a40d78bfe3f4a066d17917ea4662055c1ef015502de3018601231502c6300916a80df14f41838b5f249a07f201bc0b7006e14f4184806e81430594035c0b1000201ac05040b1800201ac14a8056814301dc02b40998c02015a03bc291036d01ae03b806b000203341a98bc9016101ae06b80770142036c00080210132000c03584a1236901ae3af881f0f461d943ef806b04cd02661a98015209e026482d40db814200040b940d780ee00840508003005246ac8de9051002a1d943af87df0f46207c03580792176180407840858942008400a818d013241a2037c06f02ae04ac93187a5042a208404240a180ee0284066c601031246fa050c10f016101de00081da80d714f41848b3d026a2b8c09640658e8e13bc092874f0e62061c9e24029840a0b5c212800180d600040028028800301dc06b80db0142000401480b3071601ac01d808908524a7410c84c71792033402a9345042a037c07082b71a1e3fb40328ff281c347cc1a48ff081bf00a4000806b007610a494e84c700aa2f24059838b043203349a28215023a21bc92e85b90aa2064461483cf011206ac406880f10261f6c93592af253e06cc6428c71060a0892050c001005201ac047c29d016600ec94e87870432131c5e48d9710de14fc0cb8cd50422028203bc02900d6035c06d808f01be41347ec80771792003475d40df800200a4059838b00d600ec214929d18521e1c10c84c7179203e425683cf0292033492e9345086608541dd880d0fb64a7c7f2855f1fb9023e06d8001005202cc1c3806b01be467c044929d0f0e0864263808f235212b40a482150346100485b40df805201ac94e8c29179212b41e780df0abe41448dc81a91d7d037e82c8ec70352472206dc00100d604cc04f8629063a071406d802900d601ce01d8429185200ac03940db800201ac014809f026618a418e81c501660e1c047c03b08524a743c38219098e01d429f886f24ba4a32040c6b30101023629d87a7106e07840954081810203ec34086c680fb108c118406b82ca000401480b300d601f482e904f01ae41ac047907302660234315407d82ca01ac06f9061005201f406b80da81bf0594014807d00d6035c06d905f24ce418c9e68f931a6604ba06dc0010166037c04780e1011a036c845408d800202340f2809e81c30114933812101c2409409e8f9e81c3000433881b1040e32c409b40df81b641e203ec16500d6413406d905480d7059403580e1233a01f48ed80290002086401c8ecb001a0b8465380de81c301ac03e80e101ae039415b8339042a343c0da804b027a06b2072c07d01c2035c0358029000208649018039035e3b7c09e800d00ee06b2070c06b00fa00a48d980e1235609ac6bc80bb1d790386248806b00022c14543407d80d601f400082331d9600345b291d6811b000436586050cc61cec04680e10d6e0f3c105843a80fb0004014809f03ca02cc331807d02c60f3c31580e18d961814331873b011a2f3c35b40df9fd23574087409f83a6071a046c73b064101ae035808d013e00a400082190072037c0ea800d1da20e0c76a40df800202cc33286050d96033e39d82c70d6d01ae014808d00d6027a059c29d044e078c0e581ff0ba101ae000821901b600e403580b303aa) (q (ReplayFast.packedGroup 6 0x11c10c83e3013a0eb420b802b027a000410280f5005e1d940b08098805700bc0158dbc803703dc000868b00220c9c18288110f064f5c1008091004e1d94018800d208a111c121801a80630c147598447048615e4043940f0996046c018409181ee00040088251027a024401780ad1d023adc07e8eb2815b0004001832717622d74787409b83ba2cdc5e240999b2242ba046c1ef040a092a029c05304e5000e001812e80d7000c0a14067800636fa031c6030c0200dc102917e8023018c002c00502ca45c2002c2f1221e0014017808d230e019c0138085027a0d1425090b4800b463c0028f5720960044110919500de0262002c2f1221e10a41d683cf232a463c042806b000a45c2035c02700d636ac31887d90f6e0fa204ccb25004d00ae01591d28073198c01c4095800200ba047c0c9014102360468db722e102360018067004e043c0a840858006043a033c27900c6461c8258011001a3d5c75c813100cd01be001816a80d7009c1218dab177a08547ab8073038d0026001800880cf09fc85a4063840a178a002d04b1b6e3ae40f79187001a04c485a800501a9016e00b910080a702743b440238c023d3a00fc2050362013c05b4003800603ec06880d30046007c579915b2156014c05e805500b32f240a840559d5e00345ab405381f6034c0018397003f0594035801f00a6034c00180d101b9007e0298023003e000c0698303021602e483f40538002034c0b2800300cd008e0b2800301a6008c029800100cd014e0698003004602f407d80d300062bcc06890ab22b62d5c0068eaf01f6000c069915b01a242ac1818098804703ec011802f000603ec579801501a605948b4804d82c24602011c16500d6008400180d101a606c40288023009a41fc061853d060e2eb4301907b02661b2c03781fd082e1d945e3813a809b008400180d30c020d9490740238282000e0b2804d01f6034402c8003017e000c026805901f6008c0178053060630e40494053809a016407d8023005e000c081903a8047013402c80fb0046026c94e8629095a014c81d808522c9014e01180fb009a0164001809b0c52003c3009189231e07d48c640238006013402c80fb00b618048ae822b2085000e02680230032013402c80fb01a2000c0298063215a023485a8095253a10a42ff90b1098e023c02a409581f603440268059202e0254792408d809a018c0018629037603ec0688059202e3c94008815d022e3162031c05300b2018c0468003037502361818d91011a4f5c07d80ad042a07146f892e5052e00dc0ba86650c2502b607d81cb051602b404e8216811b03ec00181bb1e1e2ec40a88e6a80c7014c6c887a706064f5c5aa805901f60234825853b16d2018c821812d095a132c0bb83af253a1734787810704420da2046c05306064f5c6c887a70efa2d5402c80fb011a463c060852501b212b424b8ddf099613348cd80e11eae026c0b78c290d0617dc30e8b1281c31e9c3ca8303002208840ac8c611762039c0938355057903661d8929d082e0f0c7ab40c189324a44256929d1ead02366c88303011a1d92029c05901f60344852903b22ba014c8b2853b010a12b494e80eb1e8d0216184853b093231e44198f470f461f6c214812880a7016407d915d01a2429481d8003037618a47a380f10df9008e026805901f6034401780190046429481d808500a63aa2042c0fb01a2013402c8023214a00bc042803722be36cc0529162810b03ec0688059214a14e481d8451087a457a011c04d00b203ec017926701be35d404280d101f600bc5d7802301a642b40e882332165008e07d80d1202e008c740408581f6034407040598002016400c81cf014101660008059029a29fa02cc0010032028406880210c021e7c08580a0809b01340008059020203ec03a80c12056021482e40c181820004016404d80b203ec03a81010606459c81e853924ce0134149910080b303ec03a81010606000c02c80011b2240f43be87a722d604147a4822101b24a4494991710a4a105c3a94105800201d400181bb253a08248b84059820203ec03a8059018200b2080c0fb01a2429c0008d6081f7034c07240f9853e170205cc0b9064503de02e804e81e3105c94d40eb82b2088493140e580ba005a06ac4a1005d033610280b6813b027414d40cb84ba096204ec00d002238fa04bc205178a18240fb81c917960cec56982a5043219845f58620808f19b4069804701390246069812f02a20192040c01506ed01e6050802e80b3016481540758142456201bd191006b020401a816522dd00d601b8eb5006a00dc75a8171006e054475a4037806e01e48c180752162411c006811703f2465c155802e80eb00dc03a802f01de3d4c06a800b164a035a03cc03702f600bc03ac023208d00de8cc8075004e01e48c181ef22de0244017843d006e3ad40d09046806f024401781ef22de0514858840b061214f441087a5208e4a4401b8f5280f301e4017919901be458203cd04723320a348b090b1060a364429d8b690f4e4a44256929d1ea501d603c9183012e01d4017409783de45bc2239047023e00340088eb502e23d4a03cc079012e3ad40658b25019a08540e3807301a9032e0069046810302048c54097892200d2048c17b00eb025c8cc918b01ca3d4c01d8429019642c4184809125ee085410f80752216) (ReplayFast.packedGroup 5 0x3c3a00ec01b0002004400e915b022e458a00ec01b0002004400e828b0396085400f90412302015459280d72155007e00e828b039600040128117042a00040088ab5003d00960088028803b0004008801d004a00a60138179022e464a012c2170002004408b801f827a42ca00ec01b00020044820918500aa42ac09e801b2302009c3b48ce90212111c43480a72451005600e80e88023006c072400f82ca0b54007802f002a180c01b81cf0c023d3c856816d05ee0c1400886290cca156c035815d04ca1c2a00ac2e5002a180c14980370112007a011c1bf03824eba007c063004a008c16a8009001e0214018400f8052180462984d5001e4632014c3ef03620b4c0988050804b002401280130c02180c01b8eb1014a045c8c6402585aa004c1f781b1009205b4300805105ee46240bc843d00624c6c05a4017860a00940494009809e006c004803f002e02c2004c001001201748b5400980520004004805d005d00a600d8001006a011c000926700ba429c09e8028806b45a402f81f71d9a07248cf828b006a417a014c027279a45b2004c00900520004020805d214d00a6014804780ba01d2014c3ef008e00040d88029060604749eb8083019600ec214929d00e601c45be8229268500a603380291d5500fe00d805a805300fc033910122d617fc01b8057002218a40e1802880af019c5ae903c809f000401680a10c02015c182804e80af05b43008057010a3db202bc00100ae180403b8fea808f017c030806f008e04f403c809500a244840c7829320b90186019805700be01845e4818080c3015c67880b1049a2a4c0cc404f8002036a023c0851ed1010e1ec86cb008500d600d8017001a48a43af82ad0fb6026a014c07d0df9007e03480108037081400f801b012e013a00dc029003e006c9744029803e006c014401f803e00d404b80a8803f007c01a404388860eb201ac1ef006a45b4000808d01c500d61028035000207bc046802c806b07bc8b585ff006900f6050915e80630184013401f80da00f200dc0f700360064066801f0062006c00c8205010a097c09c8021047a010c06380470ff6063c7c5404780423a4c798863321ed010e010806501860624912401f8036007c1028114803f006c00c8077003d00c600d801901ee0334018801b0032008410280c3008e010c146823b01da1da4301811504e64812023c0c3040a00845e4862b042601ea021c00901862f1c10280430806084c07f403180360064042801f004208145e3814500de105c028830302da180c78e8f8b01023dda00fc01b003e006200dc01b005700cc001c00302a1006e00080f703de0814345801b01ea))) (q (q (ReplayFast.packedGroup 4 0x940088029012a00040048eb102fe3d3a004c003000a007c0128001002204f48564003803e000c012400580360064302800b004a004401480950002002406f80050cd217fc01b829d0d96027c07c81ff019e044a004c01d001200940088029012a0004754903b001a047c21e803c803f0074004800b004a0044014809500020064013801f005617fc01b80b30072132c97e402b804a00440198001004e00740048029012a00ac139401f804a00040088027003a002401480950066014a005c01d0036009400080110016007c757400b803600940008011001602ec7a6401f803600940008011001200a404a801f001a013200fc01f0049002e00d8025000200448c0804502a23abc0058029012a05940b08008805300a400c860b008602aa014c02500b200a2015c025000200447588d79208500a600d802b00120094000801100de009c00c809d005a083c014402d804a0004008803d1e8e03cc754402b803600940378019007603bc214929d16fa028c18e809f002231d4039402985560012012c02d003b291400cc01902ca002200cc0190056007200fc01b00020044820401d8036004400c8001003a007c757800d2081007e0008011003e3adc759815b1afa0254214809c803f0004008800b001a4124000801102b641146be80950852) (ReplayFast.packedGroup 3 0x7ac00382ad002a03a417680128017002c00080030012023c73e400b800a000c00080090526023c0058e4e8023000c0008077011e0042009c0050cc60c1430286cb18c6004c35b870d10661c9444986e68027181433186cb0f3a312435d4007800a001c0014011810a07c4000400f801200040028003039e003c00b808500ee022a007c0050002003c00883051ba606fc06240118002002400680ae801f00040028009001a0a4c00783051e41003e002800103820312006c00b000a00040018013018a0a040dc93da8017001400180010026048a004c00300420002002c0a1000700440078001803e021400180050016)) (q (ReplayFast.packedGroup 2 0x140618002800f0004002801b000e003409d81390002002400d80070491003600d83f88017000c03b8000800f0014000800f039e001c0058bc90262012a005c001000a000c3008077039e0034005828d1e55002e025813d1e01001e008800b000a0004001830502da180c3008077039e3cac7248f031f02) (ReplayFast.packedGroup 1 0xc00080050186001c002800100460312003c0050012001c005813d1865002e006800b000a000400480071f3a01fc809400d8002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41863 : (runProg 6 (evenMask 217) (s41863,get4 s41863 0) p41863).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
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
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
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
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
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
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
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
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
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
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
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
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h50 h66 h67 h74 h75 h85 h89 h98 h116 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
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
  have good : Claims4 f s41863 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3616,(R Z7153 u118 118),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u116 Z1030 116),Z4666,(R Z7812 u119 119),(R u116 Z1030 116)⟩,⟨Z1906,Z5607,Z1906,Z1906⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z6616 u119 119),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩⟩,⟨⟨Z320,Z3858,(R (R (R Z7283 u74 74) u118 118) u119 119),Z320⟩,⟨Z1255,Z4900,Z1255,Z1255⟩,⟨(R u112 Z2065 112),Z5855,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2975,Z6780,Z2975,Z2975⟩⟩,⟨⟨(R u75 (R Z559 u67 67) 75),Z4134,Z7492,(R u75 (R Z559 u67 67) 75)⟩,⟨(R u21 Z1481 21),Z5143,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u48 Z2248 48),Z6119,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3152,Z6893,Z3152,Z3152⟩⟩,⟨⟨(R Z747 u11 11),Z4390,(R Z7614 u119 119),(R Z747 u11 11)⟩,⟨(R u32 Z1638 32),Z5362,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2376 112),(R Z6359 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3385,(R Z7028 u118 118),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z159,Z3666,(R (R Z7198 u74 74) u119 119),Z159⟩,⟨(R u21 Z1105 21),Z4730,(R Z7849 u119 119),(R u21 Z1105 21)⟩,⟨(R Z1950 u34 34),Z5696,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u116 (R Z2676 u114 114) 116),(R Z6680 u118 118),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩⟩,⟨⟨(R Z352 u67 67),Z3876,Z7409,(R Z352 u67 67)⟩,⟨(R (R Z1354 u74 74) u89 89),Z4992,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2116,Z5960,Z2116,Z2116⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6802 u119 119),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z622,Z4198,Z7531,Z622⟩,⟨(R u32 Z1521 32),Z5192,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2286 112),Z6158,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3208 u118 118),(R Z6916 u74 74),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4454,(R (R Z7700 u89 89) u118 118),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1656 96),Z5460,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2407 48),Z6400,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3439,Z7068,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3716,(R Z7220 u74 74),(R u65 Z238 65)⟩,⟨(R u21 Z1161 21),Z4766,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1991,Z5733,Z1991,Z1991⟩,⟨(R Z2758 u53 53),(R Z6720 u89 89),(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨Z392,Z3994,(R Z7441 u89 89),Z392⟩,⟨Z1395,Z5067,Z1395,Z1395⟩,⟨Z2168,Z6026,Z2168,Z2168⟩,⟨Z3052,(R (R Z6834 u89 89) u118 118),Z3052,Z3052⟩⟩,⟨⟨Z658,Z4262,Z7550,Z658⟩,⟨(R u96 Z1559 96),Z5231,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2326,(R Z6206 u74 74),Z2326,Z2326⟩,⟨Z3260,Z6956,Z3260,Z3260⟩⟩,⟨⟨(R u50 Z903 50),Z4530,(R (R Z7724 u89 89) u118 118),(R u50 Z903 50)⟩,⟨Z1796,Z5526,Z1796,Z1796⟩,⟨(R u48 Z2456 48),Z6448,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3467,(R Z7091 u119 119),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z281,Z3820,(R (R Z7260 u74 74) u118 118),Z281⟩,⟨(R u32 Z1212 32),Z4812,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2027 u119 119),Z5792,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R (R Z2890 u118 118) u119 119),Z6745,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨Z477,Z4062,(R Z7469 u118 118),Z477⟩,⟨(R u32 Z1432 32),Z5101,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u75 Z2224 75),Z6074,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3109,Z6862,Z3109,Z3109⟩⟩,⟨⟨Z688,Z4326,(R Z7585 u89 89),Z688⟩,⟨(R u96 Z1600 96),Z5267,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2344,Z6322,Z2344,Z2344⟩,⟨Z3323,(R (R Z6988 u89 89) u119 119),Z3323,Z3323⟩⟩,⟨⟨(R Z986 u67 67),Z4598,(R Z7778 u119 119),(R Z986 u67 67)⟩,⟨(R u116 Z1854 116),Z5564,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2479 112),Z6572,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3525,(R (R Z7124 u89 89) u119 119),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z3620,(R Z7164 u118 118),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,⟨Z1036,Z4682,(R (R Z7823 u118 118) u119 119),Z1036⟩,⟨Z1913,Z5652,Z1913,Z1913⟩,⟨(R u116 (R u113 Z2605 113) 116),Z6628,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨Z329,Z3862,(R (R Z7287 u74 74) u119 119),Z329⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4908,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2073 112),Z5865,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2988,Z6786,Z2988,Z2988⟩⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z4150,(R Z7497 u119 119),(R u75 (R Z564 u67 67) 75)⟩,⟨(R u21 Z1486 21),Z5147,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2255 48),(R Z6128 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3156,Z6899,Z3156,Z3156⟩⟩,⟨⟨(R u75 Z762 75),Z4406,(R (R Z7623 u118 118) u119 119),(R u75 Z762 75)⟩,⟨(R u96 Z1644 96),Z5420,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2386 112),Z6372,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3394,(R Z7032 u119 119),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z185,Z3675,(R (R Z7204 u74 74) u89 89),Z185⟩,⟨Z1138,Z4751,Z1138,Z1138⟩,⟨(R u98 Z1957 98),Z5704,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2724 113),(R Z6690 u119 119),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z359,Z3880,Z7415,Z359⟩,⟨(R (R Z1358 u74 74) u89 89),Z5053,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R Z2134 u97 97),Z5978,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3032,(R Z6807 u89 89),Z3032,Z3032⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4214,Z7536,(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1531 32),Z5209,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2301,Z6164,Z2301,Z2301⟩,⟨Z3223,Z6937,Z3223,Z3223⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4470,(R Z7704 u89 89),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5476,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u48 Z2411 48),Z6416,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3449,Z7074,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z259,Z3741,(R Z7225 u74 74),Z259⟩,⟨Z1191,Z4776,Z1191,Z1191⟩,⟨Z2001,Z5743,Z2001,Z2001⟩,⟨Z2807,(R Z6726 u118 118),Z2807,Z2807⟩⟩,⟨⟨Z401,Z4010,Z7454,Z401⟩,⟨(R u75 Z1406 75),Z5071,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R Z2185 u74 74),(R Z6036 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3078 u52 52),(R Z6838 u89 89),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z664,Z4278,(R Z7559 u118 118),Z664⟩,⟨Z1572,Z5240,Z1572,Z1572⟩,⟨Z2332,Z6294,Z2332,Z2332⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6962,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4546,(R (R Z7728 u89 89) u119 119),(R (R Z933 u66 66) u114 114)⟩,⟨(R (R Z1814 u67 67) u97 97),Z5533,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u48 Z2461 48),(R (R Z6514 u89 89) u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3503,Z7098,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z288,Z3825,(R Z7264 u74 74),Z288⟩,⟨(R u32 Z1219 32),Z4839,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2032 48),Z5813,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2930 113),(R Z6750 u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z483 u9 9),Z4078,Z7473,(R Z483 u9 9)⟩,⟨(R u96 Z1446 96),Z5114,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u75 Z2228 75),Z6090,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R (R Z3130 u53 53) u57 57),Z6868,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z697,Z4342,Z7598,Z697⟩,⟨(R u96 Z1604 96),Z5290,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2348,(R Z6334 u119 119),Z2348,Z2348⟩,⟨Z3327,Z7001,Z3327,Z3327⟩⟩,⟨⟨Z991,Z4614,(R Z7789 u118 118),Z991⟩,⟨(R u98 Z1859 98),Z5577,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u112 Z2483 112),(R Z6586 u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3557,Z7137,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3649,(R Z7169 u119 119),(R u1 Z40 1)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4698,(R Z7827 u119 119),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1920 u97 97),Z5661,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u116 Z2662 116),(R Z6640 u119 119),(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨Z340,Z3868,Z7398,Z340⟩,⟨Z1312,Z4926,Z1312,Z1312⟩,⟨Z2083,Z5872,Z2083,Z2083⟩,⟨(R Z2996 u114 114),Z6791,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z588 u11 11),Z4166,(R Z7513 u89 89),(R Z588 u11 11)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5168,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2269 112),Z6140,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3176,(R (R Z6906 u74 74) u89 89),Z3176,Z3176⟩⟩,⟨⟨Z766,Z4422,(R Z7627 u119 119),Z766⟩,⟨(R u96 Z1648 96),Z5427,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2390 112),(R Z6386 u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3412,(R (R Z7042 u74 74) u89 89),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3699,(R (R Z7210 u74 74) u118 118),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R Z1145 u85 85) u118 118),Z4756,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R Z1974 u118 118),Z5712,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u50 Z2747 50),Z6702,(R u50 Z2747 50),(R u50 Z2747 50)⟩⟩,⟨⟨Z377,Z3884,Z7420,Z377⟩,⟨Z1364,Z5059,Z1364,Z1364⟩,⟨Z2143,Z5996,Z2143,Z2143⟩,⟨Z3044,(R Z6813 u118 118),Z3044,Z3044⟩⟩,⟨⟨Z647,Z4230,(R Z7541 u118 118),Z647⟩,⟨(R u32 Z1535 32),Z5214,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2307,(R Z6182 u74 74),Z2307,Z2307⟩,⟨Z3233,Z6945,Z3233,Z3233⟩⟩,⟨⟨Z883,Z4494,(R Z7709 u89 89),Z883⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5487,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2431 112),Z6424,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3455,Z7080,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z265,Z3760,(R (R Z7241 u74 74) u89 89),Z265⟩,⟨(R (R Z1198 u85 85) u119 119),Z4799,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2010,Z5747,Z2010,Z2010⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6731 u74 74),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4030,Z7459,(R u75 (R u65 Z443 65) 75)⟩,⟨(R u32 Z1418 32),Z5083,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2200,Z6048,Z2200,Z2200⟩,⟨(R u116 Z3087 116),(R Z6852 u119 119),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z668,Z4294,(R Z7563 u119 119),Z668⟩,⟨(R u32 Z1576 32),Z5259,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2336,(R Z6306 u89 89),Z2336,Z2336⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6967 u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4566,(R Z7732 u89 89),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1843 u52 52),Z5539,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u48 Z2471 48),(R Z6522 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3512,(R Z7103 u119 119),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3829,(R Z7269 u74 74),(R Z295 u66 66)⟩,⟨(R u96 Z1235 96),Z4854,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2044 48),Z5830,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2946,(R Z6756 u74 74),Z2946,Z2946⟩⟩,⟨⟨(R u75 Z542 75),Z4102,(R Z7482 u118 118),(R u75 Z542 75)⟩,⟨(R u96 Z1456 96),Z5120,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2232,(R Z6104 u74 74),Z2232,Z2232⟩,⟨Z3134,(R Z6879 u119 119),Z3134,Z3134⟩⟩,⟨⟨(R Z720 u74 74),Z4358,Z7604,(R Z720 u74 74)⟩,⟨(R u96 Z1608 96),Z5303,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2352 48),Z6344,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3335,Z7008,Z3335,Z3335⟩⟩,⟨⟨(R Z1015 u52 52),Z4630,(R Z7793 u119 119),(R Z1015 u52 52)⟩,⟨Z1873,Z5583,Z1873,Z1873⟩,⟨(R u113 Z2511 113),Z6596,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3566,Z7143,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨Z153,Z3660,(R (R Z7191 u74 74) u89 89),Z153⟩,⟨(R u21 Z1099 21),Z4714,(R (R Z7845 u118 118) u119 119),(R u21 Z1099 21)⟩,⟨Z1927,Z5684,Z1927,Z1927⟩,⟨(R u116 Z2672 116),Z6648,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨(R Z347 u67 67),Z3872,Z7404,(R Z347 u67 67)⟩,⟨Z1327,Z4979,Z1327,Z1327⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5954,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3005,Z6797,Z3005,Z3005⟩⟩,⟨⟨(R u75 Z601 75),Z4182,(R (R Z7518 u89 89) u119 119),(R u75 Z601 75)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5184,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2279 112),(R Z6153 u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3190,(R (R Z6912 u74 74) u118 118),Z3190,Z3190⟩⟩,⟨⟨Z774,Z4438,Z7631,Z774⟩,⟨(R u96 Z1652 96),Z5454,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2403 48),Z6393,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3433,(R (R Z7049 u74 74) u119 119),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3706,(R Z7214 u74 74),(R u65 Z225 65)⟩,⟨(R u21 Z1149 21),Z4761,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1981,Z5727,Z1981,Z1981⟩,⟨(R u50 Z2751 50),Z6712,(R u50 Z2751 50),(R u50 Z2751 50)⟩⟩,⟨⟨Z382,Z3978,(R Z7436 u89 89),Z382⟩,⟨Z1378,Z5063,Z1378,Z1378⟩,⟨(R Z2162 u34 34),(R Z6016 u119 119),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3048,Z6817,Z3048,Z3048⟩⟩,⟨⟨Z652,Z4246,Z7545,Z652⟩,⟨(R u96 Z1549 96),Z5221,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2313,(R Z6198 u74 74),Z2313,Z2313⟩,⟨Z3249,Z6951,Z3249,Z3249⟩⟩,⟨⟨(R u50 Z898 50),Z4514,(R (R Z7714 u89 89) u119 119),(R u50 Z898 50)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5508,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2435 112),(R Z6436 u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3462,Z7086,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3764,(R (R Z7246 u74 74) u89 89),(R Z270 u5 5)⟩,⟨(R u32 Z1203 32),Z4805,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2021,Z5751,Z2021,Z2021⟩,⟨Z2864,Z6739,Z2864,Z2864⟩⟩,⟨⟨Z471,Z4046,(R Z7464 u119 119),Z471⟩,⟨(R u32 Z1425 32),Z5092,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2214 u11 11),Z6066,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R u116 Z3098 116),(R Z6858 u118 118),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z676,Z4310,(R Z7579 u89 89),Z676⟩,⟨(R u32 Z1580 32),Z5263,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2340,Z6315,Z2340,Z2340⟩,⟨Z3317,(R Z6983 u89 89),Z3317,Z3317⟩⟩,⟨⟨Z967,Z4582,Z7773,Z967⟩,⟨(R u116 (R u98 Z1847 98) 116),Z5560,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u112 Z2475 112),(R Z6529 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3519,(R Z7119 u89 89),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z300,Z3852,(R (R Z7274 u74 74) u119 119),Z300⟩,⟨(R u96 Z1242 96),Z4878,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2050 48),Z5836,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u50 Z2961 50),(R Z6761 u74 74),(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨(R u75 Z550 75),Z4118,Z7486,(R u75 Z550 75)⟩,⟨(R u21 Z1471 21),Z5137,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2236,Z6114,Z2236,Z2236⟩,⟨Z3145,Z6887,Z3145,Z3145⟩⟩,⟨⟨Z738,Z4374,Z7609,Z738⟩,⟨(R u32 Z1629 32),Z5308,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2362 48),Z6348,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3372,(R Z7017 u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u116 Z1022 116),Z4646,Z7801,(R u116 Z1022 116)⟩,⟨Z1899,Z5597,Z1899,Z1899⟩,⟨(R u113 Z2517 113),Z6602,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3591,(R Z7148 u119 119),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3617,(R Z7154 u119 119),(R u65 Z28 65)⟩,⟨(R u116 Z1031 116),Z4670,(R Z7813 u119 119),(R u116 Z1031 116)⟩,⟨Z1907,Z5624,Z1907,Z1907⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6618,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3859,(R (R Z7284 u74 74) u118 118),(R (R Z321 u3 3) u5 5)⟩,⟨(R (R Z1275 u9 9) u17 17),Z4903,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2067 112),Z5856,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2978,(R Z6782 u89 89),Z2978,Z2978⟩⟩,⟨⟨(R u75 (R Z560 u67 67) 75),Z4138,Z7493,(R u75 (R Z560 u67 67) 75)⟩,⟨(R u21 Z1483 21),Z5144,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2249 48),Z6120,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3153,(R Z6896 u118 118),Z3153,Z3153⟩⟩,⟨⟨Z748,Z4394,Z7615,Z748⟩,⟨(R u32 Z1639 32),Z5368,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2377 112),Z6366,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3388,(R Z7029 u118 118),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z160,Z3668,(R Z7199 u74 74),Z160⟩,⟨Z1114,Z4733,(R Z7850 u119 119),Z1114⟩,⟨(R u98 Z1951 98),Z5697,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u116 (R Z2677 u114 114) 116),(R Z6684 u118 118),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩⟩,⟨⟨Z353,Z3877,Z7410,Z353⟩,⟨(R Z1355 u89 89),Z5001,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2121,(R Z5962 u74 74),Z2121,Z2121⟩,⟨(R (R Z3025 u51 51) u57 57),Z6803,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z628,Z4202,Z7532,Z628⟩,⟨(R u32 Z1522 32),Z5197,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2287 112),Z6159,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3210 u118 118),Z6932,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4458,(R (R Z7701 u89 89) u119 119),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1657 96),Z5462,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2408 48),(R Z6406 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3445,Z7069,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3719,(R (R Z7222 u74 74) u118 118),(R Z244 u85 85)⟩,⟨(R u21 Z1164 21),Z4767,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1992,Z5738,Z1992,Z1992⟩,⟨Z2795,Z6722,Z2795,Z2795⟩⟩,⟨⟨Z395,Z3998,(R Z7442 u89 89),Z395⟩,⟨(R u75 Z1396 75),Z5068,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u98 Z2170 98),Z6032,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R Z3074 u52 52),(R (R Z6835 u89 89) u119 119),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z659,Z4266,Z7551,Z659⟩,⟨(R u96 Z1560 96),Z5233,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2327,(R (R Z6216 u74 74) u118 118),Z2327,Z2327⟩,⟨(R Z3261 u119 119),Z6957,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R Z904 u17 17),Z4534,(R (R Z7725 u89 89) u118 118),(R Z904 u17 17)⟩,⟨Z1797,Z5528,Z1797,Z1797⟩,⟨(R u48 Z2457 48),(R Z6498 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3495,Z7092,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z282,Z3821,(R (R Z7261 u74 74) u119 119),Z282⟩,⟨(R u32 Z1215 32),Z4815,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2028 u119 119),Z5794,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u113 Z2921 113),Z6746,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z478,Z4066,(R Z7470 u119 119),Z478⟩,⟨(R u96 Z1440 96),Z5104,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u75 Z2225 75),Z6076,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3115,(R Z6864 u118 118),Z3115,Z3115⟩⟩,⟨⟨Z692,Z4330,(R Z7586 u89 89),Z692⟩,⟨(R u96 Z1601 96),Z5272,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2345,Z6324,Z2345,Z2345⟩,⟨Z3324,(R Z6989 u89 89),Z3324,Z3324⟩⟩,⟨⟨(R Z988 u67 67),Z4602,Z7781,(R Z988 u67 67)⟩,⟨(R u116 (R u98 Z1856 98) 116),Z5565,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u112 Z2480 112),Z6574,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3528,(R Z7125 u89 89),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3644,(R Z7166 u118 118),(R u1 Z36 1)⟩,⟨(R u21 Z1044 21),Z4686,(R Z7824 u118 118),(R u21 Z1044 21)⟩,⟨Z1917,Z5655,Z1917,Z1917⟩,⟨(R u113 Z2615 113),(R Z6634 u118 118),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z334,Z3863,(R (R Z7288 u74 74) u119 119),Z334⟩,⟨Z1307,Z4910,Z1307,Z1307⟩,⟨(R u112 Z2074 112),Z5868,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2991,(R Z6788 u118 118),Z2991,Z2991⟩⟩,⟨⟨Z565,Z4154,Z7498,Z565⟩,⟨Z1489,Z5152,Z1489,Z1489⟩,⟨(R u48 Z2259 48),Z6134,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3157,(R Z6902 u74 74),Z3157,Z3157⟩⟩,⟨⟨(R u75 Z763 75),Z4410,(R Z7624 u118 118),(R u75 Z763 75)⟩,⟨(R u96 Z1645 96),Z5422,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2387 112),Z6374,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3395,Z7035,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z186,Z3677,(R Z7206 u74 74),Z186⟩,⟨(R Z1142 u85 85),Z4753,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1959,Z5705,Z1959,Z1959⟩,⟨(R (R (R Z2731 u85 85) u118 118) u119 119),(R Z6692 u119 119),(R (R (R Z2731 u85 85) u118 118) u119 119),(R (R (R Z2731 u85 85) u118 118) u119 119)⟩⟩,⟨⟨Z365,Z3881,Z7416,Z365⟩,⟨(R Z1359 u74 74),Z5056,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2135 u97 97),Z5980,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3035,Z6809,Z3035,Z3035⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4218,Z7537,(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1532 32),Z5211,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2302,Z6168,Z2302,Z2302⟩,⟨Z3225,(R Z6941 u118 118),Z3225,Z3225⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4474,(R Z7705 u89 89),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5477,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u112 Z2428 112),Z6418,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3451,Z7075,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z261,Z3756,(R Z7226 u74 74),Z261⟩,⟨(R Z1195 u85 85),Z4779,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2002,Z5744,Z2002,Z2002⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z6727 u119 119),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z403,Z4014,(R Z7456 u118 118),Z403⟩,⟨(R Z1408 u89 89),Z5072,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2189,Z6042,Z2189,Z2189⟩,⟨(R u116 Z3080 116),Z6848,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z665,Z4282,(R Z7560 u118 118),Z665⟩,⟨(R u32 Z1573 32),Z5242,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2333,Z6295,Z2333,Z2333⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6963,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4550,(R (R Z7729 u89 89) u119 119),(R (R Z934 u66 66) u114 114)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5534,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u48 Z2466 48),(R (R Z6516 u89 89) u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3505,Z7099,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z289,Z3826,(R Z7265 u74 74),Z289⟩,⟨(R u32 Z1221 32),Z4848,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2035 48),Z5816,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2933 113),(R Z6751 u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z484 u9 9),Z4082,(R (R Z7479 u118 118) u119 119),(R Z484 u9 9)⟩,⟨(R u96 Z1450 96),Z5115,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2229,Z6092,Z2229,Z2229⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z6874 u118 118) u119 119),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z705,Z4346,(R Z7600 u118 118),Z705⟩,⟨(R u96 Z1605 96),Z5291,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2349 48),(R Z6336 u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3328,Z7002,Z3328,Z3328⟩⟩,⟨⟨Z992,Z4618,(R Z7790 u118 118),Z992⟩,⟨(R u116 (R u98 Z1860 98) 116),Z5579,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u112 Z2484 112),(R Z6588 u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3559,(R Z7140 u118 118),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3651,Z7172,(R u1 Z41 1)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4702,(R Z7828 u119 119),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1922 u97 97),Z5671,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u116 Z2663 116),Z6642,(R u116 Z2663 116),(R u116 Z2663 116)⟩⟩,⟨⟨Z341,Z3869,(R Z7400 u89 89),Z341⟩,⟨Z1315,Z4932,Z1315,Z1315⟩,⟨Z2084,(R Z5887 u74 74),Z2084,Z2084⟩,⟨(R Z2997 u114 114),Z6792,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z590 u11 11),Z4170,(R Z7514 u89 89),(R Z590 u11 11)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5173,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2273 112),Z6142,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3181,(R Z6908 u74 74),Z3181,Z3181⟩⟩,⟨⟨(R u75 Z767 75),Z4426,(R Z7628 u119 119),(R u75 Z767 75)⟩,⟨(R u96 Z1649 96),Z5429,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2399,(R Z6388 u119 119),Z2399,Z2399⟩,⟨Z3417,(R Z7044 u74 74),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3701,(R (R Z7211 u74 74) u119 119),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z1146 u85 85) u118 118),Z4757,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1977,Z5720,Z1977,Z1977⟩,⟨Z2748,Z6704,Z2748,Z2748⟩⟩,⟨⟨Z378,Z3885,Z7421,Z378⟩,⟨Z1371,Z5060,Z1371,Z1371⟩,⟨Z2146,Z5998,Z2146,Z2146⟩,⟨Z3045,(R Z6814 u119 119),Z3045,Z3045⟩⟩,⟨⟨Z648,Z4234,(R Z7542 u119 119),Z648⟩,⟨(R u96 Z1546 96),Z5217,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2308,(R Z6184 u74 74),Z2308,Z2308⟩,⟨Z3234,Z6946,Z3234,Z3234⟩⟩,⟨⟨Z894,Z4498,(R Z7710 u89 89),Z894⟩,⟨Z1765,Z5501,Z1765,Z1765⟩,⟨(R u112 Z2432 112),(R Z6432 u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3456,Z7081,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z267,Z3761,(R (R (R Z7243 u74 74) u89 89) u118 118),Z267⟩,⟨(R Z1199 u119 119),Z4800,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2014,Z5748,Z2014,Z2014⟩,⟨Z2840,Z6734,Z2840,Z2840⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4034,Z7460,(R u75 (R u65 Z447 65) 75)⟩,⟨(R u32 Z1419 32),Z5088,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2201,Z6050,Z2201,Z2201⟩,⟨(R u116 Z3092 116),Z6853,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z669,Z4298,Z7564,Z669⟩,⟨(R u32 Z1577 32),Z5260,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2337,(R Z6307 u89 89),Z2337,Z2337⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6968,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4570,Z7769,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1844 u34 34) u52 52),Z5540,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u112 Z2472 112),(R Z6524 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3514,Z7104,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3830,(R Z7270 u74 74),(R Z296 u66 66)⟩,⟨(R u96 Z1236 96),Z4857,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2045 48),Z5831,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u50 Z2957 50),(R Z6757 u74 74),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨(R u75 Z544 75),Z4106,(R Z7483 u119 119),(R u75 Z544 75)⟩,⟨(R u96 Z1457 96),Z5122,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u75 Z2233 75),Z6110,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3135,(R Z6880 u119 119),Z3135,Z3135⟩⟩,⟨⟨Z721,Z4362,Z7605,Z721⟩,⟨Z1624,Z5304,Z1624,Z1624⟩,⟨(R u48 Z2359 48),Z6345,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3337,Z7009,Z3337,Z3337⟩⟩,⟨⟨Z1017,Z4634,Z7796,Z1017⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5585,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2512 113),Z6598,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3572,Z7144,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨Z154,Z3661,(R Z7193 u74 74),Z154⟩,⟨(R u21 Z1100 21),Z4718,(R Z7846 u118 118),(R u21 Z1100 21)⟩,⟨Z1932,Z5686,Z1932,Z1932⟩,⟨(R u116 Z2673 116),Z6652,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R Z348 u67 67),Z3873,(R Z7406 u118 118),(R Z348 u67 67)⟩,⟨Z1333,Z4980,Z1333,Z1333⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5955,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3006,Z6798,Z3006,Z3006⟩⟩,⟨⟨(R Z617 u74 74),Z4186,(R Z7519 u89 89),(R Z617 u74 74)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5185,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2280 112),(R Z6154 u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3191,(R (R Z6913 u74 74) u119 119),Z3191,Z3191⟩⟩,⟨⟨Z777,Z4442,Z7632,Z777⟩,⟨(R u96 Z1653 96),Z5455,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2404 48),Z6395,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3434,(R Z7050 u74 74),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3708,(R (R Z7216 u74 74) u89 89),(R u65 Z227 65)⟩,⟨(R u21 Z1151 21),Z4762,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1988,Z5728,Z1988,Z1988⟩,⟨(R u50 Z2752 50),(R Z6714 u74 74),(R u50 Z2752 50),(R u50 Z2752 50)⟩⟩,⟨⟨Z383,Z3982,(R Z7437 u89 89),Z383⟩,⟨(R Z1383 u11 11),Z5064,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u98 Z2164 98),Z6018,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3049,(R Z6830 u89 89),Z3049,Z3049⟩⟩,⟨⟨Z653,Z4250,(R Z7547 u118 118),Z653⟩,⟨(R u96 Z1556 96),Z5224,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2314,(R Z6199 u74 74),Z2314,Z2314⟩,⟨Z3250,Z6952,Z3250,Z3250⟩⟩,⟨⟨(R u50 Z899 50),Z4518,(R Z7715 u89 89),(R u50 Z899 50)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5513,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2436 112),Z6440,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3463,Z7087,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3810,(R (R Z7247 u74 74) u89 89),(R Z272 u5 5)⟩,⟨(R u32 Z1206 32),Z4806,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2024 u119 119),Z5785,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R Z2865 u52 52),Z6741,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z472,Z4050,Z7465,Z472⟩,⟨(R u32 Z1426 32),Z5093,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2217,Z6068,Z2217,Z2217⟩,⟨Z3101,(R Z6859 u119 119),Z3101,Z3101⟩⟩,⟨⟨Z677,Z4314,(R Z7581 u89 89),Z677⟩,⟨(R u32 Z1581 32),Z5264,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2341,Z6316,Z2341,Z2341⟩,⟨Z3319,(R Z6984 u89 89),Z3319,Z3319⟩⟩,⟨⟨Z969,Z4586,Z7774,Z969⟩,⟨(R u98 Z1848 98),Z5561,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u112 Z2476 112),(R Z6530 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3521,(R Z7120 u89 89),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z308,Z3854,(R Z7275 u74 74),Z308⟩,⟨(R u96 Z1244 96),Z4879,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2058 112),Z5837,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2962,(R Z6762 u74 74),Z2962,Z2962⟩⟩,⟨⟨(R u75 Z551 75),Z4122,Z7487,(R u75 Z551 75)⟩,⟨(R u21 Z1474 21),Z5138,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2242,Z6115,Z2242,Z2242⟩,⟨Z3147,Z6888,Z3147,Z3147⟩⟩,⟨⟨Z739,Z4378,Z7610,Z739⟩,⟨(R u32 Z1630 32),Z5309,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2363 48),Z6350,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3375,(R Z7018 u119 119),Z3375,Z3375⟩⟩,⟨⟨(R u116 Z1024 116),Z4654,(R (R Z7808 u118 118) u119 119),(R u116 Z1024 116)⟩,⟨Z1900,Z5601,Z1900,Z1900⟩,⟨(R u113 Z2519 113),(R Z6612 u118 118),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3613,Z7149,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3618,Z7157,(R u65 Z29 65)⟩,⟨(R u116 Z1034 116),Z4674,Z7815,(R u116 Z1034 116)⟩,⟨Z1911,Z5628,Z1911,Z1911⟩,⟨(R u116 (R u113 Z2603 113) 116),Z6620,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3860,(R (R Z7285 u74 74) u118 118),(R (R Z323 u3 3) u5 5)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4904,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2070 112),Z5859,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2984,Z6784,Z2984,Z2984⟩⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z4142,Z7494,(R u75 (R Z562 u67 67) 75)⟩,⟨(R u21 Z1484 21),Z5145,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2253 48),(R Z6126 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3154,(R Z6897 u119 119),Z3154,Z3154⟩⟩,⟨⟨(R Z749 u11 11),Z4398,Z7616,(R Z749 u11 11)⟩,⟨(R u32 Z1642 32),Z5414,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2378 112),Z6367,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3392,(R Z7030 u118 118),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z161,Z3670,(R Z7201 u74 74),Z161⟩,⟨Z1121,Z4736,(R Z7851 u119 119),Z1121⟩,⟨Z1954,Z5701,Z1954,Z1954⟩,⟨(R u116 (R Z2678 u114 114) 116),(R Z6686 u118 118),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩⟩,⟨⟨Z354,Z3878,(R Z7412 u89 89),Z354⟩,⟨(R (R Z1356 u74 74) u89 89),Z5007,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2130 u97 97),(R Z5964 u74 74),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3030,Z6804,Z3030,Z3030⟩⟩,⟨⟨Z634,Z4206,(R Z7534 u118 118),Z634⟩,⟨(R u32 Z1523 32),Z5203,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2295,Z6160,Z2295,Z2295⟩,⟨Z3211,Z6933,Z3211,Z3211⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4462,(R Z7702 u89 89),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1658 96),Z5463,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2409 48),(R Z6408 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3446,(R Z7071 u89 89),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z247,Z3724,(R (R Z7223 u74 74) u119 119),Z247⟩,⟨Z1167,Z4769,Z1167,Z1167⟩,⟨Z1993,Z5741,Z1993,Z1993⟩,⟨Z2796,Z6723,Z2796,Z2796⟩⟩,⟨⟨Z398,Z4002,(R Z7443 u89 89),Z398⟩,⟨Z1404,Z5069,Z1404,Z1404⟩,⟨(R u98 Z2176 98),(R Z6034 u74 74),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3075,(R Z6836 u89 89),Z3075,Z3075⟩⟩,⟨⟨Z660,Z4270,(R (R Z7557 u118 118) u119 119),Z660⟩,⟨(R u96 Z1561 96),Z5234,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2329,(R Z6224 u74 74),Z2329,Z2329⟩,⟨(R Z3262 u119 119),Z6958,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z920,Z4538,(R (R Z7726 u89 89) u118 118),Z920⟩,⟨(R Z1812 u97 97),Z5529,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u48 Z2458 48),(R Z6502 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3500,Z7093,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z283,Z3823,(R Z7262 u74 74),Z283⟩,⟨(R u32 Z1216 32),Z4818,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2029 u119 119),Z5800,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u113 Z2924 113),Z6747,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z479,Z4070,Z7471,Z479⟩,⟨(R u96 Z1444 96),Z5107,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2226,(R Z6084 u118 118),Z2226,Z2226⟩,⟨Z3121,(R Z6865 u119 119),Z3121,Z3121⟩⟩,⟨⟨Z694,Z4334,(R Z7587 u89 89),Z694⟩,⟨(R u96 Z1602 96),Z5281,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2346,(R Z6330 u118 118),Z2346,Z2346⟩,⟨Z3325,(R Z6990 u89 89),Z3325,Z3325⟩⟩,⟨⟨Z989,Z4606,(R (R Z7787 u118 118) u119 119),Z989⟩,⟨(R u98 Z1857 98),Z5574,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u112 Z2481 112),(R Z6582 u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3533,(R Z7126 u89 89),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3645,(R Z7167 u119 119),(R u1 Z37 1)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4690,(R Z7825 u118 118),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R Z1918 u97 97),Z5658,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2616 113),(R Z6636 u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z335,Z3864,(R Z7290 u74 74),Z335⟩,⟨Z1309,Z4916,Z1309,Z1309⟩,⟨(R u112 Z2076 112),Z5870,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2993 u114 114),(R Z6789 u119 119),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z579,Z4158,Z7499,Z579⟩,⟨Z1502,Z5158,Z1502,Z1502⟩,⟨(R u48 Z2260 48),Z6136,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3158,(R Z6903 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z764,Z4414,(R Z7625 u118 118),Z764⟩,⟨(R u96 Z1646 96),Z5423,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2388 112),Z6376,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3397,(R Z7039 u74 74),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z187,Z3680,(R Z7207 u74 74),Z187⟩,⟨(R (R Z1143 u85 85) u118 118),Z4754,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u98 Z1963 98),Z5706,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u50 Z2745 50),(R Z6696 u119 119),(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨Z366,Z3882,(R Z7418 u118 118),Z366⟩,⟨Z1360,Z5057,Z1360,Z1360⟩,⟨Z2136,(R Z5986 u89 89),Z2136,Z2136⟩,⟨Z3037,Z6810,Z3037,Z3037⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4222,Z7538,(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1533 32),Z5212,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2304,(R Z6174 u74 74),Z2304,Z2304⟩,⟨Z3226,(R Z6942 u119 119),Z3226,Z3226⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4482,(R (R Z7707 u89 89) u118 118),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5480,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2429 112),Z6420,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3452,(R Z7077 u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z262,Z3758,(R (R Z7239 u74 74) u89 89),Z262⟩,⟨(R (R Z1196 u85 85) u119 119),Z4782,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2004,Z5745,Z2004,Z2004⟩,⟨(R (R Z2810 u51 51) u53 53),Z6729,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z404,Z4018,(R Z7457 u119 119),Z404⟩,⟨Z1413,Z5073,Z1413,Z1413⟩,⟨Z2191,Z6044,Z2191,Z2191⟩,⟨Z3081,Z6849,Z3081,Z3081⟩⟩,⟨⟨Z666,Z4286,(R Z7561 u119 119),Z666⟩,⟨(R u32 Z1574 32),Z5253,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2334,Z6298,Z2334,Z2334⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6964,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z936,Z4558,(R Z7730 u89 89),Z936⟩,⟨(R (R Z1817 u67 67) u97 97),Z5537,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u48 Z2467 48),(R (R Z6518 u89 89) u119 119),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3506,Z7100,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z293,Z3827,(R (R Z7267 u74 74) u118 118),Z293⟩,⟨(R u96 Z1229 96),Z4850,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2038 48),Z5825,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2936 113),(R (R Z6753 u74 74) u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u75 Z539 75),Z4090,(R Z7480 u118 118),(R u75 Z539 75)⟩,⟨(R u96 Z1451 96),Z5116,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u75 Z2230 75),Z6100,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3132,(R Z6875 u118 118),Z3132,Z3132⟩⟩,⟨⟨Z706,Z4350,(R Z7601 u119 119),Z706⟩,⟨(R u96 Z1606 96),Z5293,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2350 48),Z6338,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3331,(R Z7004 u118 118),Z3331,Z3331⟩⟩,⟨⟨Z997,Z4622,(R Z7791 u119 119),Z997⟩,⟨(R u116 Z1863 116),Z5580,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2485 112),Z6590,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3560,(R Z7141 u119 119),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3654,(R Z7188 u74 74),(R u1 Z43 1)⟩,⟨Z1095,Z4706,Z7832,Z1095⟩,⟨(R Z1923 u97 97),Z5679,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u116 Z2664 116),Z6644,(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨Z342,Z3870,Z7402,Z342⟩,⟨Z1316,Z4957,Z1316,Z1316⟩,⟨(R (R Z2104 u33 33) u57 57),Z5895,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R Z2998 u114 114),Z6793,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z591,Z4174,(R Z7515 u89 89),Z591⟩,⟨(R Z1515 u89 89),Z5176,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2274 112),Z6144,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3182,(R Z6909 u74 74),Z3182,Z3182⟩⟩,⟨⟨(R u75 Z768 75),Z4430,(R Z7629 u119 119),(R u75 Z768 75)⟩,⟨(R u96 Z1650 96),Z5430,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2401,Z6390,Z2401,Z2401⟩,⟨Z3418,(R Z7046 u74 74),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3703,(R Z7212 u74 74),(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1147 u118 118),Z4759,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1978,Z5721,Z1978,Z1978⟩,⟨Z2749,Z6708,Z2749,Z2749⟩⟩,⟨⟨Z379,Z3886,Z7422,Z379⟩,⟨Z1373,Z5061,Z1373,Z1373⟩,⟨(R Z2157 u34 34),Z6002,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3046,Z6815,Z3046,Z3046⟩⟩,⟨⟨Z650,Z4238,Z7543,Z650⟩,⟨(R u96 Z1547 96),Z5218,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2310,(R (R Z6190 u74 74) u89 89),Z2310,Z2310⟩,⟨Z3235,(R Z6948 u89 89),Z3235,Z3235⟩⟩,⟨⟨Z895,Z4502,(R Z7711 u89 89),Z895⟩,⟨Z1770,Z5502,Z1770,Z1770⟩,⟨(R u112 Z2433 112),(R Z6433 u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3458,Z7082,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3762,(R (R (R Z7244 u74 74) u89 89) u119 119),(R Z268 u5 5)⟩,⟨(R (R Z1200 u85 85) u119 119),Z4802,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2016,Z5749,Z2016,Z2016⟩,⟨Z2843,Z6735,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z450 65),Z4038,Z7461,(R u65 Z450 65)⟩,⟨(R u32 Z1420 32),Z5089,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2203,Z6052,Z2203,Z2203⟩,⟨(R u116 Z3093 116),Z6854,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z670,Z4302,Z7565,Z670⟩,⟨(R u32 Z1578 32),Z5261,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2338,(R Z6308 u89 89),Z2338,Z2338⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6969,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4574,(R Z7771 u118 118),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1845 98),Z5541,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u112 Z2473 112),(R Z6525 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3515,Z7105,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3831,(R Z7271 u74 74),(R Z298 u66 66)⟩,⟨(R u96 Z1238 96),Z4858,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2047 48),Z5833,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2958,(R (R Z6759 u74 74) u118 118),Z2958,Z2958⟩⟩,⟨⟨(R u75 Z545 75),Z4110,(R Z7484 u119 119),(R u75 Z545 75)⟩,⟨(R u96 Z1458 96),Z5126,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u75 Z2234 75),Z6111,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3139,(R Z6884 u74 74),Z3139,Z3139⟩⟩,⟨⟨(R Z723 u74 74),Z4366,(R Z7607 u118 118),(R Z723 u74 74)⟩,⟨(R u32 Z1627 32),Z5305,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2360 48),Z6346,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3339,(R Z7011 u118 118),Z3339,Z3339⟩⟩,⟨⟨Z1018,Z4638,(R Z7798 u118 118),Z1018⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5586,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2514 113),Z6599,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3578,Z7145,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨Z157,Z3663,(R Z7194 u74 74),Z157⟩,⟨(R u21 Z1101 21),Z4722,(R Z7847 u118 118),(R u21 Z1101 21)⟩,⟨Z1934,Z5692,Z1934,Z1934⟩,⟨(R u116 Z2674 116),(R (R Z6676 u118 118) u119 119),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R Z349 u67 67),Z3874,(R Z7407 u119 119),(R Z349 u67 67)⟩,⟨Z1348,Z4984,Z1348,Z1348⟩,⟨Z2110,Z5956,Z2110,Z2110⟩,⟨Z3009,Z6799,Z3009,Z3009⟩⟩,⟨⟨Z618,Z4190,(R Z7520 u89 89),Z618⟩,⟨Z1519,Z5186,Z1519,Z1519⟩,⟨(R u112 Z2281 112),(R Z6155 u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3205 u118 118),(R Z6914 u74 74),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4446,(R Z7697 u89 89),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1654 96),Z5456,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2405 48),Z6396,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3436,(R Z7051 u74 74),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3710,(R Z7218 u74 74),(R u65 Z231 65)⟩,⟨(R u21 Z1159 21),Z4763,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1989,Z5730,Z1989,Z1989⟩,⟨(R u50 Z2753 50),Z6717,(R u50 Z2753 50),(R u50 Z2753 50)⟩⟩,⟨⟨Z386,Z3986,(R (R Z7439 u89 89) u118 118),Z386⟩,⟨(R Z1385 u11 11),Z5065,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2165,Z6020,Z2165,Z2165⟩,⟨Z3050,(R Z6831 u89 89),Z3050,Z3050⟩⟩,⟨⟨Z654,Z4254,(R Z7548 u119 119),Z654⟩,⟨(R u96 Z1557 96),Z5227,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2315,(R Z6200 u74 74),Z2315,Z2315⟩,⟨Z3256,(R Z6954 u118 118),Z3256,Z3256⟩⟩,⟨⟨(R u50 Z901 50),Z4522,(R Z7717 u89 89),(R u50 Z901 50)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5521,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2437 112),Z6444,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3464,Z7088,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z276,Z3816,(R Z7257 u74 74),Z276⟩,⟨(R u32 Z1209 32),Z4808,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2025,Z5788,Z2025,Z2025⟩,⟨(R Z2866 u52 52),(R Z6743 u118 118),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z475,Z4054,Z7466,Z475⟩,⟨(R u32 Z1430 32),Z5097,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2218,Z6070,Z2218,Z2218⟩,⟨Z3105,Z6860,Z3105,Z3105⟩⟩,⟨⟨Z678,Z4318,(R (R Z7583 u89 89) u118 118),Z678⟩,⟨(R u32 Z1582 32),Z5265,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2342,Z6318,Z2342,Z2342⟩,⟨Z3320,(R Z6985 u89 89),Z3320,Z3320⟩⟩,⟨⟨Z984,Z4590,Z7775,Z984⟩,⟨(R u116 Z1850 116),Z5562,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2477 112),(R Z6532 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3522,(R Z7121 u89 89),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z309,Z3855,(R Z7276 u74 74),Z309⟩,⟨(R u96 Z1245 96),Z4894,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2061 112),Z5849,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u50 Z2964 50),(R Z6763 u74 74),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨(R u75 Z554 75),Z4126,Z7488,(R u75 Z554 75)⟩,⟨(R u21 Z1477 21),Z5139,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2243 48),Z6117,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3150,(R Z6890 u89 89),Z3150,Z3150⟩⟩,⟨⟨Z740,Z4382,Z7611,Z740⟩,⟨(R u32 Z1633 32),Z5312,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2364 48),Z6352,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3378,Z7020,Z3378,Z3378⟩⟩,⟨⟨(R u116 Z1025 116),Z4658,(R Z7809 u118 118),(R u116 Z1025 116)⟩,⟨Z1901,Z5603,Z1901,Z1901⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),(R Z6613 u119 119),(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩,⟨Z3614,Z7150,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3619,(R (R Z7163 u118 118) u119 119),(R u65 Z31 65)⟩,⟨(R u116 Z1035 116),Z4678,Z7817,(R u116 Z1035 116)⟩,⟨Z1912,Z5649,Z1912,Z1912⟩,⟨(R u116 (R u113 Z2604 113) 116),Z6624,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3861,(R (R Z7286 u74 74) u118 118),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4906,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2071 112),Z5864,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2985,Z6785,Z2985,Z2985⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z4146,(R Z7496 u118 118),(R u75 (R Z563 u67 67) 75)⟩,⟨Z1485,Z5146,Z1485,Z1485⟩,⟨(R u48 Z2254 48),(R Z6127 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3155,Z6898,Z3155,Z3155⟩⟩,⟨⟨(R u75 Z761 75),Z4402,Z7617,(R u75 Z761 75)⟩,⟨(R u96 Z1643 96),Z5417,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2385 112),Z6368,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3393,(R Z7031 u119 119),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z184,Z3672,(R Z7202 u74 74),Z184⟩,⟨Z1133,Z4740,Z7852,Z1133⟩,⟨(R u98 Z1955 98),Z5702,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z6688 u118 118),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z356,Z3879,Z7414,Z356⟩,⟨(R (R Z1357 u74 74) u89 89),Z5032,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R Z2133 u97 97),Z5970,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3031,Z6805,Z3031,Z3031⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4210,(R Z7535 u119 119),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1530 32),Z5208,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2300,Z6162,Z2300,Z2300⟩,⟨Z3222,(R Z6935 u89 89),Z3222,Z3222⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4466,(R Z7703 u89 89),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u98 Z1749 98),Z5473,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 Z2410 48),Z6414,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3447,Z7073,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z258,Z3735,(R Z7224 u74 74),Z258⟩,⟨Z1180,Z4773,Z1180,Z1180⟩,⟨Z1996,Z5742,Z1996,Z1996⟩,⟨Z2797,Z6724,Z2797,Z2797⟩⟩,⟨⟨Z400,Z4006,Z7453,Z400⟩,⟨(R u75 Z1405 75),Z5070,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u98 Z2179 98),(R Z6035 u74 74),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R Z3077 u52 52),(R Z6837 u89 89),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z663,Z4274,(R Z7558 u118 118),Z663⟩,⟨Z1570,Z5236,Z1570,Z1570⟩,⟨Z2330,(R Z6226 u74 74),Z2330,Z2330⟩,⟨Z3264,(R Z6960 u89 89),Z3264,Z3264⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4542,(R (R Z7727 u89 89) u119 119),(R (R Z932 u66 66) u114 114)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5531,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u48 Z2460 48),(R Z6504 u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3501,(R Z7096 u89 89),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z287,Z3824,(R Z7263 u74 74),Z287⟩,⟨(R u32 Z1218 32),Z4822,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2030,Z5807,Z2030,Z2030⟩,⟨(R u113 Z2927 113),(R Z6749 u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z481 u9 9),Z4074,Z7472,(R Z481 u9 9)⟩,⟨(R u96 Z1445 96),Z5111,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2227,(R Z6088 u119 119),Z2227,Z2227⟩,⟨(R (R Z3127 u53 53) u57 57),Z6866,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z695,Z4338,Z7597,Z695⟩,⟨(R u96 Z1603 96),Z5288,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2347,(R Z6332 u118 118),Z2347,Z2347⟩,⟨Z3326,(R Z6991 u89 89),Z3326,Z3326⟩⟩,⟨⟨Z990,Z4610,(R Z7788 u118 118),Z990⟩,⟨(R u116 (R u98 Z1858 98) 116),Z5576,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨(R u112 Z2482 112),(R Z6584 u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3555,(R Z7127 u89 89),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3647,(R Z7168 u119 119),(R u1 Z38 1)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4694,(R Z7826 u118 118),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1919 u97 97),Z5659,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u113 Z2617 113),(R Z6638 u119 119),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z336,Z3866,(R Z7291 u74 74),Z336⟩,⟨Z1310,Z4924,Z1310,Z1310⟩,⟨Z2079,Z5871,Z2079,Z2079⟩,⟨(R Z2994 u114 114),Z6790,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z580,Z4162,Z7500,Z580⟩,⟨Z1508,Z5163,Z1508,Z1508⟩,⟨(R u48 Z2261 48),Z6138,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3163,(R Z6904 u74 74),Z3163,Z3163⟩⟩,⟨⟨Z765,Z4418,(R Z7626 u118 118),Z765⟩,⟨(R u96 Z1647 96),Z5426,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2389 112),(R Z6384 u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3399,(R Z7040 u74 74),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3684,(R Z7208 u74 74),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1144 u85 85) u118 118),Z4755,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u98 Z1968 98),Z5707,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u50 Z2746 50),(R Z6700 u119 119),(R u50 Z2746 50),(R u50 Z2746 50)⟩⟩,⟨⟨Z374,Z3883,(R Z7419 u119 119),Z374⟩,⟨Z1362,Z5058,Z1362,Z1362⟩,⟨Z2140,Z5994,Z2140,Z2140⟩,⟨Z3042,Z6811,Z3042,Z3042⟩⟩,⟨⟨Z645,Z4226,Z7539,Z645⟩,⟨(R u32 Z1534 32),Z5213,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2306,(R Z6178 u74 74),Z2306,Z2306⟩,⟨Z3228,Z6944,Z3228,Z3228⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4490,(R (R Z7708 u89 89) u119 119),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5484,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2430 112),Z6422,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3454,(R Z7078 u119 119),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z263,Z3759,(R (R Z7240 u74 74) u89 89),Z263⟩,⟨(R (R Z1197 u85 85) u119 119),Z4783,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2007,Z5746,Z2007,Z2007⟩,⟨(R Z2811 u53 53),Z6730,(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨Z405,Z4026,Z7458,Z405⟩,⟨(R u32 Z1414 32),Z5077,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2192,Z6046,Z2192,Z2192⟩,⟨(R u116 Z3086 116),(R Z6851 u118 118),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z667,Z4290,(R Z7562 u119 119),Z667⟩,⟨(R u32 Z1575 32),Z5258,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2335,Z6300,Z2335,Z2335⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6966 u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z941,Z4562,(R Z7731 u89 89),Z941⟩,⟨Z1818,Z5538,Z1818,Z1818⟩,⟨(R u48 Z2469 48),(R (R Z6520 u89 89) u119 119),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3510,(R Z7102 u118 118),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3828,(R (R Z7268 u74 74) u119 119),(R Z294 u66 66)⟩,⟨(R u96 Z1232 96),Z4851,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2039 48),Z5827,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2942 u89 89),(R Z6755 u74 74),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R u75 Z541 75),Z4094,(R Z7481 u118 118),(R u75 Z541 75)⟩,⟨(R u96 Z1452 96),Z5117,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u75 Z2231 75),(R Z6102 u74 74),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3133,(R Z6878 u119 119),Z3133,Z3133⟩⟩,⟨⟨(R Z719 u74 74),Z4354,Z7602,(R Z719 u74 74)⟩,⟨(R u96 Z1607 96),Z5298,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2351 48),Z6340,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3333,(R Z7005 u119 119),Z3333,Z3333⟩⟩,⟨⟨(R Z1014 u52 52),Z4626,(R Z7792 u119 119),(R Z1014 u52 52)⟩,⟨Z1871,Z5582,Z1871,Z1871⟩,⟨(R u112 Z2487 112),Z6592,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3561,Z7142,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3656,(R Z7189 u74 74),Z141⟩,⟨(R u21 Z1096 21),Z4710,(R (R Z7844 u118 118) u119 119),(R u21 Z1096 21)⟩,⟨Z1924,Z5681,Z1924,Z1924⟩,⟨(R u116 Z2671 116),Z6646,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z346,Z3871,Z7403,Z346⟩,⟨Z1317,Z4971,Z1317,Z1317⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5951,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2999,(R Z6795 u89 89),Z2999,Z2999⟩⟩,⟨⟨(R u75 Z600 75),Z4178,(R (R Z7517 u89 89) u118 118),(R u75 Z600 75)⟩,⟨(R Z1516 u85 85),Z5183,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2275 112),(R Z6152 u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3184,(R Z6910 u74 74),Z3184,Z3184⟩⟩,⟨⟨Z770,Z4434,Z7630,Z770⟩,⟨(R u96 Z1651 96),Z5453,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2402 48),Z6392,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3432,(R (R Z7048 u74 74) u118 118),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3704,(R Z7213 u74 74),(R u65 Z221 65)⟩,⟨Z1148,Z4760,Z1148,Z1148⟩,⟨Z1980,Z5723,Z1980,Z1980⟩,⟨Z2750,Z6710,Z2750,Z2750⟩⟩,⟨⟨Z380,Z3974,(R Z7435 u89 89),Z380⟩,⟨Z1375,Z5062,Z1375,Z1375⟩,⟨Z2159,(R Z6012 u118 118),Z2159,Z2159⟩,⟨Z3047,Z6816,Z3047,Z3047⟩⟩,⟨⟨Z651,Z4242,Z7544,Z651⟩,⟨(R u96 Z1548 96),Z5220,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2312,(R Z6197 u74 74),Z2312,Z2312⟩,⟨Z3236,Z6950,Z3236,Z3236⟩⟩,⟨⟨(R u50 Z896 50),Z4510,(R (R Z7713 u89 89) u118 118),(R u50 Z896 50)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5505,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2434 112),(R Z6434 u119 119),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3460,(R Z7084 u89 89),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3763,(R (R Z7245 u74 74) u89 89),(R Z269 u5 5)⟩,⟨Z1201,Z4804,Z1201,Z1201⟩,⟨Z2018,Z5750,Z2018,Z2018⟩,⟨Z2844,(R Z6737 u89 89),Z2844,Z2844⟩⟩,⟨⟨Z470,Z4042,(R Z7463 u118 118),Z470⟩,⟨(R u32 Z1424 32),Z5091,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2212 u11 11),(R Z6058 u89 89),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3094,Z6855,Z3094,Z3094⟩⟩,⟨⟨Z671,Z4306,Z7566,Z671⟩,⟨(R u32 Z1579 32),Z5262,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2339,Z6314,Z2339,Z2339⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6970,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4578,(R Z7772 u119 119),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1846 98),Z5558,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u112 Z2474 112),(R Z6528 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3517,Z7106,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3832,(R (R Z7273 u74 74) u118 118),(R Z299 u66 66)⟩,⟨(R u96 Z1241 96),Z4871,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2048 48),Z5834,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2959,(R (R Z6760 u74 74) u119 119),Z2959,Z2959⟩⟩,⟨⟨(R u75 Z548 75),Z4114,(R Z7485 u119 119),(R u75 Z548 75)⟩,⟨Z1466,Z5127,Z1466,Z1466⟩,⟨(R u75 Z2235 75),Z6112,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3141,Z6886,Z3141,Z3141⟩⟩,⟨⟨Z724,Z4370,(R Z7608 u119 119),Z724⟩,⟨(R u32 Z1628 32),Z5306,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2361 48),Z6347,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3341,Z7013,Z3341,Z3341⟩⟩,⟨⟨(R u116 Z1019 116),Z4642,(R Z7799 u119 119),(R u116 Z1019 116)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5591,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2515 113),Z6600,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3579,(R Z7147 u118 118),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3665,(R (R Z7197 u74 74) u118 118),Z158⟩,⟨(R u21 Z1102 21),Z4726,(R Z7848 u118 118),(R u21 Z1102 21)⟩,⟨(R Z1946 u34 34),Z5694,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u116 (R Z2675 u114 114) 116),(R Z6678 u118 118),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩⟩,⟨⟨(R Z351 u67 67),Z3875,Z7408,(R Z351 u67 67)⟩,⟨Z1351,Z4986,Z1351,Z1351⟩,⟨Z2113,Z5958,Z2113,Z2113⟩,⟨Z3018,(R Z6801 u118 118),Z3018,Z3018⟩⟩,⟨⟨Z621,Z4194,(R Z7521 u89 89),Z621⟩,⟨(R u32 Z1520 32),Z5189,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2285 112),(R Z6156 u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3207,(R Z6915 u74 74),Z3207,Z3207⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4450,(R Z7698 u89 89),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1655 96),Z5459,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2406 48),Z6398,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3437,(R Z7052 u74 74),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3712,(R Z7219 u74 74),(R u65 Z233 65)⟩,⟨(R u21 Z1160 21),Z4764,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1990,Z5731,Z1990,Z1990⟩,⟨Z2754,Z6718,Z2754,Z2754⟩⟩,⟨⟨Z389,Z3990,(R (R Z7440 u89 89) u119 119),Z389⟩,⟨(R u75 Z1394 75),Z5066,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u98 Z2167 98),Z6022,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3051,(R Z6832 u89 89),Z3051,Z3051⟩⟩,⟨⟨Z657,Z4258,Z7549,Z657⟩,⟨(R u96 Z1558 96),Z5230,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2319,(R Z6202 u74 74),Z2319,Z2319⟩,⟨(R Z3258 u119 119),(R Z6955 u119 119),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u50 Z902 50),Z4526,(R (R (R Z7723 u89 89) u118 118) u119 119),(R u50 Z902 50)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5524,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2453,Z6446,Z2453,Z2453⟩,⟨Z3465,(R Z7090 u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z277,Z3817,(R Z7258 u74 74),Z277⟩,⟨(R u32 Z1210 32),Z4811,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2026 u119 119),Z5791,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u116 Z2885 116),(R Z6744 u119 119),(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z476,Z4058,Z7467,Z476⟩,⟨(R u32 Z1431 32),Z5100,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u75 Z2219 75),Z6072,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3108,Z6861,Z3108,Z3108⟩⟩,⟨⟨Z679,Z4322,(R (R Z7584 u89 89) u119 119),Z679⟩,⟨(R u96 Z1599 96),Z5266,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2343,Z6320,Z2343,Z2343⟩,⟨Z3321,(R (R Z6987 u89 89) u118 118),Z3321,Z3321⟩⟩,⟨⟨(R Z985 u67 67),Z4594,(R Z7777 u118 118),(R Z985 u67 67)⟩,⟨(R u116 Z1852 116),Z5563,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2478 112),Z6570,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3524,(R (R Z7123 u89 89) u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z310,Z3856,(R Z7277 u74 74),Z310⟩,⟨(R u96 Z1247 96),Z4897,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2064 112),Z5852,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2965,Z6779,Z2965,Z2965⟩⟩,⟨⟨(R u75 Z557 75),Z4130,(R Z7490 u89 89),(R u75 Z557 75)⟩,⟨(R u21 Z1480 21),Z5141,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2247 48),Z6118,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3151,Z6892,Z3151,Z3151⟩⟩,⟨⟨(R Z746 u11 11),Z4386,(R Z7613 u118 118),(R Z746 u11 11)⟩,⟨(R u32 Z1634 32),Z5353,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2375 112),(R Z6358 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3384,(R (R Z7027 u118 118) u119 119),Z3384,Z3384⟩⟩,⟨⟨(R u116 Z1028 116),Z4662,(R Z7810 u118 118),(R u116 Z1028 116)⟩,⟨Z1905,Z5605,Z1905,Z1905⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z6614 u119 119),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3615,Z7151,Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41863 ok41863)
