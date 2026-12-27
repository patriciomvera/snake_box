import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s37711 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3293509) (lf 1138821) (lf 1138821)) (node (lf 163831125213227) (lf 954876381639639118) (lf 163831125213227) (lf 163831125213227)) (node (lf 1679437) (lf 1062926485121409036) (lf 1679437) (lf 1679437)) (node (lf 16712081609) (lf 747675606287958030) (lf 16712081609) (lf 16712081609))) (node (node (lf 7526974222789667537028) (lf 3408249) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3691421747) (lf 9372026932528314974224) (lf 3691421747) (lf 3691421747)) (node (lf 16174948559) (lf 141300800765994) (lf 16174948559) (lf 16174948559)) (node (lf 1675407238955171892) (lf 1098968476816916516) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 116558702772356) (lf 1134996726496591896) (lf 116558702772356) (lf 116558702772356)) (node (lf 137451705696443) (lf 7600842279266732589100) (lf 137451705696443) (lf 137451705696443)) (node (lf 14967038151) (lf 630578717978099720) (lf 14967038151) (lf 14967038151)) (node (lf 140204578660539) (lf 107756703334442) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 12819095695) (lf 954857689941966892) (lf 12819095695) (lf 12819095695)) (node (lf 1515681) (lf 9298077849736501100602) (lf 1515681) (lf 1515681)) (node (lf 16980353243) (lf 738667308058443788) (lf 16980353243) (lf 16980353243)) (node (lf 3195149) (lf 9224263857341322543172) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1122313) (lf 3457357) (lf 1122313) (lf 1122313)) (node (lf 130304007577741) (lf 1144031964036055126) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960629963) (lf 1157516374705487908) (lf 130306960629963) (lf 130306960629963)) (node (lf 1639371844329504812) (lf 945833992576712718) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 96217938927759) (lf 3359103) (lf 96217938927759) (lf 96217938927759)) (node (lf 16443220149) (lf 6862900447727854010392) (lf 16443220149) (lf 16443220149)) (node (lf 133605361361107) (lf 111055640870945) (lf 133605361361107) (lf 133605361361107)) (node (lf 69827109511223) (lf 9076707901557701165092) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10330573028833030774792) (lf 963859940924637212) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12685058221) (lf 9371765739143089799212) (lf 12685058221) (lf 12685058221)) (node (lf 14564384969) (lf 9076536749378697986056) (lf 14564384969) (lf 14564384969)) (node (lf 139105067245789) (lf 1062958370958917674) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1315079681447624741) (lf 1135002774548742190) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 117111747322053) (lf 9298140914424935563348) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054815) (lf 76969169731596) (lf 6376054815) (lf 6376054815)) (node (lf 3522841) (lf 9224281872839343685702) (lf 3522841) (lf 3522841)))) (node (node (node (lf 756688309946753156) (lf 3473751) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 34637770711055) (lf 5829855753602429288464) (lf 34637770711055) (lf 34637770711055)) (node (lf 1695823) (lf 1157560355171254308) (lf 1695823) (lf 1695823)) (node (lf 17047617710) (lf 7748542316153569624078) (lf 17047617710) (lf 17047617710))) (node (node (lf 44531361898505) (lf 819744752043212816) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825655861) (lf 6198817663272125448220) (lf 3825655861) (lf 3825655861)) (node (lf 119311307530437) (lf 1157559257807093828) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204310192311) (lf 1098969576328478758) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12550660235) (lf 918823944785068062) (lf 12550660235) (lf 12550660235)) (node (lf 12819325111) (lf 9298086849239174463532) (lf 12819325111) (lf 12819325111)) (node (lf 12765696389844770185298) (lf 882780298319118344) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 14093889002893308837950) (lf 891820483057057842) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 100066833784994) (lf 1080963977066709046) (lf 100066833784994) (lf 100066833784994)) (node (lf 1646665) (lf 141303082745889) (lf 1646665) (lf 1646665)) (node (lf 778321) (lf 1125976880844259340) (lf 778321) (lf 778321)) (node (lf 3260709) (lf 9224434997425697816650) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1207006483456327693) (lf 3342701) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 3288702993) (lf 6715389541134645952528) (lf 3288702993) (lf 3288702993)) (node (lf 122609439662223) (lf 1157536166049300518) (lf 122609439662223) (lf 122609439662223)) (node (lf 16174948529) (lf 7748380198661611896868) (lf 16174948529) (lf 16174948529))) (node (node (lf 7674566190327676371080) (lf 878288798956634136) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16711622837) (lf 9372026939125384740892) (lf 16711622837) (lf 16711622837)) (node (lf 9003002018649834406084) (lf 1157560357721391178) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712114361) (lf 7748524314949199642662) (lf 16712114361) (lf 16712114361))) (node (node (lf 14832345229) (lf 954855490918711336) (lf 14832345229) (lf 14832345229)) (node (lf 466993) (lf 9372026952319524274228) (lf 466993) (lf 466993)) (node (lf 16846119123) (lf 8707809033486695284744) (lf 16846119123) (lf 16846119123)) (node (lf 2105585) (lf 1107996566926999602) (lf 2105585) (lf 2105585))) (node (node (lf 11879653543) (lf 954873083104755784) (lf 11879653543) (lf 11879653543)) (node (lf 14027399305) (lf 1157559253780561928) (lf 14027399305) (lf 14027399305)) (node (lf 1810641) (lf 9076707888363561631756) (lf 1810641) (lf 1810641)) (lf 3391797)))) (node (node (node (node (lf 1597579) (lf 3342663) (lf 1597579) (lf 1597579)) (node (lf 26941055131661) (lf 1135020368882270286) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 738678859104550926) (lf 42336231399437) (lf 42336231399437)) (node (lf 16644964552) (lf 7748380186566983991310) (lf 16644964552) (lf 16644964552))) (node (node (lf 7527046286980976582788) (lf 3506553) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 33538661834789) (lf 6346382606463792283672) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027432081) (lf 141303082745898) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028053) (lf 7453367401470543560740) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12282224793) (lf 756694358065217564) (lf 12282224793) (lf 12282224793)) (node (lf 4094124061) (lf 7527082324569524437036) (lf 4094124061) (lf 4094124061)) (node (lf 1777753) (lf 8707493781512778776584) (lf 1777753) (lf 1777753)) (node (lf 1144052860663316666) (lf 129749620244522) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 270365) (lf 1116987276527599660) (lf 270365) (lf 270365)) (node (lf 2105505) (lf 9298113888429124780108) (lf 2105505) (lf 2105505)) (node (lf 14832803997) (lf 7748371178268217606156) (lf 14832803997) (lf 14832803997)) (node (lf 3162383) (lf 8707809066472044118084) (lf 3162383) (lf 3162383)))) (node (node (node (lf 40134926082057) (lf 3457359) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304812884109) (lf 1144034163059310682) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724033677) (lf 90170758414372) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057627309) (lf 1125977980355887118) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 113810124955787) (lf 3473791) (lf 113810124955787) (lf 113810124955787)) (node (lf 31339772796967) (lf 6641602569237720039448) (lf 31339772796967) (lf 31339772796967)) (node (lf 1089988771796639938) (lf 115459526115378) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 69826975031351) (lf 9076743930354720194596) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1777817) (lf 1080971123422527516) (lf 1777817) (lf 1777817)) (node (lf 16980091053) (lf 7896107278036934131756) (lf 16980091053) (lf 16980091053)) (node (lf 16711885013) (lf 7305658325498614562824) (lf 16711885013) (lf 16711885013)) (node (lf 139105067049149) (lf 945866977925742634) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 99517413531813) (lf 918833290969448500) (lf 99517413531813) (lf 99517413531813)) (node (lf 954873085387358340) (lf 9372062999808240975958) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 14967070935) (lf 945832893065019404) (lf 14967070935) (lf 14967070935)) (node (lf 3473693) (lf 9224317901636362715206) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9597722763) (lf 3539291) (lf 9597722763) (lf 9597722763)) (node (lf 11879702671) (lf 5829873768000938803216) (lf 11879702671) (lf 11879702671)) (node (lf 12322848423588720623630) (lf 91268122492966) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1974385) (lf 9002956941965119864846) (lf 1974385) (lf 1974385))) (node (node (lf 82209907429036952849072136) (lf 927831143100301328) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825639465) (lf 7600770212876601507868) (lf 3825639465) (lf 3825639465)) (node (lf 134705007206611) (lf 909835981346619425) (lf 134705007206611) (lf 134705007206611)) (node (lf 1144050661371592886) (lf 909818389160411174) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 119857371906186) (lf 981874339568369694) (lf 119857371906186) (lf 119857371906186)) (node (lf 12819292335) (lf 8855419034664868462636) (lf 12819292335) (lf 12819292335)) (node (lf 14832853203) (lf 1062924286098292744) (lf 14832853203) (lf 14832853203)) (node (lf 140204578693311) (lf 1098986069003108402) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 31338833174565) (lf 1144021519950659638) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120437257) (lf 738678858701897736) (lf 44535120437257) (lf 44535120437257)) (node (lf 761937) (lf 9002893890470824935436) (lf 761937) (lf 761937)) (node (lf 3424553) (lf 9076861049233799479378) (lf 3424553) (lf 3424553)))) (node (node (node (lf 95117487743115) (lf 3441009) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583703057) (lf 7600833256674315042832) (lf 7583703057) (lf 7583703057)) (node (lf 1712209) (lf 1157540564095877158) (lf 1712209) (lf 1712209)) (node (lf 16846348531) (lf 891802890870800420) (lf 16846348531) (lf 16846348531))) (node (node (lf 679987) (lf 783715955561054232) (lf 679987) (lf 679987)) (node (lf 9150418326558640242840) (lf 6641602572536254922782) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 103367511432038939215151174) (lf 1157559258746617938) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69827377979483) (lf 9224263840848648126502) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 14832607389) (lf 1116985077504344104) (lf 14832607389) (lf 14832607389)) (node (lf 1056817) (lf 9297996782744185028662) (lf 1056817) (lf 1056817)) (node (lf 6241869909) (lf 9076897037348888281096) (lf 6241869909) (lf 6241869909)) (node (lf 3350935) (lf 1108000964973576242) (lf 3350935) (lf 3350935))) (node (node (lf 97318121808009) (lf 1135017068199903304) (lf 97318121808009) (lf 97318121808009)) (node (lf 50033081294923) (lf 1157503178955145228) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105561) (lf 9224317869750525509644) (lf 2105561) (lf 2105561)) (lf 3350935)))) (node (node (node (node (lf 11074084997) (lf 3539273) (lf 11074084997) (lf 11074084997)) (node (lf 33538124898317) (lf 1117009266760155220) (lf 33538124898317) (lf 33538124898317)) (node (lf 100344827939109294114947084) (lf 88520215904270) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136355549610152) (lf 891790796242894862) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 43433863553039) (lf 3309947) (lf 43433863553039) (lf 43433863553039)) (node (lf 93091568025198314593337380) (lf 7526974227183351070744) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8855378520966094717072) (lf 141303753916458) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1135043461982863572) (lf 7453376408669798318116) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12215107736) (lf 819744752848519196) (lf 12215107736) (lf 12215107736)) (node (lf 8389107765) (lf 8043591158634331406380) (lf 8389107765) (lf 8389107765)) (node (lf 5973401625) (lf 9002650693891923230728) (lf 5973401625) (lf 5973401625)) (node (lf 68727732084845) (lf 891820483057057834) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319069) (lf 837765199141748782) (lf 1319069) (lf 1319069)) (node (lf 1663171) (lf 9150666036628746534988) (lf 1663171) (lf 1663171)) (node (lf 9298154428528259072156) (lf 747674506776330252) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3440913) (lf 9003074065242245660740) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1188989886728962057) (lf 3391829) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1062952877965025420) (lf 1144046257687216240) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 130305886822541) (lf 1157533966891794468) (lf 130305886822541) (lf 130305886822541)) (node (lf 131957301805228) (lf 9076680867865308987406) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 927828394321764490) (lf 878285499884830736) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 135802102669479) (lf 7895981166252251250712) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972369477) (lf 141303619682354) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775538391) (lf 9076897052742051069988) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 12416393353) (lf 756694358199435294) (lf 12416393353) (lf 12416393353)) (node (lf 4228341815) (lf 9298059827641410191404) (lf 4228341815) (lf 4228341815)) (node (lf 16711884953) (lf 9076545756577952743432) (lf 16711884953) (lf 16711884953)) (node (lf 9445872513900345131196) (lf 1062964968028782634) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 774711505958748292) (lf 981883685752750132) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5302198343) (lf 9298276025712291807322) (lf 5302198343) (lf 5302198343)) (node (lf 14967038159) (lf 1125976880844193804) (lf 14967038159) (lf 14967038159)) (node (lf 3408159) (lf 9076897071433748742214) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13624270987) (lf 3440993) (lf 13624270987) (lf 13624270987)) (node (lf 12819226767) (lf 9371648630159615164432) (lf 12819226767) (lf 12819226767)) (node (lf 14027448519) (lf 91268122558502) (lf 14027448519) (lf 14027448519)) (node (lf 1657395039200477232) (lf 9224434964440348983310) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 114908697059469) (lf 1080953530431176720) (lf 114908697059469) (lf 114908697059469)) (node (lf 8120639529) (lf 6641602571436743295004) (lf 8120639529) (lf 8120639529)) (node (lf 16443416787) (lf 945864784204152902) (lf 16443416787) (lf 16443416787)) (node (lf 113643749955258445950812216) (lf 1107976775717503014) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1286173) (lf 1144003926154002462) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 9298276000423524368428) (lf 17114325167) (lf 17114325167)) (node (lf 122610245066955) (lf 7748515291257270468616) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105473) (lf 945864778902454322) (lf 2105473) (lf 2105473))) (node (node (lf 31338833158153) (lf 954865386523361338) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490512069) (lf 88519813185544) (lf 13490512069) (lf 13490512069)) (node (lf 663585) (lf 7748524300655548481548) (lf 663585) (lf 663585)) (node (lf 3244331) (lf 9224480037820018114642) (lf 3244331) (lf 3244331)))) (node (node (node (lf 112711552835723) (lf 3178869) (lf 112711552835723) (lf 112711552835723)) (node (lf 16174686383) (lf 9150359758868735950864) (lf 16174686383) (lf 16174686383)) (node (lf 5436465169) (lf 3355787297) (lf 5436465169) (lf 5436465169)) (node (lf 2007157) (lf 1098968476816850980) (lf 2007157) (lf 2007157))) (node (node (lf 12147957893) (lf 878304192119652376) (lf 12147957893) (lf 12147957893)) (node (lf 67624193450035) (lf 9372026940224896368670) (lf 67624193450035) (lf 67624193450035)) (node (lf 135804250415315) (lf 1157559260491448428) (lf 135804250415315) (lf 135804250415315)) (node (lf 1702428837122097210) (lf 9076707902657212792870) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1288081174635479071) (lf 810742501865848876) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 1564849) (lf 9298077847537477845046) (lf 1564849) (lf 1564849)) (node (lf 6241820749) (lf 639588116256112652) (lf 6241820749) (lf 6241820749)) (node (lf 3514795) (lf 1126029657402867762) (lf 3514795) (lf 3514795))) (node (node (lf 11342749833) (lf 954875282128011340) (lf 11342749833) (lf 11342749833)) (node (lf 120410416455883) (lf 76974471331852) (lf 120410416455883) (lf 120410416455883)) (node (lf 9445732885817342951584) (lf 9076897039547911536652) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3473729)))) (node (node (node (node (lf 13221601413) (lf 3260747) (lf 13221601413) (lf 13221601413)) (node (lf 59926403915789) (lf 1080981569252753494) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082829) (lf 1157540562485264398) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129722466349) (lf 1107963581577904142) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1216014783430770703) (lf 3441021) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 134702591025317) (lf 9297861658262689251352) (lf 134702591025317) (lf 134702591025317)) (node (lf 6107619411) (lf 141300398063666) (lf 6107619411) (lf 6107619411)) (node (lf 1135043461982617780) (lf 9076689887159191650340) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 14362787998) (lf 918823944650850332) (lf 14362787998) (lf 14362787998)) (node (lf 12685107381) (lf 9371756731943835041836) (lf 12685107381) (lf 12685107381)) (node (lf 8120901705) (lf 738665109035188232) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792889672658288700) (lf 1098986069003108394) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1368227) (lf 954858789453594670) (lf 1368227) (lf 1368227)) (node (lf 1459212463857270853) (lf 9372062994310682837068) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523604059) (lf 7453232280287582666764) (lf 8523604059) (lf 8523604059)) (node (lf 3408153) (lf 9224480030123436720196) (lf 3408153) (lf 3408153)))) (node (node (node (lf 92919001391241) (lf 3539285) (lf 92919001391241) (lf 92919001391241)) (node (lf 26941189349391) (lf 1144050657881211000) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707800064226900869260) (lf 1157540563961659428) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114734767) (lf 8707754993589701623822) (lf 17114734767) (lf 17114734767))) (node (node (lf 9346855575561) (lf 774708755769425936) (lf 9346855575561) (lf 9346855575561)) (node (lf 16577454263) (lf 9371864807339775852568) (lf 16577454263) (lf 16577454263)) (node (lf 64327672045637) (lf 1157533969039278148) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775308983) (lf 891803990382428198) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14698143901) (lf 819744752982736926) (lf 14698143901) (lf 14698143901)) (node (lf 4228309023) (lf 9150503889449974857772) (lf 4228309023) (lf 4228309023)) (node (lf 67626206978123) (lf 1062924286098227208) (lf 67626206978123) (lf 67626206978123)) (node (lf 2089087) (lf 1099008059235991594) (lf 2089087) (lf 2089087))) (node (node (lf 3154452519) (lf 1144013272338382900) (lf 3154452519) (lf 3154452519)) (node (lf 963883583378350274) (lf 9372081028500401651824) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 14966972575) (lf 945832893065084940) (lf 14966972575) (lf 14966972575)) (node (lf 3522847) (lf 9002956974950468698186) (lf 3522847) (lf 3522847)))) (node (node (node (lf 42333143965709) (lf 3539297) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288719401) (lf 6420223621556246741008) (lf 3288719401) (lf 3288719401)) (node (lf 113813078204559) (lf 891803996489564198) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175177905) (lf 747687701452734500) (lf 16175177905) (lf 16175177905))) (node (node (lf 114908697043081) (lf 1144003925214478352) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416639129) (lf 7822338307344378200092) (lf 12416639129) (lf 12416639129)) (node (lf 134705007206597) (lf 1157559257941311558) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775554777) (lf 7748515307749944885286) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1286285) (lf 819747502097350696) (lf 1286285) (lf 1286285)) (node (lf 516129) (lf 9371765743541136310324) (lf 516129) (lf 516129)) (node (lf 14967070923) (lf 9002902895471056437256) (lf 14967070923) (lf 14967070923)) (node (lf 1056881) (lf 1126008766681628722) (lf 1056881) (lf 1056881))) (node (node (lf 101716168335525) (lf 1135009371618508858) (lf 101716168335525) (lf 101716168335525)) (node (lf 13490512009) (lf 1157532865501102088) (lf 13490512009) (lf 13490512009)) (node (lf 1827025) (lf 9224263826554996965388) (lf 1827025) (lf 1827025)) (lf 3391789))) (node (node (node (lf 112711552868493) (lf 3228023) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879653521) (lf 9297969740255699828752) (lf 11879653521) (lf 11879653521)) (node (lf 5436416017) (lf 141300398063658) (lf 5436416017) (lf 5436416017)) (node (lf 68727329169461) (lf 891802890870865956) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14295474309) (lf 963859940656201752) (lf 14295474309) (lf 14295474309)) (node (lf 11585104751533025091634) (lf 9371765736944066543656) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14967038163) (lf 1157562559697469558) (lf 14967038163) (lf 14967038163)) (node (lf 140204713140411) (lf 9224317884044176670758) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1826975) (lf 900814494413422636) (lf 1826975) (lf 1826975)) (node (lf 1548465) (lf 9372026953419035902006) (lf 1548465) (lf 1548465)) (node (lf 6241755165) (lf 8707502790911056789516) (lf 6241755165) (lf 6241755165)) (node (lf 3227913) (lf 7453376426261984362564) (lf 3227913) (lf 3227913))) (node (node (lf 32438747504683) (lf 1117004868713644108) (lf 32438747504683) (lf 32438747504683)) (node (lf 8043708269824413548682) (lf 882794047046451212) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16241934498) (lf 7305649321597894688782) (lf 16241934498) (lf 16241934498)) (lf 3178821))))) (node (node (node (node (node (lf 1335429) (lf 3342661) (lf 1335429) (lf 1335429)) (node (lf 163831125229611) (lf 963883580894396494) (lf 163831125229611) (lf 163831125229611)) (node (lf 44535388921925) (lf 1157554856002420748) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712081577) (lf 747675606824828942) (lf 16712081577) (lf 16712081577))) (node (node (lf 7527046280383705464964) (lf 3424633) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959857203) (lf 9372062961325334003728) (lf 3959857203) (lf 3959857203)) (node (lf 14027448465) (lf 115454224187425) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028083) (lf 1107975676205875236) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 116560313417880) (lf 1144003925751349272) (lf 116560313417880) (lf 116560313417880)) (node (lf 1548349) (lf 6715425585324827770924) (lf 1548349) (lf 1548349)) (node (lf 16577716439) (lf 7231754255613330292744) (lf 16577716439) (lf 16577716439)) (node (lf 138005018534075) (lf 108856349179946) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 14966841503) (lf 963864889196724268) (lf 14966841503) (lf 14966841503)) (node (lf 2105529) (lf 9372026955618059157562) (lf 2105529) (lf 2105529)) (node (lf 14832853149) (lf 7231862344203410636812) (lf 14832853149) (lf 14832853149)) (node (lf 3244301) (lf 7748542345840383574084) (lf 3244301) (lf 3244301)))) (node (node (node (lf 22541666230281) (lf 3359055) (lf 22541666230281) (lf 22541666230281)) (node (lf 103915460010125) (lf 1080983768276009050) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849485) (lf 90162772344865) (lf 121509793849485) (lf 121509793849485)) (node (lf 1639378441399271468) (lf 1062927584633176078) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 113810124972175) (lf 3383707) (lf 113810124972175) (lf 113810124972175)) (node (lf 16443154597) (lf 7379409281792660979736) (lf 16443154597) (lf 16443154597)) (node (lf 133605361377491) (lf 111061479538738) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147479) (lf 9224281854147646013476) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330573028833030774792) (lf 963877533110681628) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12685058205) (lf 7379535393577343860780) (lf 12685058205) (lf 12685058205)) (node (lf 16711885015) (lf 747672307753074696) (lf 16711885015) (lf 16711885015)) (node (lf 139105067245757) (lf 1098987168514752554) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 160531650773029) (lf 1144009973803499566) (lf 160531650773029) (lf 160531650773029)) (node (lf 112713432342661) (lf 9372026969911710318676) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523604047) (lf 882782497342308364) (lf 8523604047) (lf 8523604047)) (node (lf 3375389) (lf 8707809067571555745862) (lf 3375389) (lf 3375389)))) (node (node (node (lf 900803498022609028) (lf 3359067) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11142112670088899641358) (lf 6346364587667236257808) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 44535523139599) (lf 1125990077601628196) (lf 44535523139599) (lf 44535523139599)) (node (lf 16107815086) (lf 8707773007988211138574) (lf 16107815086) (lf 16107815086))) (node (node (lf 26939175837705) (lf 837759150552727568) (lf 26939175837705) (lf 26939175837705)) (node (lf 3825655849) (lf 6346391615862070296604) (lf 3825655849) (lf 3825655849)) (node (lf 134704738771155) (lf 1107993268392067105) (lf 134704738771155) (lf 134704738771155)) (node (lf 1144050661371822294) (lf 1107976775717437478) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 14698143883) (lf 927831144039825438) (lf 14698143883) (lf 14698143883)) (node (lf 12819325103) (lf 9150539918246993887276) (lf 12819325103) (lf 12819325103)) (node (lf 12765696389844770185290) (lf 891787497708077064) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 17114816759) (lf 909834881834975282) (lf 17114816759) (lf 17114816759))) (node (node (lf 100067236438178) (lf 1116992774085738550) (lf 100067236438178) (lf 100067236438178)) (node (lf 44535120453701) (lf 141303619682337) (lf 44535120453701) (lf 44535120453701)) (node (lf 1056863) (lf 7453367388276404027404) (lf 1056863) (lf 1056863)) (node (lf 3309861) (lf 9076897073632771997770) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1207006484530069517) (lf 3285391) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 7583703085) (lf 6862963493724590800912) (lf 7583703085) (lf 7583703085)) (node (lf 13893165199) (lf 945847186716147745) (lf 13893165199) (lf 13893165199)) (node (lf 16577896691) (lf 8707610890496253411364) (lf 16577896691) (lf 16577896691))) (node (node (lf 7674638256168252850316) (lf 756694357796782104) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416524441) (lf 9372062967922403770396) (lf 12416524441) (lf 12416524441)) (node (lf 1761367) (lf 1157562556744679498) (lf 1761367) (lf 1761367)) (node (lf 136905641107641) (lf 8707755006783841157158) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14832607389) (lf 963862690173468712) (lf 14832607389) (lf 14832607389)) (node (lf 466977) (lf 9372062981116543303732) (lf 466977) (lf 466977)) (node (lf 16846119115) (lf 9002956938666584981512) (lf 16846119115) (lf 16846119115)) (node (lf 3187075) (lf 1126010965704917042) (lf 3187075) (lf 3187075))) (node (node (lf 101716168335497) (lf 963880282359513160) (lf 101716168335497) (lf 101716168335497)) (node (lf 14564270217) (lf 1157560353292206088) (lf 14564270217) (lf 14564270217)) (node (lf 2105565) (lf 8707809035685718540300) (lf 2105565) (lf 2105565)) (lf 3424565)))) (node (node (node (node (lf 106663500660868) (lf 3424585) (lf 106663500660868) (lf 106663500660868)) (node (lf 33538124898341) (lf 1144027565989544014) (lf 33538124898341) (lf 33538124898341)) (node (lf 59928551710733) (lf 1157515273717448718) (lf 59928551710733) (lf 59928551710733)) (node (lf 16644964520) (lf 9002758783581515202574) (lf 16644964520) (lf 16644964520))) (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (node (lf 64324987412517) (lf 6420169582758764707864) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948553) (lf 134148203560993) (lf 16174948553) (lf 16174948553)) (node (lf 139104933028021) (lf 7748515306650433257508) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14429708441) (lf 774708756574732316) (lf 14429708441) (lf 14429708441)) (node (lf 8389107771) (lf 7600869300864496861228) (lf 8389107771) (lf 8389107771)) (node (lf 5973401685) (lf 9076428662987640897544) (lf 5973401685) (lf 5973401685)) (node (lf 1135045111048782010) (lf 134148203626538) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 270361) (lf 1135001675037114412) (lf 270361) (lf 270361)) (node (lf 9445588753034933305504) (lf 9371900864724097204300) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353229) (lf 8707601870102859120652) (lf 16980353229) (lf 16980353229)) (node (lf 3211535) (lf 9002956971651933814852) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1188972293469110281) (lf 3539279) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 846773498580074636) (lf 1117024659922944112) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 130306155323533) (lf 141298250432548) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127393965) (lf 7305793436785970806798) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 113811198697611) (lf 3506559) (lf 113811198697611) (lf 113811198697611)) (node (lf 34638307680295) (lf 7379472332187444281368) (lf 34638307680295) (lf 34638307680295)) (node (lf 1089990970819895490) (lf 141301337702450) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 7986667575) (lf 9224317882944665042980) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416393353) (lf 1116982328255512604) (lf 12416393353) (lf 12416393353)) (node (lf 16980091037) (lf 8043681230626878980140) (lf 16980091037) (lf 16980091037)) (node (lf 14564368537) (lf 7453232278088559411208) (lf 14564368537) (lf 14564368537)) (node (lf 139104664527069) (lf 1062960569982205994) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 95119098552453) (lf 927840490224205876) (lf 95119098552453) (lf 95119098552453)) (node (lf 954875284410613892) (lf 9372081014206750490710) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 14967070927) (lf 1062926485121482764) (lf 14967070927) (lf 14967070927)) (node (lf 3490077) (lf 9003074066341757288518) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1155211) (lf 3318163) (lf 1155211) (lf 1155211)) (node (lf 105015105872015) (lf 6198808649475800924176) (lf 105015105872015) (lf 105015105872015)) (node (lf 12322848423588720590862) (lf 141298384584742) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1657395039200706640) (lf 9076743918260092289038) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 82209907429036952849055752) (lf 954852740864573456) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825639449) (lf 7895918118056491204636) (lf 3825639449) (lf 3825639449)) (node (lf 14832804051) (lf 909835987185123398) (lf 14832804051) (lf 14832804051)) (node (lf 1144050111280234678) (lf 945847186716246054) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 119859250970780) (lf 1080953531370700830) (lf 119859250970780) (lf 119859250970780)) (node (lf 12819292319) (lf 9298140892434703007788) (lf 12819292319) (lf 12819292319)) (node (lf 138003542139083) (lf 1098953083654127624) (lf 138003542139083) (lf 138003542139083)) (node (lf 17114783967) (lf 1107993268392067122) (lf 17114783967) (lf 17114783967))) (node (node (lf 22542605918217) (lf 900822190994817082) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166948361) (lf 747686057956655112) (lf 48933166948361) (lf 48933166948361)) (node (lf 729169) (lf 9076680866765797359628) (lf 729169) (lf 729169)) (node (lf 3506473) (lf 9224435001823744327762) (lf 3506473) (lf 3506473)))) (node (node (node (lf 112709673787531) (lf 3457393) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879702701) (lf 7895981161854204739600) (lf 11879702701) (lf 11879702701)) (node (lf 5436465229) (lf 1157554857747251238) (lf 5436465229) (lf 5436465229)) (node (lf 16577880275) (lf 909817289648717860) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537345157) (lf 878297595049787416) (lf 10537345157) (lf 10537345157)) (node (lf 1531963) (lf 7527046288075924013086) (lf 1531963) (lf 1531963)) (node (lf 12618104422856315822162) (lf 1108000964973576225) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 69827377979451) (lf 7748542329347709157414) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 121508719730829) (lf 1134999476013858856) (lf 121508719730829) (lf 121508719730829)) (node (lf 96718788214909369626001440) (lf 9371783759039157452854) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869901) (lf 9224479997138087886856) (lf 6241869901) (lf 6241869901)) (node (lf 3416479) (lf 1126015363751493682) (lf 3416479) (lf 3416479))) (node (node (lf 11879653541) (lf 1135017070347386952) (lf 11879653541) (lf 11879653541)) (node (lf 181424653697099) (lf 738667307118895116) (lf 181424653697099) (lf 181424653697099)) (node (lf 1777825) (lf 9003074034455920082956) (lf 1777825) (lf 1777825)) (lf 3375425)))) (node (node (node (node (lf 13221568645) (lf 3162443) (lf 13221568645) (lf 13221568645)) (node (lf 59927477723179) (lf 1135023665269669972) (lf 59927477723179) (lf 59927477723179)) (node (lf 100344827939109294114897932) (lf 78073983025166) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941613) (lf 909805195020812302) (lf 1941613) (lf 1941613))) (node (node (lf 43433863667727) (lf 3375485) (lf 43433863667727) (lf 43433863667727)) (node (lf 11363716799950966136882) (lf 7600761203478323494936) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1728595) (lf 137447141097505) (lf 1728595) (lf 1728595)) (node (lf 1135043461982863540) (lf 7748524313849688014884) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14362591384) (lf 837759151358033948) (lf 14362591384) (lf 14362591384)) (node (lf 4094009373) (lf 8855247897879028072492) (lf 4094009373) (lf 4094009373)) (node (lf 5973385289) (lf 9224011622776840503304) (lf 5973385289) (lf 5973385289)) (node (lf 68727329366077) (lf 909834881834975274) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319065) (lf 900815593925050414) (lf 1319065) (lf 1319065)) (node (lf 1728707) (lf 9298239989218691383372) (lf 1728707) (lf 1728707)) (node (lf 1826911) (lf 747674507313201164) (lf 1826911) (lf 1826911)) (node (lf 3457297) (lf 9076861041537218084932) (lf 3457297) (lf 3457297)))) (node (node (node (lf 84122371432581) (lf 3424597) (lf 84122371432581) (lf 84122371432581)) (node (lf 1062952877763625100) (lf 1144046259834699888) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306960629901) (lf 909817295487451172) (lf 130306960629901) (lf 130306960629901)) (node (lf 138554371571884) (lf 9224254820455253835790) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 927837190414786698) (lf 734172510832263184) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16577405111) (lf 8043555118842196099096) (lf 16577405111) (lf 16577405111)) (node (lf 51132995625029) (lf 135250735710258) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775538359) (lf 9224480012531250675748) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 14563877001) (lf 774708756708950046) (lf 14563877001) (lf 14563877001)) (node (lf 4228341807) (lf 7600977387255553949740) (lf 4228341807) (lf 4228341807)) (node (lf 9150562459341049888920) (lf 74770146476040) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9445872513900345000124) (lf 1098993765584617514) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 810740302977712260) (lf 1080962877555081268) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5839069255) (lf 9372063002007264231514) (lf 5839069255) (lf 5839069255)) (node (lf 17114587351) (lf 882782497342373900) (lf 17114587351) (lf 17114587351)) (node (lf 3440927) (lf 9224471024023693590598) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1663115) (lf 3473761) (lf 1663115) (lf 1663115)) (node (lf 855780697969049742) (lf 6198817656675055681552) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448463) (lf 882796797234806822) (lf 14027448463) (lf 14027448463)) (node (lf 13577380161132188794928) (lf 9076897040647423164430) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 114908697059465) (lf 1116982327450206224) (lf 114908697059465) (lf 114908697059465)) (node (lf 8120639513) (lf 7379472334386467536924) (lf 8120639513) (lf 8120639513)) (node (lf 134704738771141) (lf 945864782056669254) (lf 134704738771141) (lf 134704738771141)) (node (lf 13872528070710259286072) (lf 1125991174495420454) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1279055281669775372) (lf 774711505823563816) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 17114325151) (lf 9372062976718496792620) (lf 17114325151) (lf 17114325151)) (node (lf 138003676356819) (lf 9224254817156718952456) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056895) (lf 1062958370958917682) (lf 1056895) (lf 1056895))) (node (node (lf 10920724719606218145800) (lf 963872585778118714) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 110514274869385) (lf 74770146402312) (lf 110514274869385) (lf 110514274869385)) (node (lf 106390194915959185433296928) (lf 8707754992490189996044) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3260715) (lf 9224471044914414518380) (lf 3260715) (lf 3260715)))) (node (node (node (lf 112709673787525) (lf 3277173) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879686313) (lf 9297933711458680799248) (lf 11879686313) (lf 11879686313)) (node (lf 5436448841) (lf 10804936746) (lf 5436448841) (lf 5436448841)) (node (lf 68727597867093) (lf 1107975676205809700) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14295441541) (lf 900809545872900120) (lf 14295441541) (lf 14295441541)) (node (lf 67624193450027) (lf 9372062969021915398174) (lf 67624193450027) (lf 67624193450027)) (node (lf 14564384979) (lf 1157560360003092588) (lf 14564384979) (lf 14564384979)) (node (lf 1702429936633724986) (lf 8707809049979369701414) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 10551960982613844549646) (lf 878300894926897196) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1564833) (lf 9371864823832450269238) (lf 1564833) (lf 1564833)) (node (lf 8389369941) (lf 7231763265011608305676) (lf 8389369941) (lf 8389369941)) (node (lf 3547567) (lf 1108019656671526962) (lf 3547567) (lf 3547567))) (node (node (lf 11879653513) (lf 963882481382768716) (lf 11879653513) (lf 11879653513)) (node (lf 113813212455051) (lf 141296639754252) (lf 113813212455051) (lf 113813212455051)) (node (lf 1990851) (lf 9224479999337111142412) (lf 1990851) (lf 1990851)) (lf 3506497)))) (node (node (node (node (lf 1351813) (lf 3293515) (lf 1351813) (lf 1351813)) (node (lf 90673421238059478307602444) (lf 1117010366271782998) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793849541) (lf 1157554856136638478) (lf 121509793849541) (lf 121509793849541)) (node (lf 68726792233005) (lf 882783596854001678) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 87420906365067) (lf 3473789) (lf 87420906365067) (lf 87420906365067)) (node (lf 16443187381) (lf 6346391613663047041048) (lf 16443187381) (lf 16443187381)) (node (lf 1522266157846528083) (lf 108856349179937) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 2023543) (lf 9224263839749136498724) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 927831143905607708) (lf 1253401) (lf 1253401)) (node (lf 12685107373) (lf 8855256905078282829868) (lf 12685107373) (lf 12685107373)) (node (lf 5973286937) (lf 7305649318299359805448) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792889672121417788) (lf 1107993268392067114) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1351717) (lf 963865988708352046) (lf 1351717) (lf 1351717)) (node (lf 178125984563269) (lf 9372081008709192351820) (lf 178125984563269) (lf 178125984563269)) (node (lf 6376087583) (lf 7748380185467472363532) (lf 6376087583) (lf 6376087583)) (node (lf 3424537) (lf 7748542346939895201862) (lf 3424537) (lf 3424537)))) (node (node (node (lf 110511187435657) (lf 3359063) (lf 110511187435657) (lf 110511187435657)) (node (lf 34637770743847) (lf 1144052854756982908) (lf 34637770743847) (lf 34637770743847)) (node (lf 8707854109071898132620) (lf 1062939679260966945) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16174932143) (lf 9002902898769591320590) (lf 16174932143) (lf 16174932143))) (node (node (lf 26939175854093) (lf 783715955024183312) (lf 26939175854093) (lf 26939175854093)) (node (lf 16577388711) (lf 9372026936926361485336) (lf 16577388711) (lf 16577388711)) (node (lf 12544200349672429731908) (lf 945863684692525124) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 140204310421719) (lf 909818389160345638) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12550643851) (lf 837759151492251678) (lf 12550643851) (lf 12550643851)) (node (lf 8523341879) (lf 9298077842039919706156) (lf 8523341879) (lf 8523341879)) (node (lf 52232909905995) (lf 1098953083654062088) (lf 52232909905995) (lf 52232909905995)) (node (lf 14093889002893577470014) (lf 1126029657402867754) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 1324087980348211239) (lf 918834390481076278) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 113263121064130) (lf 9372081032898448162936) (lf 113263121064130) (lf 113263121064130)) (node (lf 17114587295) (lf 1062926485121548300) (lf 17114587295) (lf 17114587295)) (node (lf 3178789) (lf 9076743951245441122378) (lf 3178789) (lf 3178789)))) (node (node (node (lf 42334217707533) (lf 3178861) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719377) (lf 8043537100045640073232) (lf 3288719377) (lf 3288719377)) (node (lf 14966972619) (lf 891803994342080550) (lf 14966972619) (lf 14966972619)) (node (lf 1974481) (lf 7231871364596804927524) (lf 1974481) (lf 1974481))) (node (node (lf 114910844559501) (lf 734172511369134104) (lf 114910844559501) (lf 114910844559501)) (node (lf 16711622839) (lf 9298077833243826683932) (lf 16711622839) (lf 16711622839)) (node (lf 14832804037) (lf 1107994368642302022) (lf 14832804037) (lf 14832804037)) (node (lf 16712130777) (lf 8707745999584586399782) (lf 16712130777) (lf 16712130777))) (node (node (lf 1548445) (lf 900812295390167080) (lf 1548445) (lf 1548445)) (node (lf 1056831) (lf 9297996781644673400884) (lf 1056831) (lf 1056831)) (node (lf 16846151899) (lf 9076689871766028861448) (lf 16846151899) (lf 16846151899)) (node (lf 2105599) (lf 945866977925742642) (lf 2105599) (lf 2105599))) (node (node (lf 92919941079177) (lf 1144016570873266234) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027399365) (lf 909815644542287880) (lf 14027399365) (lf 14027399365)) (node (lf 2105567) (lf 7748542315054057996300) (lf 2105567) (lf 2105567)) (lf 3359023))) (node (node (node (lf 112711552835717) (lf 3252619) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174686377) (lf 9371765723749927010320) (lf 16174686377) (lf 16174686377)) (node (lf 7583965201) (lf 108856349114401) (lf 7583965201) (lf 7583965201)) (node (lf 1675407239156768852) (lf 909817289648783396) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 14295670941) (lf 981874339165716504) (lf 14295670941) (lf 14295670941)) (node (lf 11585104751533025091626) (lf 9372026945722454507560) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 135804116164807) (lf 5239505895649074839560) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067229403) (lf 9076861025044543668262) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 12819095695) (lf 918828892922937388) (lf 12819095695) (lf 12819095695)) (node (lf 1548449) (lf 9372062982216054931510) (lf 1548449) (lf 1548449)) (node (lf 8389369885) (lf 9076437672385918910476) (lf 8389369885) (lf 8389369885)) (node (lf 3293449) (lf 7748524331441874059332) (lf 3293449) (lf 3293449))) (node (node (lf 1342104577880981547) (lf 1135019267223158860) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 927853687049044106) (lf 882782501436162060) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974919) (lf 7748371179367729233934) (lf 974919) (lf 974919)) (lf 3195205))))) (node (node (node (node (node (lf 1597573) (lf 3211591) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 1080977171206242382) (lf 1417261) (lf 1417261)) (node (lf 51132458688581) (lf 1157559254048997388) (lf 51132458688581) (lf 51132458688581)) (node (lf 16174882985) (lf 7231871352502177021966) (lf 16174882985) (lf 16174882985))) (node (node (lf 7527046286980976582794) (lf 3449251) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1378133375436881971) (lf 9372080975723843518480) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027432137) (lf 115457378631722) (lf 14027432137) (lf 14027432137)) (node (lf 139104664576213) (lf 1125990074983792676) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 116560313385092) (lf 734173611149213724) (lf 116560313385092) (lf 116560313385092)) (node (lf 4094124085) (lf 6862999537914772619308) (lf 4094124085) (lf 4094124085)) (node (lf 16577650887) (lf 7305541231908302716936) (lf 16577650887) (lf 16577650887)) (node (lf 1144052860663513306) (lf 111055640870954) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 1318945) (lf 981879287706239020) (lf 1318945) (lf 1318945)) (node (lf 1450145) (lf 9372062984415078187066) (lf 1450145) (lf 1450145)) (node (lf 14832804045) (lf 7305649320498383061004) (lf 14832804045) (lf 14832804045)) (node (lf 3293453) (lf 9002920942854914785348) (lf 3293453) (lf 3293453)))) (node (node (node (lf 40133852274697) (lf 3408207) (lf 40133852274697) (lf 40133852274697)) (node (lf 130304812884133) (lf 1117012565295038554) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871693) (lf 90170758348836) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091597) (lf 1098956382189010958) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 113811198713999) (lf 3408255) (lf 113811198713999) (lf 113811198713999)) (node (lf 1098981675520925860) (lf 8043492068447412797464) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8929206034056162730178) (lf 111059332055090) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 66528440148023) (lf 8707809048879858073636) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1253513) (lf 981874339434151964) (lf 1253513) (lf 1253513)) (node (lf 16980091061) (lf 8043618180232095678508) (lf 16980091061) (lf 16980091061)) (node (lf 14564384921) (lf 747672308289945608) (lf 14564384921) (lf 14564384921)) (node (lf 139105067180253) (lf 1107994367903711274) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 160532187643941) (lf 837768497676632116) (lf 160532187643941) (lf 160532187643941)) (node (lf 954875284611965122) (lf 9372081013107238862932) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6375989279) (lf 891789696731267084) (lf 6375989279) (lf 6375989279)) (node (lf 3391773) (lf 9002956972751445442630) (lf 3391773) (lf 3391773)))) (node (node (node (lf 900812294115631236) (lf 3391835) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 97318524477583) (lf 6420151563962208682000) (lf 97318524477583) (lf 97318524477583)) (node (lf 43435743043599) (lf 1157562554194542628) (lf 43435743043599) (lf 43435743043599)) (node (lf 139654084542638) (lf 9076707889463073259534) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 82208726765350394861289480) (lf 900809545336029200) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3825655833) (lf 6420178592157042720796) (lf 3825655833) (lf 3825655833)) (node (lf 14564368595) (lf 1157560357318737988) (lf 14564368595) (lf 14564368595)) (node (lf 1144050661371822262) (lf 882796790993535014) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 14698373279) (lf 954852741804097566) (lf 14698373279) (lf 14698373279)) (node (lf 12819325087) (lf 9298113870836938735660) (lf 12819325087) (lf 12819325087)) (node (lf 121510733439179) (lf 909801896485994504) (lf 121510733439179) (lf 121510733439179)) (node (lf 17114816735) (lf 945863679390810162) (lf 17114816735) (lf 17114816735))) (node (node (lf 1384489) (lf 1135007172595253302) (lf 1384489) (lf 1384489)) (node (lf 48933166964805) (lf 1157502079175065608) (lf 48933166964805) (lf 48933166964805)) (node (lf 778273) (lf 7748515293456293724172) (lf 778273) (lf 778273)) (node (lf 3326245) (lf 9224480033421971603530) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1207006484530167821) (lf 3375473) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 3288670225) (lf 7379472327789397770256) (lf 3288670225) (lf 3288670225)) (node (lf 14966972559) (lf 945847192018108454) (lf 14966972559) (lf 14966972559)) (node (lf 16846332147) (lf 9076545771971115532324) (lf 16846332147) (lf 16846332147))) (node (node (lf 7674638256168252850312) (lf 774708756306296856) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16711622825) (lf 9372080982320913285148) (lf 16711622825) (lf 16711622825)) (node (lf 65426781003847) (lf 1157554860700041298) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854497302812229816) (lf 9002902911963730853926) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12684861581) (lf 981877088682983464) (lf 12684861581) (lf 12684861581)) (node (lf 1056825) (lf 9372080995515052818484) (lf 1056825) (lf 1056825)) (node (lf 9224371956933029675210) (lf 9076743914961557405704) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3252619) (lf 1062964968028782642) (lf 3252619) (lf 3252619))) (node (node (lf 12416524455) (lf 1080973872671359048) (lf 12416524455) (lf 12416524455)) (node (lf 7969930299079227113608) (lf 639588115115261964) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1810593) (lf 9002956940865608237068) (lf 1810593) (lf 1810593)) (lf 3359035)))) (node (node (node (node (lf 9463472261) (lf 3457353) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 963886879429279828) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 141296773971982) (lf 44535388872717) (lf 44535388872717)) (node (lf 16107765928) (lf 9076545759876487626766) (lf 16107765928) (lf 16107765928))) (node (node (lf 25840603766799) (lf 3219847) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325255864357) (lf 6862891440528599253016) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027399313) (lf 141303619682346) (lf 14027399313) (lf 14027399313)) (node (lf 136905641074869) (lf 8707745998485074772004) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14429905049) (lf 783715955829489692) (lf 14429905049) (lf 14429905049)) (node (lf 4094074925) (lf 7822230229749414133804) (lf 4094074925) (lf 4094074925)) (node (lf 5973401673) (lf 639585917232857096) (lf 5973401673) (lf 5973401673)) (node (lf 1144052310303523002) (lf 135247849472042) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 270353) (lf 1144008874291871788) (lf 270353) (lf 270353)) (node (lf 1614019) (lf 8855419052257054507084) (lf 1614019) (lf 1614019)) (node (lf 14832738461) (lf 9076536751577721241612) (lf 14832738461) (lf 14832738461)) (node (lf 3293455) (lf 9076743947946906239044) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1188989885655154697) (lf 3162451) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 1062952877965025444) (lf 1135039058432458864) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 130306960629957) (lf 1157532867380150308) (lf 130306960629957) (lf 130306960629957)) (node (lf 138554573168844) (lf 7748515294555805351950) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 113811198828687) (lf 3539327) (lf 113811198828687) (lf 113811198828687)) (node (lf 65424633258023) (lf 7527046284777389129752) (lf 65424633258023) (lf 65424633258023)) (node (lf 1089990970954113218) (lf 129753177489458) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13798732086666477617206) (lf 9076861023945032040484) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 14563877001) (lf 1134996726765027356) (lf 14563877001) (lf 14563877001)) (node (lf 9298010295745849426076) (lf 8855337969871575646252) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16711885001) (lf 7748380183268449107976) (lf 16711885001) (lf 16711885001)) (node (lf 139104664527037) (lf 1098989367538040874) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 99517145063557) (lf 954862087988478004) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630279) (lf 9298239996915272777818) (lf 1630279) (lf 1630279)) (node (lf 17114587355) (lf 1098955282677317644) (lf 17114587355) (lf 17114587355)) (node (lf 3522845) (lf 9076861042636729712710) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13624254603) (lf 3375457) (lf 13624254603) (lf 13624254603)) (node (lf 12819226791) (lf 7379400270195359711248) (lf 12819226791) (lf 12819226791)) (node (lf 114912858300615) (lf 91262820859937) (lf 114912858300615) (lf 114912858300615)) (node (lf 1657395039200706608) (lf 9224317870850037137422) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 79724190736521) (lf 963859940119330832) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639541) (lf 8855148809891132719132) (lf 8120639541) (lf 8120639541)) (node (lf 134704470319301) (lf 1157536168196784198) (lf 134704470319301) (lf 134704470319301)) (node (lf 2039929) (lf 1062940778772709414) (lf 2039929) (lf 2039929))) (node (node (lf 119859250954378) (lf 1116982328389730334) (lf 119859250954378) (lf 119859250954378)) (node (lf 17114325175) (lf 9150666019036560490540) (lf 17114325175) (lf 17114325175)) (node (lf 14832853195) (lf 1107960283043086344) (lf 14832853195) (lf 14832853195)) (node (lf 17114783935) (lf 1126007667169984562) (lf 17114783935) (lf 17114783935))) (node (node (lf 26940786663433) (lf 918836589504331834) (lf 26940786663433) (lf 26940786663433)) (node (lf 12101460473106039095304) (lf 1157516372826439688) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1056857) (lf 9224254819355742208012) (lf 1056857) (lf 1056857)) (node (lf 3162411) (lf 9076897078030818508882) (lf 3162411) (lf 3162411)))) (node (node (node (lf 95118293049483) (lf 3482023) (lf 95118293049483) (lf 95118293049483)) (node (lf 11879702697) (lf 8043555114444149587984) (lf 11879702697) (lf 11879702697)) (node (lf 5436465225) (lf 1157559255793827878) (lf 5436465225) (lf 5436465225)) (node (lf 16846315731) (lf 945846087204552740) (lf 16846315731) (lf 16846315731))) (node (node (lf 12147990681) (lf 810737553325326360) (lf 12147990681) (lf 12147990681)) (node (lf 33539064487979) (lf 7600833264370896437278) (lf 33539064487979) (lf 33539064487979)) (node (lf 12618104422856315822150) (lf 1108000965712068690) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 68727731871803) (lf 8707773021182350671910) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1302559) (lf 1144006675268616232) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 9371846809433940754486) (lf 1564861) (lf 1564861)) (node (lf 8389369947) (lf 6051171644292049518604) (lf 8389369947) (lf 8389369947)) (node (lf 3449251) (lf 1099008059235991602) (lf 3449251) (lf 3449251))) (node (node (lf 101716168319113) (lf 1144024267454660680) (lf 101716168319113) (lf 101716168319113)) (node (lf 181425459003467) (lf 738678858970333196) (lf 181425459003467) (lf 181425459003467)) (node (lf 2105553) (lf 9076861010750892507148) (lf 2105553) (lf 2105553)) (lf 3408193)))) (node (node (node (node (lf 1155205) (lf 3195211) (lf 1155205) (lf 1155205)) (node (lf 59926403964941) (lf 1144030864524427348) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724082885) (lf 882794047180668942) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930637) (lf 945833992576647182) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1216014782356914191) (lf 3391869) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 11363716799950966136868) (lf 7895909108658213191704) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 50033618231379) (lf 141304022384682) (lf 50033618231379) (lf 50033618231379)) (node (lf 1117027414004367540) (lf 8707755005684329529380) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 117659959279768) (lf 900809546141335580) (lf 117659959279768) (lf 117659959279768)) (node (lf 8389107757) (lf 9150395803058917769260) (lf 8389107757) (lf 8389107757)) (node (lf 8120901717) (lf 6125057697579801018376) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672658419804) (lf 945863679390810154) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319057) (lf 918829992434565166) (lf 1319057) (lf 1319057)) (node (lf 1613893) (lf 9372026965513663807564) (lf 1613893) (lf 1613893)) (node (lf 6376087639) (lf 7231871351402665394188) (lf 6376087639) (lf 6376087639)) (node (lf 3490065) (lf 9224434994127162933316) (lf 3490065) (lf 3490065)))) (node (node (node (lf 92918464454789) (lf 3473749) (lf 92918464454789) (lf 92918464454789)) (node (lf 8707709976289488437388) (lf 1135043456478969976) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132676) (lf 1157536165915082788) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135039063399170220) (lf 7453376396575170412558) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 927837191354310794) (lf 734173610343907344) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12819292327) (lf 9150359763266782461976) (lf 12819292327) (lf 12819292327)) (node (lf 64327135158341) (lf 141303753916466) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204444672215) (lf 91262820892710) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10671595659) (lf 783715955963707422) (lf 10671595659) (lf 10671595659)) (node (lf 4228341791) (lf 8043699245025388494892) (lf 4228341791) (lf 4228341791)) (node (lf 1794139) (lf 891787497708011528) (lf 1794139) (lf 1794139)) (node (lf 9445872513899808129212) (lf 1108000964973576234) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 810742502000967812) (lf 1116991674574110772) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1468220762757857351) (lf 9372081016405773746266) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967038111) (lf 891789696731332620) (lf 14967038111) (lf 14967038111)) (node (lf 3473695) (lf 9224480031222948347974) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1155085) (lf 3490145) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 6346391609265000529936) (lf 1450033) (lf 1450033)) (node (lf 122609439695047) (lf 1157532867514368038) (lf 122609439695047) (lf 122609439695047)) (node (lf 1974509) (lf 9224480000436622770190) (lf 1974509) (lf 1974509))) (node (node (lf 114910844559503) (lf 1134996725959720976) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416639157) (lf 9371765730346996776988) (lf 12416639157) (lf 12416639157)) (node (lf 14564368581) (lf 1157540566243360838) (lf 14564368581) (lf 14564368581)) (node (lf 13872528070710125068344) (lf 7305793449980110340134) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1279072875734892573) (lf 783718705078321192) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 516153) (lf 9372080991117006307372) (lf 516153) (lf 516153)) (node (lf 14967070931) (lf 7453376393276635529224) (lf 14967070931) (lf 14967070931)) (node (lf 1056893) (lf 1098987168514752562) (lf 1056893) (lf 1056893))) (node (node (lf 10920724719606218129416) (lf 981886984287633466) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14027399367) (lf 88519813251080) (lf 14027399367) (lf 14027399367)) (node (lf 1827037) (lf 9002902897670079692812) (lf 1827037) (lf 1827037)) (node (lf 3309867) (lf 9224480056511715786868) (lf 3309867) (lf 3309867)))) (node (node (node (lf 95118293082253) (lf 3309941) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686289) (lf 7379481334988652527632) (lf 11879686289) (lf 11879686289)) (node (lf 7583965261) (lf 17247387690) (lf 7583965261) (lf 7583965261)) (node (lf 68727597867061) (lf 1125990074983727140) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14295670937) (lf 918823944382414872) (lf 14295670937) (lf 14295670937)) (node (lf 67623924949035) (lf 9372080983420424912926) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564384967) (lf 1157562559026380908) (lf 14564384967) (lf 14564384967)) (node (lf 140204713140467) (lf 9002956955159259398182) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1302671) (lf 819749701120606252) (lf 1302671) (lf 1302671)) (node (lf 2105535) (lf 9371900852629469298742) (lf 2105535) (lf 2105535)) (node (lf 6241820701) (lf 7305550241306580729868) (lf 6241820701) (lf 6241820701)) (node (lf 3383707) (lf 1126034055449444402) (lf 3383707) (lf 3383707))) (node (node (lf 12416524425) (lf 981896879892283468) (lf 12416524425) (lf 12416524425)) (node (lf 120410282221707) (lf 88520081686540) (lf 120410282221707) (lf 120410282221707)) (node (lf 1990819) (lf 738668407033200654) (lf 1990819) (lf 1990819)) (lf 3522881)))) (node (node (node (node (lf 1613957) (lf 3342667) (lf 1613957) (lf 1613957)) (node (lf 97318390243469) (lf 1135024764781297750) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871749) (lf 1157559254183215118) (lf 130305886871749) (lf 130305886871749)) (node (lf 1639378441600868428) (lf 891790796242960398) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 96216999387275) (lf 3506557) (lf 96216999387275) (lf 96216999387275)) (node (lf 12685058213) (lf 6420178589958019465240) (lf 12685058213) (lf 12685058213)) (node (lf 120410953392339) (lf 108862456250418) (lf 120410953392339) (lf 120410953392339)) (node (lf 8523817079) (lf 7748542328248197529636) (lf 8523817079) (lf 8523817079))) (node (node (lf 1261056276323049480) (lf 927848736091652124) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 12685107357) (lf 9150404810258172526636) (lf 12685107357) (lf 12685107357)) (node (lf 8120901657) (lf 7453223270889304653832) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792886373586534460) (lf 909835981346619434) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 29140078370853) (lf 1080959579020197934) (lf 29140078370853) (lf 29140078370853)) (node (lf 178126521434181) (lf 9372062995410194464846) (lf 178126521434181) (lf 178126521434181)) (node (lf 6376054863) (lf 8707610877302113878028) (lf 6376054863) (lf 6376054863)) (node (lf 3473689) (lf 9002920943954426413126) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110512261177481) (lf 3408215) (lf 110512261177481) (lf 110512261177481)) (node (lf 25841409253391) (lf 1144052856904466556) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854107422429315212) (lf 1157554857613033508) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114456239) (lf 9076689875064563744782) (lf 17114456239) (lf 17114456239))) (node (node (lf 44531361898509) (lf 878297594512916496) (lf 44531361898509) (lf 44531361898509)) (node (lf 1107989974287311014) (lf 9372062965723380514840) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 12544308438262711230546) (lf 1157540566109143108) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 140204310421687) (lf 945847186716180518) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14698127499) (lf 878304192522305566) (lf 14698127499) (lf 14698127499)) (node (lf 8523341871) (lf 9371864818334892130348) (lf 8523341871) (lf 8523341871)) (node (lf 67626341195859) (lf 1107960283043020808) (lf 67626341195859) (lf 67626341195859)) (node (lf 115457138711704186634616894) (lf 1108019656671526954) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 100617059377319) (lf 927841589735833654) (lf 100617059377319) (lf 100617059377319)) (node (lf 117661167575234) (lf 141296773898254) (lf 117661167575234) (lf 117661167575234)) (node (lf 778333) (lf 1098955282677383180) (lf 778333) (lf 778333)) (node (lf 3195173) (lf 9224317903835385970762) (lf 3195173) (lf 3195173)))) (node (node (node (lf 42334217805837) (lf 3244397) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703087) (lf 6420241635954756255760) (lf 7583703087) (lf 7583703087)) (node (lf 13893197967) (lf 1157533967026012198) (lf 13893197967) (lf 13893197967)) (node (lf 1974449) (lf 7305658340891777351716) (lf 1974449) (lf 1974449))) (node (node (lf 114910844559497) (lf 878287699444989976) (lf 114910844559497) (lf 114910844559497)) (node (lf 12416622761) (lf 9371864809538799108124) (lf 12416622761) (lf 12416622761)) (node (lf 16443482325) (lf 1157562556476244038) (lf 16443482325) (lf 16443482325)) (node (lf 16712130745) (lf 9076680881059448520742) (lf 16712130745) (lf 16712130745))) (node (node (lf 1810589) (lf 918826693899681832) (lf 1810589) (lf 1810589)) (node (lf 499769) (lf 9371864822732938641460) (lf 499769) (lf 499769)) (node (lf 138003407855819) (lf 9224263824355973709832) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105597) (lf 1062960569982206002) (lf 2105597) (lf 2105597))) (node (node (lf 11342766245) (lf 918844286085726280) (lf 11342766245) (lf 11342766245)) (node (lf 14564270277) (lf 1157540562082611208) (lf 14564270277) (lf 14564270277)) (node (lf 1826977) (lf 8707773006888699510796) (lf 1826977) (lf 1826977)) (lf 3309875))) (node (node (node (lf 112711552966797) (lf 3277175) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686353) (lf 7527172381168909221904) (lf 16174686353) (lf 16174686353)) (node (lf 14027448525) (lf 108862456250410) (lf 14027448525) (lf 14027448525)) (node (lf 1675407239156768820) (lf 945846087204618276) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 14295670917) (lf 1080953530968047640) (lf 14295670917) (lf 14295670917)) (node (lf 16845873339) (lf 9372080988917983051816) (lf 16845873339) (lf 16845873339)) (node (lf 14430134471) (lf 6124949611188743929864) (lf 14430134471) (lf 14430134471)) (node (lf 139105067032763) (lf 9076897053841562697766) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 14966579343) (lf 918841537910636588) (lf 14966579343) (lf 14966579343)) (node (lf 2105533) (lf 9372080996614564446262) (lf 2105533) (lf 2105533)) (node (lf 14832853205) (lf 6125057699778824273932) (lf 14832853205) (lf 14832853205)) (node (lf 3326217) (lf 9002902928456405270596) (lf 3326217) (lf 3326217))) (node (node (lf 1342104577880981547) (lf 1144026466477916236) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 981896882577490058) (lf 1157532865769537548) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 974887) (lf 8707601871202370748430) (lf 974887) (lf 974887)) (lf 3227973))))) (node (node (node (node (node (lf 1335435) (lf 3293511) (lf 1335435) (lf 1335435)) (node (lf 26941055131685) (lf 1135020366734786638) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551710789) (lf 1157560353560641548) (lf 59928551710789) (lf 59928551710789)) (node (lf 16711753897) (lf 7305658328797149446158) (lf 16711753897) (lf 16711753897))) (node (node (lf 7527046286980775231620) (lf 3473785) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1482805) (lf 5829873772398985314328) (lf 1482805) (lf 1482805)) (node (lf 16174948557) (lf 141301337702442) (lf 16174948557) (lf 16174948557)) (node (lf 134706483601589) (lf 7305793448880598712356) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 116560313417860) (lf 878288799225069596) (lf 116560313417860) (lf 116560313417860)) (node (lf 4094124077) (lf 7379508371979579588652) (lf 4094124077) (lf 4094124077)) (node (lf 9076798002144061571270) (lf 7748263089678137262088) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144052860663513274) (lf 115454224252970) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 270367) (lf 1080958479508570156) (lf 270367) (lf 270367)) (node (lf 2105521) (lf 9372026963314640552008) (lf 2105521) (lf 2105521)) (node (lf 16980353237) (lf 7453223273088327909388) (lf 16980353237) (lf 16980353237)) (node (lf 3326221) (lf 9224281871739832057924) (lf 3326221) (lf 3326221)))) (node (node (node (lf 40134926016521) (lf 3440975) (lf 40134926016521) (lf 40134926016521)) (node (lf 130303739076749) (lf 1135026963804553306) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 141298250367012) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091565) (lf 1107963581577969678) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 96217938911371) (lf 3441023) (lf 96217938911371) (lf 96217938911371)) (node (lf 1499191) (lf 9297870665461944008728) (lf 1499191) (lf 1499191)) (node (lf 981902380739748034) (lf 141300800766002) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 8523800663) (lf 9002956954059747770404) (lf 8523800663) (lf 8523800663))) (node (node (lf 1515673) (lf 1080953531236483100) (lf 1515673) (lf 1515673)) (node (lf 12684992669) (lf 7527172396562072010796) (lf 12684992669) (lf 12684992669)) (node (lf 14564368585) (lf 7231871349203642138632) (lf 14564368585) (lf 14564368585)) (node (lf 139105067180221) (lf 1126008766681628714) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 160532187676709) (lf 900818892459933748) (lf 160532187676709) (lf 160532187676709)) (node (lf 918844288368394372) (lf 9372026971011221946454) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8523603999) (lf 909804095509184524) (lf 8523603999) (lf 8523603999)) (node (lf 3440925) (lf 9076743949046417866822) (lf 3440925) (lf 3440925)))) (node (node (node (lf 900812294652502148) (lf 3440987) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11879702695) (lf 6862873421732043227152) (lf 11879702695) (lf 11879702695)) (node (lf 52232104534031) (lf 91270269976614) (lf 52232104534031) (lf 52232104534031)) (node (lf 17047339182) (lf 8707809036785230168078) (lf 17047339182) (lf 17047339182))) (node (node (lf 82209907429036952849072140) (lf 918823943845543952) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639543) (lf 7379409283991684235292) (lf 8120639543) (lf 8120639543)) (node (lf 121510330785989) (lf 1157562556342026308) (lf 121510330785989) (lf 121510330785989)) (node (lf 1117028513516011702) (lf 891803990382493734) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 102265185861770) (lf 963859941058854942) (lf 102265185861770) (lf 102265185861770)) (node (lf 17114325179) (lf 9298122878036193493036) (lf 17114325179) (lf 17114325179)) (node (lf 138003542139091) (lf 945830694041829384) (lf 138003542139091) (lf 138003542139091)) (node (lf 17114816703) (lf 1062957271447273522) (lf 17114816703) (lf 17114816703))) (node (node (lf 26940786663461) (lf 1144014371850010678) (lf 26940786663461) (lf 26940786663461)) (node (lf 40136939708425) (lf 1157503178686709768) (lf 40136939708425) (lf 40136939708425)) (node (lf 761945) (lf 8707745985290935238668) (lf 761945) (lf 761945)) (node (lf 3211559) (lf 9003074072938827055186) (lf 3211559) (lf 3211559)))) (node (node (node (lf 86321394720907) (lf 3408241) (lf 86321394720907) (lf 86321394720907)) (node (lf 7583703081) (lf 7527046280379342618640) (lf 7583703081) (lf 7583703081)) (node (lf 8191291231262545068174) (lf 945847189870624806) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443662547) (lf 90163309264932) (lf 16443662547) (lf 16443662547))) (node (node (lf 7674638256168252833928) (lf 878296495538143256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622809) (lf 6420241643651337650206) (lf 16711622809) (lf 16711622809)) (node (lf 65427317907527) (lf 1098993768604794962) (lf 65427317907527) (lf 65427317907527)) (node (lf 2056315) (lf 9076689888258703278118) (lf 2056315) (lf 2056315))) (node (node (lf 14832345229) (lf 1080956280485314600) (lf 14832345229) (lf 14832345229)) (node (lf 401441) (lf 8043618185729653817398) (lf 401441) (lf 401441)) (node (lf 1810525) (lf 9224317867551502254088) (lf 1810525) (lf 1810525)) (node (lf 3318163) (lf 1098993765584617522) (lf 3318163) (lf 3318163))) (node (node (lf 11342766217) (lf 1117002669690388552) (lf 11342766217) (lf 11342766217)) (node (lf 1663051) (lf 725157614727577612) (lf 1663051) (lf 1663051)) (node (lf 1777873) (lf 9076743917160580661260) (lf 1777873) (lf 1777873)) (lf 3391803)))) (node (node (node (node (lf 1122437) (lf 3490121) (lf 1122437) (lf 1122437)) (node (lf 59926403964965) (lf 1080980469741125716) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551661581) (lf 78068681285646) (lf 59928551661581) (lf 59928551661581)) (node (lf 16644636840) (lf 78068681359374) (lf 16644636840) (lf 16644636840))) (node (node (lf 43432789811215) (lf 3277179) (lf 43432789811215) (lf 43432789811215)) (node (lf 64325524299813) (lf 7379400274593406222360) (lf 64325524299813) (lf 64325524299813)) (node (lf 16174948497) (lf 135247849406497) (lf 16174948497) (lf 16174948497)) (node (lf 139104664330421) (lf 9076680879959936892964) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14429905055) (lf 810737553593761820) (lf 14429905055) (lf 14429905055)) (node (lf 4094074909) (lf 7896017206044386557996) (lf 4094074909) (lf 4094074909)) (node (lf 8120901719) (lf 7748272096877392019464) (lf 8120901719) (lf 8120901719)) (node (lf 2072701) (lf 137447141163050) (lf 2072701) (lf 2072701))) (node (node (lf 1319071) (lf 810743601377476654) (lf 1319071) (lf 1319071)) (node (lf 1630403) (lf 9298140910026889052236) (lf 1630403) (lf 1630403)) (node (lf 16980353181) (lf 9224110704167666089996) (lf 16980353181) (lf 16980353181)) (node (lf 3408145) (lf 9224317900536851087428) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1188989886728896521) (lf 3277139) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1062946280693858444) (lf 1135039060579942512) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121509793800333) (lf 891802896977936420) (lf 121509793800333) (lf 121509793800333)) (node (lf 138554573168812) (lf 8707745986390446866446) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 783713206245908618) (lf 734170311808974864) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12416639143) (lf 7600833261072361553944) (lf 12416639143) (lf 12416639143)) (node (lf 1744981) (lf 141303082745906) (lf 1744981) (lf 1744981)) (node (lf 140204444672243) (lf 9224434976534976888868) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 14564139161) (lf 1144003926019784732) (lf 14564139161) (lf 14564139161)) (node (lf 1564735) (lf 9150485875051465343020) (lf 1564735) (lf 1564735)) (node (lf 14564270233) (lf 8707610875103090622472) (lf 14564270233) (lf 14564270233)) (node (lf 9445872513900345131228) (lf 1107996566926999594) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6641602578041397330052) (lf 963869287243235380) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 47834058006599) (lf 9372026973210245202010) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070879) (lf 1107962482066276364) (lf 14967070879) (lf 14967070879)) (node (lf 3359007) (lf 9224434995226674561094) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1171595) (lf 3408225) (lf 1171595) (lf 1171595)) (node (lf 11745419407) (lf 7600761199080276983824) (lf 11745419407) (lf 11745419407)) (node (lf 14027448523) (lf 91270270042150) (lf 14027448523) (lf 14027448523)) (node (lf 13577380161132188794928) (lf 9076861011850404134926) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 97316511015053) (lf 981874338628845584) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825541145) (lf 6420241642551826022428) (lf 3825541145) (lf 3825541145)) (node (lf 14295916741) (lf 945864778902454305) (lf 14295916741) (lf 14295916741)) (node (lf 13872528070710259515480) (lf 1098969576328544294) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 119859250970762) (lf 1134996726899245086) (lf 119859250970762) (lf 119859250970762)) (node (lf 12819226783) (lf 9372026947921477763116) (lf 12819226783) (lf 12819226783)) (node (lf 16846135515) (lf 1125974681821003784) (lf 16846135515) (lf 16846135515)) (node (lf 9445881521099733975230) (lf 909835981346619442) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 31338833174537) (lf 927843788759089210) (lf 31338833174537) (lf 31338833174537)) (node (lf 119310502125765) (lf 74769609531400) (lf 119310502125765) (lf 119310502125765)) (node (lf 729121) (lf 7453376395475658784780) (lf 729121) (lf 729121)) (node (lf 3195179) (lf 9224471030620763357266) (lf 3195179) (lf 3195179)))) (node (node (node (lf 112710479093899) (lf 3506545) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879702673) (lf 8855211853688846254096) (lf 11879702673) (lf 11879702673)) (node (lf 7583965263) (lf 1157562554328760358) (lf 7583965263) (lf 7583965263)) (node (lf 1126035163149394130) (lf 1062939679261016100) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 14295474329) (lf 837759151089598488) (lf 14295474329) (lf 14295474329)) (node (lf 67624059232299) (lf 8043555122140730982430) (lf 67624059232299) (lf 67624059232299)) (node (lf 119311441748167) (lf 1157560358258262098) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827243499579) (lf 9002920926362240368678) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1288081172622204942) (lf 783720904101576748) (lf 1288081172622204942) (lf 1288081172622204942)) (node (lf 1564857) (lf 7896125297933001785398) (lf 1564857) (lf 1564857)) (node (lf 6241869853) (lf 639588115719241740) (lf 6241869853) (lf 6241869853)) (node (lf 3482023) (lf 1108015258624950322) (lf 3482023) (lf 3482023))) (node (node (lf 12416524453) (lf 927853684363739212) (lf 12416524453) (lf 12416524453)) (node (lf 181425459019851) (lf 1157515273583230988) (lf 181425459019851) (lf 181425459019851)) (node (lf 1712289) (lf 9224434963340837355532) (lf 1712289) (lf 1712289)) (lf 3440961)))) (node (node (node (node (lf 11074117765) (lf 3244363) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416805) (lf 981902377450422358) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323595) (lf 1157532865903755278) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930605) (lf 1062927584633110542) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1216014783430656015) (lf 3416479) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12416622757) (lf 8043483061248158040088) (lf 12416622757) (lf 12416622757)) (node (lf 6107603027) (lf 107762944606258) (lf 6107603027) (lf 6107603027)) (node (lf 1135041812513849524) (lf 9002902910864219226148) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14362787992) (lf 900827138327379996) (lf 14362787992) (lf 14362787992)) (node (lf 8389107741) (lf 9297969755648862617644) (lf 8389107741) (lf 8389107741)) (node (lf 5973385241) (lf 738665108498317320) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792889672658419772) (lf 1062957271447273514) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1351843) (lf 927837191689322542) (lf 1351843) (lf 1351843)) (node (lf 46734412161093) (lf 9298276018015710412876) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087631) (lf 7305658327697637818380) (lf 6376087631) (lf 6376087631)) (node (lf 3375385) (lf 9076897070334237114436) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110510650499205) (lf 3490133) (lf 110510650499205) (lf 110510650499205)) (node (lf 1433647) (lf 1144050655733727352) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 945846092506480676) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114734799) (lf 7748524301755060109326) (lf 17114734799) (lf 17114734799))) (node (node (lf 1187857) (lf 756694357259911184) (lf 1187857) (lf 1187857)) (node (lf 135802505322663) (lf 9371765728147973521432) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327403610181) (lf 891820489163980868) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204444672183) (lf 882796790993469478) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 12550660253) (lf 810737553727979550) (lf 12550660253) (lf 12550660253)) (node (lf 8523341883) (lf 8855355984270085161004) (lf 8523341883) (lf 8523341883)) (node (lf 51133398278219) (lf 945830694041763848) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872510601273245884) (lf 1126015363751493674) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1368103) (lf 1135006073083625524) (lf 1368103) (lf 1368103)) (node (lf 118211393167559) (lf 9372063014101892137072) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587343) (lf 909804095509250060) (lf 17114587343) (lf 17114587343)) (node (lf 3490079) (lf 8707809069770579001418) (lf 3490079) (lf 3490079)))) (node (node (node (lf 24740957921293) (lf 3514795) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719405) (lf 6346436645261274316816) (lf 3288719405) (lf 3288719405)) (node (lf 13893198023) (lf 891803990382395425) (lf 13893198023) (lf 13893198023)) (node (lf 16175177937) (lf 747687700915863588) (lf 16175177937) (lf 16175177937))) (node (node (lf 97316510998665) (lf 1135014318145765392) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416639145) (lf 7527172387765978988572) (lf 12416639145) (lf 12416639145)) (node (lf 16443449557) (lf 1157554859894734918) (lf 16443449557) (lf 16443449557)) (node (lf 16712130805) (lf 7453367402570055188518) (lf 16712130805) (lf 16712130805))) (node (node (lf 10478164998020239958028) (lf 810740302842593320) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 516145) (lf 9372080992216517935150) (lf 516145) (lf 516145)) (node (lf 138003676356811) (lf 7748524298456525225992) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056889) (lf 1107994367903711282) (lf 1056889) (lf 1056889))) (node (node (lf 97318121824421) (lf 1116994973108994106) (lf 97318121824421) (lf 97318121824421)) (node (lf 14564270279) (lf 74775448141832) (lf 14564270279) (lf 14564270279)) (node (lf 1827033) (lf 9076689873965052117004) (lf 1827033) (lf 1827033)) (lf 3326251))) (node (node (node (lf 112710479126669) (lf 3211639) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686381) (lf 7600842263873569800208) (lf 16174686381) (lf 16174686381)) (node (lf 7583965257) (lf 107756703268897) (lf 7583965257) (lf 7583965257)) (node (lf 66528305913909) (lf 882795691481907236) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12147990661) (lf 954852741401444376) (lf 12147990661) (lf 12147990661)) (node (lf 94905178124558541550665770) (lf 6641602578033813061672) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16577667287) (lf 1157562559563251828) (lf 16577667287) (lf 16577667287)) (node (lf 140204713140443) (lf 9076743931454231822374) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1564831) (lf 837764099630121004) (lf 1564831) (lf 1564831)) (node (lf 1548473) (lf 9298140897932261146678) (lf 1548473) (lf 1548473)) (node (lf 8389369933) (lf 7748272099076415275020) (lf 8389369933) (lf 8389369933)) (node (lf 3211529) (lf 1126035154961088562) (lf 3211529) (lf 3211529))) (node (node (lf 6789194545579406164104) (lf 1080976071694614604) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 981897982156300482) (lf 141296639819788) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1597603) (lf 738668407570071566) (lf 1597603) (lf 1597603)) (lf 3547567)))) (node (node (node (node (lf 13221798021) (lf 3440973) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577765) (lf 1135024766928781398) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713566560397) (lf 747687708901818404) (lf 112713566560397) (lf 112713566560397)) (node (lf 1639378441600868396) (lf 909805195020877838) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 113809185431691) (lf 3539325) (lf 113809185431691) (lf 113809185431691)) (node (lf 134702859460773) (lf 6641539518842936737816) (lf 134702859460773) (lf 134702859460773)) (node (lf 133605092925651) (lf 108860308766770) (lf 133605092925651) (lf 133605092925651)) (node (lf 69827109511255) (lf 8707773020082839044132) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1261056277933719577) (lf 954852741669879836) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 16980091067) (lf 9297978762848117375020) (lf 16980091067) (lf 16980091067)) (node (lf 14564384981) (lf 7748371176069194350600) (lf 14564384981) (lf 14564384981)) (node (lf 139105067245805) (lf 945864778902454314) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1315079681447624741) (lf 1116988376039227438) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 178126521466949) (lf 9372081009808703979598) (lf 178126521466949) (lf 178126521466949)) (node (lf 8523604055) (lf 9076545758776975998988) (lf 8523604055) (lf 8523604055)) (node (lf 3490073) (lf 9076707920249398837318) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110512261243017) (lf 3424599) (lf 110512261243017) (lf 110512261243017)) (node (lf 34637770743823) (lf 5756068777307456864272) (lf 34637770743823) (lf 34637770743823)) (node (lf 8707854109071898083468) (lf 1157559255659610148) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17047617742) (lf 9224263827654508593166) (lf 17047617742) (lf 17047617742))) (node (node (lf 26939175854089) (lf 810737552788455440) (lf 26939175854089) (lf 26939175854089)) (node (lf 1515577) (lf 9372080980121890029592) (lf 1515577) (lf 1515577)) (node (lf 12544308438262711230532) (lf 1157554859760517188) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 135805995245751) (lf 1062940778772643878) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14698373277) (lf 900809546275553310) (lf 14698373277) (lf 14698373277)) (node (lf 8523341855) (lf 8043708252224643252268) (lf 8523341855) (lf 8523341855)) (node (lf 67626072694859) (lf 1125974681820938248) (lf 67626072694859) (lf 67626072694859)) (node (lf 14093889002893577273406) (lf 1126034055449444394) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 95668787273890) (lf 963870386754863158) (lf 95668787273890) (lf 95668787273890)) (node (lf 117661570228418) (lf 141298384551969) (lf 117661570228418) (lf 117661570228418)) (node (lf 778329) (lf 1107962482066341900) (lf 778329) (lf 778329)) (node (lf 3227941) (lf 9003074068540780544074) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1206988891270283277) (lf 3309933) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 3288703017) (lf 6641602564839673528336) (lf 3288703017) (lf 3288703017)) (node (lf 14966972615) (lf 909818394999078950) (lf 14966972615) (lf 14966972615)) (node (lf 16175177937) (lf 7453232293481722200100) (lf 16175177937) (lf 16175177937))) (node (node (lf 6493974569610265067656) (lf 734173610880778264) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416622745) (lf 9298113862040845713436) (lf 12416622745) (lf 12416622745)) (node (lf 16443416773) (lf 1157554860163170378) (lf 16443416773) (lf 16443416773)) (node (lf 16712114393) (lf 7453376409769309945894) (lf 16712114393) (lf 16712114393))) (node (node (lf 12684861581) (lf 927833893154439208) (lf 12684861581) (lf 12684861581)) (node (lf 499761) (lf 9298140896832749518900) (lf 499761) (lf 499761)) (node (lf 14698569931) (lf 7748542312855034740744) (lf 14698569931) (lf 14698569931)) (node (lf 2105593) (lf 1098989367538040882) (lf 2105593) (lf 2105593))) (node (node (lf 97318121824393) (lf 918844288233209928) (lf 97318121824393) (lf 97318121824393)) (node (lf 13490495625) (lf 1157554855733985288) (lf 13490495625) (lf 13490495625)) (node (lf 1810649) (lf 9002920912068589207564) (lf 1810649) (lf 1810649)) (lf 3375413))) (node (node (node (lf 6346382602072256233604) (lf 3375481) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 32439284441139) (lf 9371864802941729341456) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448521) (lf 141300532297770) (lf 14027448521) (lf 14027448521)) (node (lf 1675405039931916340) (lf 1062939679261081636) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 98966516727940) (lf 1116982327987077144) (lf 98966516727940) (lf 98966516727940)) (node (lf 16845889723) (lf 6641611587432091074604) (lf 16845889723) (lf 16845889723)) (node (lf 16577650899) (lf 630578717441228808) (lf 16577650899) (lf 16577650899)) (node (lf 140204578857179) (lf 9224480013630762303526) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 14966841503) (lf 927836092177694764) (lf 14966841503) (lf 14966841503)) (node (lf 1515697) (lf 8043699252721969889338) (lf 1515697) (lf 1515697)) (node (lf 14832853197) (lf 738667307521572876) (lf 14832853197) (lf 14832853197)) (node (lf 3178765) (lf 9076689904751377694788) (lf 3178765) (lf 3178765))) (node (node (lf 163830319906859) (lf 1144026468625399884) (lf 163830319906859) (lf 163830319906859)) (node (lf 981897982089117834) (lf 891801246301208588) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 581671) (lf 9076536752677232869390) (lf 581671) (lf 581671)) (lf 3260741))))))
set_option maxRecDepth 524288 in
private def p37711 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d6c3ae8b7d156e1d7c5bd8751072a0e845ba86730a2a15cc36a88810ed620c425f4b598eb61d845bc875d16fa18541b0838706fa300c02d90a495f3014c0054ad580de002a441c3610eb61d845bc875d16fa17b42f18bc10c2e18545908b73156e220c5b6843f00aa01e403e8a7b15aa0634134857b062e2dac3c7876b0f4a055a55bc75b0ec22de43ae8b7d0c2a2dcc30b8b2106c21d7c5bd89c713920e1c1be82d105a60b3457c8ab716b206a4078823517bf01c400548838eb61d7c5bd8b750a2a1d745be86730ec22de45e0861516e6185c59083610ea20e1c1be86d511061db43c88bdf217e2f8453d82690d322dac857823497bf1d6c3af8b7b16ea14543ae8b7d0ce61d4436a88830eda1e443b08b79178218545b9861716420d842f685e3218a2dac1ef843e96d7015403c8a7b031a2daa5e0c3610eb61d7c5bd876116f21d745be875117be431486488690eda220c8668bc116ea19cc867c5150da92f063ad875f16f60d845ef90cd07b21d845bc90c5219221a43b687c919ae2f0428e8ab7007e2be42ff81d2a19b0b441698af9007e2ada5e0c36117be1d6c3b08b79218a4324434876d11061e6c5e0875f16f61d745be87510daa19d45ac812101ea2ada864c75b0ec22de43a8864ca18b099c1348af9007a29ea5b6c3610eb61d845bc875d16fa0e845b9861507be2f7a5b5c47b01950d86309875b0ebe2dec3b08b790eba2df43a885e90bc618bc3168b6b06c2171c2e585150a3214745ba8b6d156e0e84270867101de2b5418b871d112a04943b590bf10ce29ec134865286c31d743ad875f16f62df41b086730cea2dd45ac80f501f62adc56a818b0af60c5c862876b0f4a0552862c75b0ebe2dec169818b21871e6408f43618c261d6c3af8b7b0ec22de43ae8b7d0ea217b41c48387218a2b540c4857b062e430c38e836105a20b4c44a889d15f22adc3b5877110ce1eac329815708ee11ec02a8b6d14f600fc07350c58ec21d74316862f0c261d6c3af8b7b16f21d4486286d51102220c444876b0eda1dc444a88690f3e432455b818b0246008485f8a7b219709a423d8652a1931d743ad8b7d0ea203bc0768b7516b215cc863c3110e39431616982cd156e03b45ac50c3862e15ec36a871d1102430644b8894a17f17b41c4838700f2039a5b5cb6b217542f685c839ea1771d7c3b0860a8f771d8c3dd81a6a173200c3e281a6a16f1f0c658c84b10012dae3b0875d0c5e1d6c3af8b7b16fa271c4e4838306fa0dd485a85f90cda40f45ac867519622daa85ac6670bf142ce4428898a1631dcc3d050af8352182a856c75f0ec21822855c75f0eba0a8c3494b6b86022daa854c57b02ad32c667b8c8d05ea32c2853cc891806083461e50a584622c82851c04f029d42863b0875d0c59427e67280e9195d42760ba8148a1371d843ad863e9fe710247f950998812083405c8a66a12f13f41df5095809e002a849c1c50c1542463ad85b70be1423e2b7859520a5419e8319066a11b09cc0d481f6877f0e3c1df5079890a41e2829d05302ad422e3ad8640a11311fc005905f071a0f9209dc13b0015421e0258082a0a3174c82884bea10b1d4c2b486ef2103174c840873ca107174c81690819142213283ac1910b0641d283fc191063a0d041c5406d80da06d27ecc37f06de3f6283ec6650bf141ee1358230a0f30e841f250778096002a83ac5ab0be141ce1c6847f0b5641c41e785f107e2149c1d54bf997f22ff41c550718afa15fc1d5506f87e2119a836c7ed06d541ae22f85f0879f11fc1e785f0a0d30fc421d5067838607da832c38d0751412e825836aa0c7065c0cc81f6a0c3198c36243cf879e119a82fc38f00154176025807ea0b719a436150598ea61d5c55e50578ee6216282ac76d1105414e2e987a5112e213a0a9d03702a54146427904f912e20c242ac77110aa174a826c5d708cd412e3f588a191462282824c8970fc1411e14a836b0fc2225c3f6504589be0a925f6c273064206a45f78bed0715410e1398321035208aa621cc43188a0e2a820c157052a1e9c44287e2a07f19a42fc503d835240ee19082a4a0730c84139838aa06f1eac1b587710fe540d62c58736a06731d4639838aa0631d1c3204c4b988e312c1c5502f87d63fbc100478b8f16223440a489190962242815c31720551f9645187e487730e3c1dc47418ea6168c3a0502d8ea61d02815c7550af60dac0ab87ed2053225c3d250278eb21944812c36b10d621b43f850238ba6210c451884c9077228c41d48239146208a810c7cd10b7222c42d501f9fde0fb280ec7cd0ec6216c3114807854606d23e8c84b100d1d963b287d0a03708f410147d78092400a3b4c7690fad40663eb839b0ed2200a80bc3ef202b3fbc1015013911a1e2a808c01b0015205e43d88168f8b1da43e2500f841e40360d3900b9ffe1f32416c7f91059402625a839ea00f016c601482f90c620ba802c3d10c11400e00c800aa003006c0834fff91161eea7fec88b0efd3fee00e84cf020d3fe63af875d09a21a427fbcfed07dd3fd62038ff387da3fc67f2839a9fdf1f547f6c84b10353fae2038fe987da3f9e1cf8fe590261fe644587f89fc71d7c3ad84fb0d853f86024800a9fbf101c1cf4805911a20123e8c7d104013f7643d87d09fb7033421d47c7911a1f1a7ecc19904a53f5e23b82670ca1) (ReplayFast.packedGroup 6 0x5c41aa811e97171d7c3ad8a37062e0c2c571813b17091dfe2e9884d0eea1ebc0b8435d872a15cc3a886730a2a12fc41888330ed61db444088990e3a0d7436a476390261d8c3bf806490ef0e3444147e3843617fc636476782462dcc0ab4687911a21da036c6870eba1d7c3f0806d0ec21a44331862d0ece086c85f47678ec21d74343875f0c5a1a64151876703591a1e0d687610eba1d6c2688687146628f43168615213d1a1e85081ad171603f434390ab156d1a1e0d687e100da1f8c5c580fd001e1a1c55b81db21892e2e268909e96bb1d7c3ad8b5c8fc71f8c3f0806d001e2dac5c585f50d0e049408880ff026a002a5c5c7e316d642ac5c5875f0eb61b125c5c1ad21421d9c85f4b6b8ebe1d6c1c18375057a198c5aec5050d851f8e26884af0fc206b43b0875f0eba42b41e08b5d0cc61a4c3058287054607145b58ab70fc52dae3b0875d0c6a081485b4b5d8fc201b410d84d10bd2176c1c1837514ff141c15e8a51824a045a3f1c0fd213d1f861c687e080db01b459e419f99ae33942728cf280db06b43b0875f0eba0e1c1c18375071e182c304906307822f048508b6b00da067c3498663198a1f8c86482bd215e31523f1ccbf0ecf2adc07e419f835a1d843af860b0c120f04850838f17820e0c1c3906316d601b465f90d101fb1d843ae875b16ba2e545dc406d870e07140d6875f0eba1d6c2f6838900da1a4c3489045050e0a8c25780fd156e1f8c0738767187a300c0cf805d00b62942036c383070e418c0d6866700da0a8c53f87671003005483b4767870e0df411a8b5d171501b63338383070e418c0e2875f0eba1a642578a7f035a1d843ae875b081e101c036839d10021d9c3e18bf7034501b61c3837d00da2fbc00d8231036901b600a800b009a03fc0368c3496d732645b581ac97ef186430d8bb896d732bc207840717ee2dac65350b7a16e30ac0cf8c98a16f42dc0cf80e9187142de0748cbc833f067c820d0b707392f06850875f0ec218241e0860b035a1d748208cbf219a03d45e050cd835a410486181c50ebe1d7434c8693095e03cc33190bf03ba2adc61e87e3073a20043b387c3214e068a85fccaf19e60e0c1ba90bea0830e1c86186710ec21d7c3ae875b0bda0e248698bb9176e2b842bb8b5d062e43445b082cd219a066c820805500b2039c54050d3870e430c338875f0eba1d6c2f683890c2a18645dd8ae516aa15e48688b65059a0c3c55b819b2082015402c80e7150943461518ab6a19b1d843ae875b17722adc5ae50c5832e06ca670ccc5080e3382861c75f0eba03bc0768698a1531d7c3ae875b17761a945d550458ebe1d745ccc69301f61a425cac61916a92e2e3ae875b0ec22ee42f68389070e0df40738235150a2d5402d861918052d763b0875b0c2a186c5a74b3d8ec21d7c2f685e907ca18223f0c4df110506b60d690a10eb61d845ca875d17361f8430b8ab716792b763cf811e8fc31f844ffc1c521751f8685081ad187a1d6c4ff875f17321d745cd87e1171619cc6788699110642b41438cbf07822ae614a839a8fc3428465781ad187a1d6c3af8b990eba2e6c25787e1197e1e3c33a8cf109a229fe0748ce48fc342840d6875f0eb62e643ae8b9b0fc22d7433a84df19e11f861c1837d20891f661ef83a68f1f0e7c14ad0b70349086e3b0875f03ce182a0d6d0bb0ebe1d8430481ad00aa066c3ad875d17361d845ca8295004200f453f818d04d211ec065878f0ed61f643f08b5d03522cf430b831504351f863ad8295007e2ae401e8a7f0ebe2e643ae8b9b0cea1f8214ac1ad002e1d6c3af8b990eba2e6c14a86750ce62d745c581a901f61f8e2f68389070e0224043804901c90a560d6801700aa066c3af875b17321d745cd85ed07120e1c14a8a7f01ca01243f18add010e15ec18b81a916ba0b34820c18920811f8e0d6801721421d6c4fe875d17361d845ca8075167a185c4038cf0852b42843ad875d17361d845ca829503522cf430b82a319e10a563ad818d035a01540cd875f17321d745cd8b5d06220b3414a87e30eda1e9c0ac90a915b91f863af875b17321474166875d17360c440c6819b052a1f843b590c294f717b41c48387007a039a0d6d0a10ebe1d6c5cc875d17361d845ca90c516ba29ec85d81a9035a2cf456e861719e203ec3398b8a94f71d6c86282a316b906b63ad90c516ba42843ae8b9b0ec22e542f68389070e06a40d681f1167a039c53d8a7ea1931d843af81dd0c154316850875f0eb62e643ae8b9b0ec20e0c1ba82870cea43146788693195e198c3058cf303ba42fe85f8c6aa18b0df485083870eb61d845ca875d1736185c1188b3ca17f0af4857c2ad06c142961cd8b79a16e068a5b9c7a5112e1e625b6c76f10d52d66034800a956f0e1c1be822c94f70544102861700ae0224601480d90da20324e4c01700150d861b090ac910700741d543618eb60d845b98883004217b41c483871392039c5ac8a7a9393012c4e44361956e0d845b68cf10bda178c85283a116f210fa852c3610ebe1d745e0c6910cce427a5bcc3610bda178c1d08435009a27263ad89c713922dd600a800a96db0d843ad875f16f61d745be89c7139217b42f1867316ea0e8421a843f16d70054590c04d00152ade1b0875b0ec22de43ae8b7d138e27242f685e30c2e2c8455b8435087e013403d800a956f)) (q (ReplayFast.packedGroup 6 0x2dd6036875d0eb628ec51e801517bd2d8e437865096c303ac338838f15c52d3e2bd87e315021c72571c06f0eba1d6c3a8804b02b22dd451d892f131a062430b87ae81d70e3c3af875d01d62b8c0368af109be007434885f500152bee27e81128f4b1d843ae87a503590f4e1c7801307a60e9a578c5ed0bc603c421f4ae381d60e3c1c3837d04562b860cb90109577062c169851d023e2b8c36a47af8af60c5c3d74a81913a1eae42b87aa9467198c2fc47ed871e17e23bac3a1087d1dce3b987b88ca7409432940eb80a603aa07bc38f07a20ea2075c75f0eba17b42f1838706fa01b421d843709be1a6407880bb854608aa037c7610eb617b41c48387146628c45c280bb15c203ac00780f7218601b4037800b009e1dd4071879387a6010a037cb850bc61d6c3b080f700da03ac0078a310eba2ee451985ed0016030402987750876137c0378ba281ef1d6c3b080bb15c203ac0078af114621d745dc8a33001604ec09e8b83175e1bb43848cf681d72bc45c280f701d6301207bc7ed170a1d6c3b080bb15c228c43ae8a330ebe03dc540869909be1e4a540c75b0ec202ec570837d170a178c07b87ed146228cc2f6838705462be421d822b01e103de3af875d01ee03e434c40eb8fda1d6c3b085ed070e0e245c280e715022bc42f180bb15c228cc2f48be10172307402780eb157600945c38afb003a10dc1f2845907fe04e40584afb8eb61d840278a311466002a075c75b0ec202ec5708a31146603aa3f6c75b0ec217b41c38389170a039c5408af101762b845188a3300da2f8460280b9183a1fb40278afb00462aec075c0eb00152bc63ad876101762b843ae8bb90ebe2edc339867517151fb63ad87610bda0e1c1c48b8501ce2a043f6837d00da28c43ae8bb914661d7c5db904316c219d45f08c0501723074027800b003608aa3f6c1ad170a1d843ae875b169e18d407e90068f4b18d407e8c028d4b0624352476b8a2a062416986a582462dcc0aa45bf845618ba1aac37d070e08ac3b0875d035a18d407e90a68183184c2f685e3070e0df40298231087603f40d640bb81761dac3d2875b0ec21d745dc83170af602fe0c48154817b06240ab40bb8eb61d840c4875f176e1e6405d8abb0a3a0b4c08f40bb970a1d6c3af87610bda0e241c380bb1502039c01c803b0c2102ee3ad875f0ec22edc05d8ba70a1e213c3d8875d177215ec0c48b850ea202fc1aa82c706c204240928af10b42174c0b980c1017a2f1205fc8810eb61d843af8bb701762e9c287884f0f621d745dc857b03122e143a88b63024a1b44352836102122bc42d085d3178605bc0608bc481771d6c3b080bb16c222043af8bb70ea204341b082c716c603d48678ba281771fb43d887990eba1d6c3b08bb9062e06245c2875f176e1d442f68389070e0b345e08abb17ee16fc2878ba702160434578836106720dac0b9808b01c62a0405f87610eb60d5c05d817302162bc205fc75b0ec21d7c5db8bf70a322e1c2878ba70b7e1e645e08abb059a1fb43d8875d17720c5c0c48b850ea2042c0868af106c20ce41b5817304ca02fc57d803f17892fde3ad87610ebe2edc166875d177219d444087510da92f0e42787b10eba1d6c3b08bb90af606245c2875f176e1d442f68389070e1a941b0810915e216842e9816f011602f40718a8097830b340c4851d023d1d9e0c5876697671d7c3ad906097531d7c3ae84cd0cce1a425cec36b02421fbc3cdc8850f352e560fb860a95bb1d8484547918316048c065879b110a1e423b8c18b11121dc456e4b8b974603ec5b048378ee220da5c2c0150ec21d6c5188a3320ed2d8e3ae875b0ec22ee43af8bb70ce619d45d180f516c12bce0c4859b20a51dd62f685e30ee92b8e4448ad590ae1e7a55ec25d0ca529fe028800a9473065c00547e3862e055a054c675218d01be0548b3d00de19cc257875f0eba17a42ed838306ea086c3f186910cc6199c53f47e38fc63362078c7610eba18ba037c0a900de428459e800f01e228e2541c0cd08cd28e63ad875f147228dc3c9c5ed0bc62be421b435d8f36221442840f18ebe1d6c51c8a372142005456a84af020101be3af875b147228dc05490a10bda178c037835d0cf22d8c078800b00a610dc038806b20b91dbe3b7879290931dcc424435d8ebe1d6c85080a900de2b8c18b835d0ae61d443d7c71d113a1dc43d5815480df1d7c3ad8a39146e17b42f180eb001601bc3bac053086d0d763af875b0312062c5718abd218603b45e1867916c502a685084af0ebe1d6c2f68389070e0e3400e843107520d74054818b031a2af4541803b01cd02a63af875b06ba428421880a90b7e172c285851717522af43ad875f0ec22edc3a885ed07120e1c092810d0216039c1b08af315060ce4134865302e2219429ec8a30f5d02a63af875b06ba28dc3b08bb72142107400e8395071a15cc3a885ed0bb62e2c29e80a90eea174a054d0a1071a007420e835d0ebe1d6c51b85ed0bb602a45d9889515e616945ce909508cd22560a1800a81531d7c3ad8a370bda176c2cb859b173a2bcc23380a9001520c685988328eeb11bc23d8b9d1506119c3b6c09f001514f62b9875f0eb61d442f185db109a213c42887750ed61db43d787a5106222543cd84bf09761c6c33c84930dce2d8c2b28bb30dda14f45c2815515c604dc0768af3157a) (q (ReplayFast.packedGroup 6 0x1f661c687d88fdf074c1b587ef0f9322143e44bb78e1e1c2a5dac649175f110432147f586d6174c82b87f4975739845d4c0e91cb12e9e0748e9c8fd70dac17c87e50fd52e963f5836a97470dac3fb87f4973f03a47524b9b82ea02c2384c463077d187e384870f0c3e19243204b65809e2d9259ec4070735086e10d8b3c912321943edc8a30fb512b61c984ac9037224440d46bf82221afc0894b9588020faa5c6c17521452e2e05c8096970f003483b4b838eba1d6c2b186690e092e0625a839c83430a2c0d0478d90961e32420c82910da21025bfc55f07fd2df63ae875b0aba1c1243ec86310f9223e431888e96f3002c079811296ef03a465a4b75841e08025aacb55166a1d741b08b550dd62dda5b4c441046e19125b3c17502312d960ba80b496c711041f74b5798d20ab46554b558eba0d845b386e916d12cd637786ed00d92bd63ae81ad17021ba45bf4ae5a03e08023d0cb8f171a185c59a45cb886218b2091c123079a172c3d046858d0a17e2571c27501c52afe2d98506956f123c13e80e4950b0cac39a4a3d88fa41ba4ffc4850afe17c2328c7590ca1220e24680e28d1f1a3c2c3873290d709d41184849862e1c6a3ecc0130fb11ee62ea85d908751e9629085b108fe17c23a8c39708e6104a0aac18906120552288c1710a8221243dc44bb8c56220a1c4c511023d06ce00d81b282af063402c857902ad0d760c4831300ae055a1aac7550ae619e438e419f8cce0e4c26884aa81e30b4c28e80eb8ba60d7408f406d81e21d6c3ae801500da012407540f18712003c2f185ed033e0d5421b806d00a203c21aac06d07121d743ad8a3b147a0e1c1be84bb04622d541aa8011212912ee3ae83890ec20e1c1be8635045607c485d43898eba1d6c1c485ed070e0df40738a8509761e943a882308f4b1d6c3ae8b9b16aa016c3d24751a14212ee2f6819f00da178c21b84bb08b2426a25dcb3d033f01b400e804f01e103f600f800a81830074005406d89762bf425d875d0eb60e242f6838700da2a1443580e480db067c07e8bbd00de1d4403689ff01822adc02a861315e22d8486549ff895e03f40cf8c0b182e1d743ad800f002a03cc07c8bc717d22afc57280250046015c3cfcb79073901b6036819f183a03f43ae875b0ebe2eec1c1837d174a19dc1528b6481831d743ad819f147628f45f480c11836002c07e87610eba17b42f1838706fa014c11584370c69067e25d875d0eb628ec51e875f071217b41c390ad07b20394542879f033e042c0848b7d0d9242a45f180b91002301a0cfc4bb215a0f641c4875b0eba17b41c380e5150a0dd457a808d16ae094c3ae875b15ea42b425d85ed070e0e241ec80e5150a023c5cf83b7023202345ab81bd217503f6856879f023627fc25d806d0eba1d6c3af8bbb0ec20f0486483d10c1607140cf8c1d182e00c43be87e910060e6c1ce84010cee12d45b28c19035213f457180fd0c6a42fa0cfc7610ebe12ec30583d107821e7c08d875d0eb628f451d801b001627fc2f683870712067c0728a85033602e402581c500da1d743ad875f17760e0c1ba8bfd180a00c43be87e910060e6c1ce84010cee1e945f68b648f3f1d743ad8abf0eb61d742f683870712067c0728a85031a1d7c5dd851d05a6047c3cf885710de01bc23d826916c527fe0cf84bb219227fc57ec3d1215927fe4ff84fd13fe2f3457185fd17c52b8e3358ae293ff2f640368be10eba1d6c2f485e317ba138425a8ba4818301543ae875b147628f4060486b87b242b23cec66b1fc512ee3b0875f0c121d843ad875d0bda0e1c1c4819f01ca2a145ba8afd0ebe2e0c305839513fe01bc23d8269031a2eec3a885e90bb60df456e8651037a08ac4358b7d16aa21b41638355110e1e7441a9079174a145436986d50d3642a433b850716ca124c08f84bb157e15d40768ae497070e1c0cf87610ebe0e0c5ca4b75870e0dd4864825315b92bf60cf8b3c93ff1d743ad8a3b147a005459088118eb617b43b085db08ce18fa2e5c7f710210306060800a833f1d743ad875f177642b40cf90ad0eb61d745c18a85031a00842e588570f3e1d7c5dd89ff15fa00fc55f851d02452d8e3a886508b9742b42e58b7500de1d445b14b83a15a00843ae875b0ebe2eec1c485ed070e00dc071803d00762bf455f82d10eb61d745c38b9b0ebe2eec28e8055147628f4005806700d22b945aa857917052e1e3ae875b147628f41fa47678aea1d9a2e5c0210eba1d6c3af8bbb00de0e242f683870b96172423d8475150a2e6c071803d007601e403b805515fa2afc5aa8ae505a22e0e189876696eb01bc3ae875b04ce09a457e803d15092ade605875d0eb62adc5aa8c1b041e30325b0c86f0f2b215c3ca4af184d211ec063412183160482571c75f0eb61b0a1fac06b0015067e16882d315fa00fc55f40f18eba1d6c075ca3b147a002a05dc6671ff101b63ae875b147a19c405d806d01d62b8c57840eb81d6003c3ae875b147a137c1ef83a881d702ec5b0875b0eba2d540368a3b147a1d7c2f485e30bb62cf45d484df003a2e940788691100e199433185071756067c0758bb5092a30e41078c8681d715941fa800a81772dd403685ed0bc602ec26f843700a603aa05dcb750ebe1d741c3837d01761a62075c0eb17052e16007800a97071d743ad8a3b147a002c00e800f1679) (ReplayFast.packedGroup 6 0xe9c28f85850be11a1e29186e486c30d845d486e7041e1a1c5a983bb08822dec20390e1205d2d4e107908a8d0f2d4c332820f0dce0f441dd844108c643943e187d5034e07fc1008c4d04fe1a1a872cfed07d6100420583a70032228e0748d928d0f0bac23183d1041e1b9c11b90e5034e1ef43e187bf0d0e3fb442c88a30e7218dc35686cd0c1143960748c4d860a0ccc6288c4d1c063b3c17c8239051a1f9c83650afa01607fa5a9d0af077611041078b5321ca40bc873c40716f543961078b530dce2dec870c20f080e40e41f58a610f7e1ff440981a703460e7c42d8305096a12cc3108623177242ce38c90c110cd42be1078b5321170f045308b7b81d23b125a9c3d115fa2c6c1dd83bd000e000c220845108be41941d3851f0b0a10042f88b1fa05e1aae0c8818f05d6051a353c28b034d0d86272869b0d561a8c3538361163b03a47634b1b871a17e255ac125001e011a530c407073640e43fe436189c60efc2318441077a0f641eb83d50c262ea41078361211608040ff823714c22ad4320865d0c022d4c116836d06ee0af255ac7470c6e0af416d8ab494c308dc5308b7b0c021902530c3330cca18dc37a8b1d06fe0ddc15f80e5045a2c6c58f8a6104ba0c2c8594b1d8dca182c58e827303ed0d8627183bf0882422c27183bf06c20ef281ac2bd05b2044a1b0c20f04020bac22f83d707aa0e3c30985f9000e0d8485790e30a9e43844c690350e0d43863ad90e0a1c71c34385814d0eb6438a857cb6b21ca153c83a90af0be14396386814d200e06448484361800e0d844e390e10e160534871c1910b1e17c2870c54f20ea4244857c18f028d2ad619982bd06fe0ddc15f82d505b203941168b15156a29c45a683050316096c85750df880e0e7c24b83eca1bb2edc29a83eca1b708f40ff4bfd97fa1cfa5dbc2010c460bac5db50d987d611041dd90d787822cf286ac2a7038a0702869c193031e044a863d0bf218d43460748f40a19f013c866c175015d432e5b68650a17f0bf485f50c78cca1c3438587470e460e2a14cc29903b24312406c851101a0f32861c48901c942fe17f838aa17714c40825009880e402285bc29d036942ce0c690af88f6409a855c6f50bf142a63a2863ea11f091c0eb81bea11b10bc1d5508b8faa3fb424c83eea10b102c83cc0b900c541c60748e7697b32f641dd506f81d239e2830c407073e12541f65057841e102c81c87bf034d414e3c287d4a007012c8015045849e06fa81ec407196a40e422087fd07760f041cd50399fba205c42c8bb583fe0fac3108237176940d61948736a057070c0e08237038a407a812c3c108820eea80fc1ff2023402c0d150078cca1c843854ff983fe188411b86490c853fc61278b6490fb190c31f82370e7207fc356887d0fa530663e187d518313f8e16f838a9faf138c1df8441093230741f74cf7880e33667f883ea996b083c2038cab983a0faa653c7fd10b2188a60ec813103a3ffc60dc7691833068c60bc1ff181b071411b81be9817012c00c838d001530161c6907c96ff0e3c5bf4bfd90aa22aa5fbc70f0c9218725f6c01f07552fa610a840b0c452f7e1c7819715752f6622083ea979b007c0da482d905a0e7a5bfc19720f92d3e025815902992bce1c79076957b102c1f54abb802e41da451c61f112f191c29a8b62911b056400a810691172db442841238a36048a288c1870a2122160c4905282a706240a9487b8312423a439c337210903c60c580f090e306245a7486d8ade2bca3b3c5170ecd1dae2ba876a8f5f06243d74863831240aa42bc05316fd212e3ab8aba89770e3425d438983160e223a8c5710ea121263aa884881531d5c054480f8eb22af23f1c1890fc51fde16e90388dab1d5c36a46d38eae1b4a367c7570d9d1cf63a9873c8e7f1d4c39f473b8ea61cea062c18d01891b463ab86d08e2f1d5438b40cb831a032a063c18d018d19363ac864c8c971d64325411d8316047208fc18b023d1c663aa87188e3b1d5438e47158eaa1c5238dc7550e35193e3ac864e8f5b1fdc3d647e990ae203a3dbc8570f6d1e1e3f487868efb1fa43be478590961e123bdc84b0ef520a64368828904321b4410483f910a20fa419c8851065202e442880a908b225c42247e7912e1f9a421c8a310852176431887290b321ec42e478390f61e0a3bbc88d0eed214e44588708ba721642e9485190a6174a427c8510ba5213642785d28fe721342e9436b8fe60daa3f8c7f106d51f5e1c687d682df061c0b74171830e05c2064c18d019105ce0c38172947b16ac51e468f8eba1a3a542c75d15092b8e0ca8ae29107065444143a9803e0ea20d9c19703650d561888354900f006c4034af1831a2bc20aac56f02a92f1e3ac90ca978b0e348384bc38a4e41e25e0c2dd21192ef63ae903497770b7481e40e7832a039a070c19501c1037e0ca80de81cb065407243a7871a0e9a071c19501c50fee1c883fa87570e341d544a9872612a2253c393094d12961c984a497731d647eb43a5871a0e921dec38f07790eee1c783ba89570e4c25543f787220fda1ffc39107fd06fe0cc81be87f30e441fc43fd87220ff239bc75d0e6d07060cc81c0838706640e146e58ebe1b920d8c197036106be0cb81ae836b065c0da474f8eb61d3a39ac75d0e691cce3ae87328e631d74398472f8eba1cba55bc195156d)))) (q (q (ReplayFast.packedGroup 6 0x21e604186ad976a02021b0c45107aa0eea109c4a506c2084c1b08b531d1606642fd8e93071e41f475386ad042a21e46c44c37837e18143214879871e066440046ad8bf63a4c20390390ffa21e486c84071026207442d87690c4618840ff8649046e19040e18739054e2cf41cf83c10ce60ef427186ac96a706641b08c0516a52e561e88b9507752d4e61b8c390d3617ec74990e507a20eec220845108be2d4c6c4821508160fac409885b0c421924306860903ca1a1a3f7c3c1038a4292109ccab042617ec0db8ce7041e334c6678f7b080e298481c87bf0ffa069c0d1839f0fde19e480e4ce7841e0e3c60e903d041e339c3e68fff034e0a2c7a24ce7841e06640ff8237037e07140d187bf10b2187c4008dc4842732ac2fd820f036e1b9c6738cd3199e3dec2038cb52072307453087bf0ffa0fb41e0846d034e068c1cf8597038a1fbc2b4851310aa18343e6889d0c92216c1094ce7841e06641c7907d207a3e2a655c5fb19ce32ac7a8828b2006415c6e85003871a33a60cc90029957083c1e883bb088232ac200910099cf06646028fa519d2339c87283d109c60eec228845f16a637942059104a04b1d943df44a58bfa12925dac3270459187e10a840b1769129630f84a521c1316e29a8c5a8c3f17f430f4c5b895612bc1cf45118b36144262bc4fd22112ede1e883a68c3f12941b08e610c3e2edc72d4bbf8ac212aa5dbc407176e0fac2209096976f204c3fc90d7111713f41de4837899612aa30fc3611cc2308460f866d07a22c6c00190650776131c260845120d512961b0820f094a101c2fd85fd0c3e316c62b903914c21efc3fe81a703460e7c28987ef0faa1f347f6885b07d60fb4310846d0b2e15a44458bb88fdf144c1648407041e08040ff8305066643ec12c88130fde0fac1f683c90b2e15a43fa461f8dce083c203861f0f861efc6588fed1fba21641cd839f07d60fb40ff862108da165c2b4825d0ca2219442185408c3f083c20381a70346187c3ea87cd19623fb442d839b073e0fb431186210a2615a433c8bb9097a20dc437461f8c3e19b410781ff0402101c53083c107760ef4220845109de0fac409885b21f62edc0c28bbf0aa5187e10781ff0402101c63190fb14c2204c30f4c5d8faa314e6588fed0736187e81283ea894b083c1b084a518d219b430f87c30f7e3fb47ee8859040217ec2fe82eb1daa317462c8b1b21ba000c20083ab074e13041ed8c528c3f17f430f50e38c1a1824845c2e50dc9314e2a98c528c3f0d842528c690c3e2ef62fd8ed48c3f19b41c9820f0c2617e400380030c3e21843b482010bf60bac8718561029a12ac385832b099a2ef230fc66d072617e4001820f0c3e17ec871840107da14d484584aaa1c70eac845c4cd2115187e33683930bf2000c107881d0ed208040ff82eb046e158430f8bb70e8a100487183a698d317ec2fe8ee08aa7151c2a985f098a719b438691090b66314c2f844a5894a0d8427e8c68972b11045ca83a698d3443c3ea8fed0bfa3b646328c6907a20eec22085b108a20fac5a9840b1b35444600c83a6a21f083c10085fd1db2319463483d107763b2c2d8845116a6366c141905698a7131c25544a5841e0d841df83bd088211fc87283d7094a1f547f683ef0bfa14d48848ed8894b08040ff82eb08be118c886866d0bfa314c62a85f10a8e12942c3870aa21b3b6411e8e2ca21319b42564fe385361a527ebc1e5037d18760258159002a2d3c0a48101020e0bf417f818f1fc50d861b08fd7221218742fd906f03320e3c886844107760f041cd87fd1fba205c42c80e910022ed410a8d80a21b0e3c0cc83eb10261fe4074839f096a41f474050718eee00b27ebcfd720e1442e0f282af038144267eb840720e31874838506182be051a7ebc3610c3a3f5c10a8199071a03a48018d809faf3f5c30e85fb20dd3f5e1b0861d07a243941dd84411fae0fac409881d10b61da40ff82370386066434d86210c92183430482d70a4630143724fd787a2100420583a7003221f60748d808c3b0d84107861d1fae17ec8308c1d10fa101c8685107848e42ce0f081bea0c30d8430e8fd7041e418460e887d87da14dc1078c1d07d6110481582a70dce40e43df81a3034e07140df823703fe1f3442d86210c461924133846f062221f4328867521654186203840b06c218740cc838f20c1440e0a4819102c217c2830c0e9100236ca7ebc4e51fae440c10790390f7e1ff460e81a3034e0fb483081c50a6a32dc65c81bf0382091c15790c71e820a2c7be51039fae138c1079103077d3f5e20384e5041e3f5c86850ef8f1a1f5230ec3610c3a43bc882c20f20721efc0d18c1d038a0fac0df81c1088208dc15381ff0f9a216c310864910fa1b343055103888232aa877c20f183a43ba30ec3610802102c2fd910303320e3430e510387a2440600e83a68c3b400c0748db48427188430e82130e3143fe1cd806321fb1e1c40150fb86663ffc3fc885b034e068c1cd8621060a0b2412c8477204d43e61df83bd08820f0466c50f78ed207fa87ac3d1077543ce0e581a2a1e3004c83248919122090a86ec20f21b943be24c83eca1db1edc1b543618bfa0d82875d055114d43a64148850a1c70f6c1ee8b1b000e438a872c3d107790d861b08c4ca1c317ec72e508b9d8e1a9c7724c4d8bf62c725a9c01920ca) (ReplayFast.packedGroup 6 0x1d7c304860b0bda176c84d8467184206641278a7b219d30863b0875f0c12182c2f685db2136119c61a85e9070e0e0c1be8375189630840cb81f107ca0e3400f9094990308dc7534c21815631ac3b0875f0c120f0430581c5070e0e0c61081f7041e0f7c8b38c5498c302ac8ae4c358ec21d6c3208c810156337c63087610ebe182c86481bd186a429e107902a98c3429c630846321352e6e0278b9a94f717b42f4803d14f61f5c1f250a78ec21d6c1c38375214d44a628282bc999b1d7c3ad912898c333342ff8c6099eb0df41ba830099c702ac6718cf495eb1d740d68b8f0dd62bd23d0c7610eba1e82601c2151d4d2fe61c3838306fa0dd4601840b17f2101c601c0ab197e10246015167880e429261ec0ab187a1d7c3ae8bef1806068c20487c316762ce46588673073d45963af875d172e185c59c515b8156456c678516385a21b528b0c04b02b2021a8afc5fb19e54576679820f1881456e1078c8c80df2164310406d80de185403651598f1a1f0a8abc0530abe0ff28aac20322a743bc04c4791804a1e428a7c2370c8144ee1c7913b2291452e3348b5ca14f094c3204c4381560e1c1c1837d06ea33d4621820f19292fbe853914b184e08545f7514b841e08645f943a380220e8a671cce3080e331a850c7a316d314f40b84b35966a1d843ad81ff16d20fba80ac2f504052b7664380e9206516fe80a83ea8747076c0d840ab8156086e1e090ac81572b743b0875f0eba17a41c3837d06ea086c30483df0b7e18bc3168431074608ac8648253213602ac8445019a29618ba10dc7610ebe1d742f685e90c1618240e2901904360f940f890a10c5e1004102914f214a30842ff8c30a29f086c65c85ff18a9406685084010ebe1d843058add229206f4864875d203231e4616914f205540663af87610c16452486481c50eba40648a7c2050c5d406656e8237229e40640ff51518ff21f328a7d0a5184d45362f185db093a159263acc8701d231d28a5c401040a3a9e75383eaa2932b743b0875b070e0dd412984630c7d451e3b0875b070e0dd4129845d0c7d2df63368b7ca28b066481f50b9a1720e6a8a1c7610eb6115c31f5141838a08140d147d3911e1f4a89fc4b5093544f61c7913b833217e289cc205226f404410049c9832e272289ac03701cd44ce5e38b6115e144c65b687a89fef3fdc3ea4b35966a0802897c3f10ac944b628283bea25714141de51298a0a1b222e5c5ff189516fe3b0875d0b9616fa893cb6d115116fe3b0875d070e0df40cb85bea24b06b437483eca247000407180e104f2011a890c01f074d447e0f281c0977f19b45df511d8782183288dc34922330b6415e5117816a02c488ac26f01cd444e40b83eaa20b1e1c40e50e7a18241b283dc6070d293fe662e820085330a643368393042633560cb85f898af15848844b958ac2315a55dc39320ed29861c990948c3f0c84135838a853317f430f8a61172a084c0cb829903ba31a476c838f19aa085455d42998426184c1f3907b220e432483581c1049a0a6400d8ff8a0f731a476c90e719a92ed638687070b022ed281ec21503fd33562038c5d03fd2e5630f8a61042617ec5ca81dd207a31a25cac01f036208140ff87d51fda2e546688cd520f63b82818c24d206141ee847801f036243140df81c10642093416a838a8c3f17ec2fe861e853343240ee819720fa002400290c503620a64190907b071617942f78191032a10d40404b1d8a0e044a30fc21314c2441458e801b0c3d443e20584071b6540e620584071b29187e109861f01d23b1c88381dd219209340e090c503620b541908c9d0715187e1098b7f01d2187c88381dd219209340e08ff9a18a06c416a83210716064c2f281910bd61384080461f9d8a3b3c20384b51fbe1ff47ee881710b2080c1f6861f05d614d45a78d92963b084c00d821320d6441458e821320d62dfc0748ec51d9e101c25a8fdf0ffa205c81c8ff907d5441610981970c260e3400f910503ba41ac86281b1064241dc83d5105a07a2c7287dce1b078e343287bd0550da943c60748e1ca047408c2a050d7888a0faa804c12500853fe622082050c860eec30281b09c0b12041dd4c4d8c8609f40594a61846e084c8358a610bfa17ec77085fd1899298611b8213201241ac2fe8213207a298476c8e0908c643c2530d03d042617f41c790d71ff20fac2208e0507760f043218605003606c41028a609c0b2d947024ff9871e435c40987f91ff23f7c25a8b7f21c303a47674ff9903a1da4409885b1c0a118c7fc821517be365286bc1970816101c6ca8e05002e3f82804c237042641ac11b90d70bfa084c11b90091db2101c87083eb088243c61dd86430782181453090e7840a08540d880171b3543861c781971026438455dcabb1b35438642d8ffd042a18840318649017243646965009871e08dc873900907d611041dd801b032e184c00586430c0a197486281b10642012c118500990261fe480450dd842a018a804cb7f01d23b148048ecea1b307c41ec860ca1af084c81e906b83ba06fa82bc21520f140f6109801f071e1a6c57e90f521ca0f442d883a9074e147c2c2847d0be2064c1b9818f07020af40884ea7a1ee2072252c4af1fbd02261ef90f0810b022400080848427084c25283930332339e33685f8995706f48154bb5864a1cda5a9c2db0dc9)) (q (ReplayFast.packedGroup 6 0x2bf630b8afc967713fc33584a896730cc4160906c966f15ec02e861b164b02f4540871a95fb098c32746c18b660d34360874e95eb10741fd4ad3865218ac39a4a4d949a016402e8a64949b2b4c02d8a4c95bb09f40734a7b8a4214bc08b49ff82ca21d600a80fe90232dcc08f47f7842a437482981fe8f4b10c488847a18caa1d841a8863e8ec31954321475f8afe1614255475d810e020413a80e48eb710cc34ec6550c61187e0f282b1038101b6036861e8c3b01b430e45f180da431a2f6c06d2205154e03685528bc701b485f43cf80da27fa1c5c06d0f490e1e0369072870701b483a437d80da1fda1bac06d20fd07f603683ce817701b42f840ab871601b60fe806d0ec21d7c3ad91430c82451c30590c9037a02ac05d85fb214e30c205dc06d01761d843ad8641228e1d7c30581bd219207f45c18c6120563102055c06d0176450c5c180ab22be335a0fec06d01762df463a40bb870e0e0c1be83750bc602ec0fe8c910cd62b720fec06d0176450c2fd8c7e817701b43b0875b0c82451c3af860b037a43240fe80bb05ea17b48538c2a8bdb02ec0fe80ab0d3907f62f1806d228602ac0fe8cd70bf617b20fec06d0bc61d843ad8641228e450c05d875d070e0e0c1be837503fa31fc86485fb0f4232443318c8d054a0c04819871105162d6a0fec7610eb6190411b875f0c160714408820f202207f2408c7610ebe18241e0806d0eb619048a3860b037a432411b909b0882450c61885fb040631043e786c9100a138c1da47a180da1d843ad8641228e4324613469d99120bd465745ed99e619ac84f45e380da0e443b0875b0c8217e40cc9146854f40940d3421b996221d20d6c295073902ee05d8cdd228601b205dcc950ec21d7c3ad85ff18de182c8648c45188632ac320406d902201b405d81ad15fa338a0d6c06d017606b4663821b0bc602ec0368c6f187a30d440887610ebe1d6c30581c5167a1fec3e385fd19f23334153914f0375178e10d806d017606b466390c9188601b405d87610ebe182c86481c5214a31120d6cafd102101b63d0806d015617b42f1843b003210d2036c7a1002a1e8405587610ebe0e1c1be806d046a06ac305406d8f4229ec03680ab00362fba036cc3d0ebe2ce403681ad0d3a30d43b0875b213619042208c8094f7204461a8afd17f11e8661e8811186a02ac1c3837d16ae2bd40cb80070bea29ec1168b5d0f42021c5f7897b08162c9257ac811187a2d5c0368c3501561d843af875b070e0df484d913b0c82452c8a4866d15e608c457a8b2508162e4459b82150d3b1a746484b25986a30f45f98299180d2bd640890ad076e2c941c3837d015608c461e8b5700da1d843af916515ea182c0de8b3b16ed2d5e40885ed0bc602ac57e843496ab169c19f908096970cfc39f4b3b8d3e1a845b74b358ac20522592cc3d102230d42058bf30532452c6034af5986a30f46778299190d29ee3ae875b0bea1c123d0c75d0eb617d43cec13f0e0d17a6047808d1d4d176e2fa8705028a1c1a1ccc0cd008506b68a5881080db01b40d640bb986a30f43d084070bd202ec2f685e30156204457e84350dce1d742ed838706fa08b41cc8b3b14f6083c630879d0aca2d5461c4a7b8f420e6461a8c3d080e17a42f685e30156204457e84350dce1d742ed8c910f3a15945aa8c868f4317a41c38811017630f457e86e7186a02ac2f185db06fa0dd46628c2d0f3a159465e8c99060208b463c853f05ea083c59245e98ebe1d8430583870c1220441ec8383017607dc61e81c515fa30d42f48c2d18f2083c0d187bf183a3f7459a45e98ebe204461e85ed0bc602ac57e8435186a1d7420381ad14f60e6605d875f0ec20e1c3048811186a30f420387110bd217b42f180ab15fa10d40d686e907821b9c3ae85db06fa08b43d085650cce1a44257914d07320efc3fe8441222517a63b0875f0c120f0430581c5187e456c85240bb987a432405d85e915ea2d2c38885fd18d92d2e2f685e30156204457e8435186a101c0d6875f0eba29ea57ac81115fa17f462a45e98176432461e85ed0bc602ac4088afd086a1d843af860907b2182c3738c350eba17a42ed8af5198a33043ce87110aca138465e853f171e2eb45d88ba10c3219dc5a58bc116bd2bd661a881115fa1d843af86090c1607141e085ed0bc602ac21a8c3d0176101c57a85ed0bc602ac4088afd086a1d843af860907b21b9c61a875d0bb62f8c5f0879d0e2215945ee8b558a7e2e3a57ac407167a1fec3fe8777102e00c401791250ec21d7c3ae8b93172e0b4c28e847b04d21b4c156c65116da221a05dcc3d017620448648b6b176617b42f180ab15fa10d43738c350eba176c2b282ad0a7e337c67781ad16ae1ba45b842ad902243245b58bb30bda178c0558afd086a30d46358af516aa101c6708c55055a3262635c6e719e930f6055909f06fa0e1c05588110f3a33cc2fe8c6b219208b461a8afd0ec21d7c65f85ed0bc610d430581c5017633c461e88110ec21d7c30483d9070e0e0c3059063071e2002672c01f0361337e0558ce5080e32f265cc00d157529ee34e8b96902329ec61a87610eb6204466f909b0c8208dc22081b701561d843af83870706182c30485ff03ee335c63f8c3107be083c65c84071d4d337e02781970ec21d7c2f685e90c1618240f883e518430e3407e4a7b8ec2) (q (ReplayFast.packedGroup 6 0x4492913cebf04323642421c8931086150a912c6db2439488e2b183fea4431c3c8fb4c19841e306290fc0cd00fd487627b8b6ea437010c3f7c7ef0081486625a879e80df01bc3fe521784de02aa90ac4330175484e0ac81008847013421180bb089a0fea10dc21b0cfd484616f82d5022d483e2f085850eb9483613b827d0105482e22a8422a18701fc8618086a4130c841165207854a0c8c0805205983a0fb2901c191032a01fa900c2bb214d47ae191832123d60de4191832101ca01fa8ffc77b0f8547f618c82a4a3f70b7c08046f18e221bc28fcc167020147de0d3862310b21efa8fac5ff1c6d47ce00a843302ce021a8f8c3b107d547be15b824d038547b61a886c4a3d7021c244807ea3d30d0405544238832108a8f2c34123c92dc61ff90ad16e1479e1578bb3038147961a181c2a3c71d0c38251e183c607028efc081064e020a8eec167020d476e0c9819101fd476615d81c0a3af09bc07251d589de0f5c1de51d390060e7a8e8c4f101751d967ef87650ff9473e2fd8e26a39b160439751cb8452088405551c990ba19fa8e3c16709c147161e3839ca3870f5c27a83bca383138429580fea37f1b3433f51bd8afa16141fe4fe58262011a704c39d1fca0fba701ce031c1146ee026844f08320fea8dcc105236f046c0184e0d89e612a2616c5fb1c192d7e22b83fb185a0ffa2aec55d16be2dcc1ff51b5899602ea8d9c3c1225546c60ff81b9034546be1ec83bca35b21743e051ab85ea2dd28d4c2f504012dd6107900d16e9380e0748e028847108c05d51a784e2094a8d2c8590ff9468e10280868ca706343294b9d831a2e725aac18716a917b602585ec8247062c09148738b3221ca3f8c3310fe14446236911096730c1459c4c3198620fea078c75701e121c618b8870a33711f48cd4c8985ae3222679c41d19e541d60cb9074966f0c5459b4399801a0e623d7c7550f5d462628e9188997b15ec65e5161803a137c83244c187ba1302635c51d18d541b600a916096df19a45b748578726215a424c57b10911f8e2bd87e2971f0d4c83641db971e076a5abc52316ad2b762478adc95a7162c5694a858b1e2a128d0c48301c5467e19485870e69467632a860aa33711fc1d35199848e070a8cbc2bb0385465628c86d2a3271604399519184d6094a8c7c017044e06c28c6c25d0ca11fc618282c10fe1462e1368349037a094a8c4c2d30da51e6609084bf209e1e628c2c6ef2309194e134847b0ca5461e2b68714a30b0cdc39e51838caa17e48bd86f50c5942fe3a190bea3031edc0b8517f831e06440a5517d8cd613fc256517b8caa19028bcc45d07fd45de54080bca2eb013421283fc900f065c4035173899a45c633384aaa2df17bc2f28391071a10d28b6c18f032a02ba8b5c50521a545a60f8804094ff0e4453f4b23804a2c8a8b3c1f1036145968a487b0a2bf1b5c304515d8dae182a8adc23d1d4d44c689880bea29f28cc3a7514d86d6452e3d580bea29340a405f4b4b8b4e2d2a889d1130dc92e761678b9ca28f2db463f4b9d804609945ce5143909e44ee41f84eaa2531dbc3f850078afe401a892c20d03452b1e0c4818d030e292401d8ac6a22741f43a751118a1a16742e9510984ea039a26cc52b09c1134e26984d90175440e20e83fca1ff0ef423f83bea1930ca4863c26b045542fe334870ca15b0ff423e83fea143105c8ab509f8cca1c7c385509b8afe10ea846c21508162b92840c4cf10ed41fe2578106a0eb08bc4bd507380024272836c5bb0e9d404600c908c96e711f4336875f0cda44245b984aa898313048324cf9898a13cc25343a9871a0ea267ac00d1fc133ce57a85ab07f933c61e8860c99df08640d14ce3832a064400b808099c30e040c7837303260444894811299bf1d0c31f4cdd831e064c15d811099af06540c780b0999b072c8524c7d87020dec1c283730b97172c63e4afb831e064c57d4cc78dae1a4a662cc7d078e2f42660d0a1017d32fe2d3833f02e532f618b8718995f0ccc1b54cab8f36047a64cc193031e044261ec4831879325619083250c65324600b822703692b8e1ec83ba84670104023848d15c508be11783790465323620490fe99130b548624c87808e0104290848d0175320613682710c1531fe134847b0ca131e62f986910d2a0c9416e80aa98eb0e4c1c783910b62119c2f3850698df14842834c6d871e0e4423f846698d70b4c368421f844a087c0554c61843a088c055468f864a1a3a62ac71f0e0d12ee25d8698988b11741fd43a3856a070a0edc1db002241ac86283a3188707041a482d500d931062c08734987f077416d81c0987b09bc05280e2987316dc61ac34d0e9d30c600f83ab07fa448429385ab0afa11fc05d4c2d87760efc5d6c5a9175930ae204839a984f1ddc3fd839c980f06d416e81b08f0f1e1c43041ed802207b48624bf9817200ba5f9c77d005d2fbe2c280ba887b06c419090c4887310f42f0843897c7443c6db477d8efa200a5f0c0b91b012f761e3839a97670b8c0884bb183ce06fa5d6c521079d2e862bf8436972f16e42dd8646972709cc18d80aa97230edc2334b8f832a064c00881db00812e0e180814696fb18bc318832516ef162c3994b738a3e2dc62d880ba96df1d0c3614b6b80c600bc3bb878096bf15741fe4b5d880e0faa5adc63f014a19025abc6b916a5) (ReplayFast.packedGroup 6 0x26dc4d48ebb13620c5c2048d9110da1d7404080a3126d2eee0cc81971cae1f046918eb51d820a2c10d89a7035a311c00183c71d6e124407484f91d791f0610d8199035a3ad40cb8e571d820a2c6238003000e1f0475b9065074e16145dd84910b6616c42da85a9077626ac1ff8eb91d761114700863f016219547ed4bbb800606643e08eb720ca0e9c2c2821b035a065c72b8ec11d6a0a2c62385f5077a3ae43de8ab9940212b426085ab01751f0610d81ad0332065c72b8ec11d6a0a2c62385f5157226b43e083bd1d721ef49618ebd095a16ac2be84c501751f060cc8eb51402066475a81971cae3b04145821b157226b40018007093a049402381c5034a1e3c3e0840110ba0ff433f8ebb0d9a101c30486551d7d2ae60cc8eb5032e395c760828b0436269c0d68c470bea000c25784b5072e3af44d484a9095604143af85a92519086e0cc81ad188e000c10d8eb9077a0eec2d884911d6e2eec0cc819704363ae41de91b9054a0de475a90630c1e148c96486e48437066475a800304362ae475b421b833246e45f78197054a0de4831860f0d9a395c69183231d823ad41458003078e46b408084af04360e728dcc2dd05c2183a8d6c19703323b042fa82df01ea0a944f08379096a418c75e860f0952148c59d86e497df06645f78eb7177704940cb81991d6a395c760828b0006001c02381c5177607d41528323064a0404257878f0802021c3198d91081e3afa5f7c1991d6a000c55cd1bf20c91ef64d389ab075e26ba248d065074e147c5f741ad833206b4761849107aa17ec75c4491835a179c32d90e2835b000c0cc80071572100424881ad0c120e9c240865f1d6e0fec75f84071d7506b624881991d822ae420081971cae3ad41458003000e0f0423f848b07b60f841fd860b1d6e348c75d81c5080e06940d68ebf0f7a12bc3188777177646e2248cab9080206640cb8e571d823ad414580070d9a124423f848b07b60fec75b8ebb080e3afc318862d040a1c3c0d3867da35a19f2248c6dd157210040018199000e0e9c75b91c907f63aec20384091d7e364432f86310c1a124413a80d920c547260cc81971cae000c55c8401074e3adc36e86cd1d823ad41458483090218340e292cd034a269c3e0839723914b2627d8a00957306647608ab90dba4b3c75c83d5077611f424092c8a59f06647608ab90dba3ad40cb8e570516196c9648485091211f430692cd134e26ac1d789af0d6a18fa966c19700060a941bc900920c54b260cc8eb5032e395c760828b135227dc1528321064a18c44bd89fb0c2e3afa55cc199032e395c75a828b0cb6182430583c107b6071455c8eb69c0b0f547028608a58b051c2d7814ca37f133c500c0e91d79222e0cc8eb5032e395c00190651d6e222c2fd92c9258a3b0c76089e105160ec41d989ad14022834966839f0f1e1ffc0e2885d237e183a966c5b10332000c8328eb7188e3ad42fa8401259a3afc07484071d7a3aec25584f10a8a113c05d52cd8caa18345dd86309117066475c819911164b2e9608ebca58b4b140cc8003095e419475b85fb1d864b2476084b509fe3af2964c1990bf63b0c62385f5250a457c93086d7064a197430782dd01561d34963c2b90d894b160cc8003095e419475b8c470bea12a41de8ebd1d7212d42fd8ec11d864a148af92610dae0c9432e829b0d8e0ae405552c383324b060748eb4a57f26744b7861713414af60cc800aa5770a8c86252b9a15a163421f52b782b2430a95ac1c50365115602984548ca71d643294b558ea62d52920c1991465488e1c8903e90e31d544384cb9833232e23c9c0130f25411e0299240839f014c91141cd839e073482352b382b2051a958c2df05494abe29a814ea55b158c5a752ab8ab20ffa7f0c38f1fc14aa6332913ca54f09cc1948230a54b1c7c38252a388ae0efa950c40108820fda94fc391033241f294ec1e703814a6e1c78b848963100c258529983e200448625297800a310a94ac45b07fd331e3318cc6a5271c7c31952918caa1822947c3ff0dfe18fa174c1f505d14a3609980baa5171a0c31752898a3e1b1a943c53f080e2b92942c6630dae1a42941c71f0c594a0613c80e4a4ff1954306527d85ae0af293dc65524a949e638f8696a4ef10246ce527583ba06c2939c2270eb548fe2f585e509c248fa938c5810c5911562268455017610842a683fca4df10241068ae4a4db20ec276522184ea48223fac28b235512ce1439220896312cc25887f4a4d71b5c36252698a7e0bd457252618cc64982933d02d24cb05cc931c7731159498636b8694a4bf05843ae525d888244b292dc4dd0d2d496636b86c2a33f1b5c0da8695233e1a4a621d06b03ba431462181b0a4af162c21f525588c6093c32147098a0a1c22929c2050f3d478615791e0a42b10ac90a5251a49a3062927c20f03fd49362038c5290731eb441c446188c20efa925c1a72493314c3e152478ac645d2922c3710459490e5408848a483158c1fe523f83260dec0c88381054a040a91ec06f073d48ee1948706a417033404045578e322a043f14423a416155c2a58422a4170ffc90583fca4730d241295037a06e055a91bc27d04f6011291ac833097948ce3c287c2a463085410050fda1fa0192917c20d205548b615d902a9087210c38d522b84f24682914c0411106011a60bc20d182e))))) (q (q (q (ReplayFast.packedGroup 6 0xf3404dc3af013505062e8836706b2171409dc651224e1cfa053c035021206240338187006a063452480391582035c56380a7004204ec0db923903722b1209dc189030e2b042e885cf06ce0d8c0e987cb0fd20ecc1e640a78312061c03380350212026e0868aca806f042401ac067013606240c58187150e043c54a803511b6063451f88dd001600dc544827500d2038c8d0888309122a4c1dc8a8f15220ebc029814319920fa454b40378316062403388db11ba061c54388ed013600d4005818d147e029c246813b01c609bc01b413b8312062c03388db11ba2e1a053c18b0312019c46d88dd030e2a1c476809b006a002c023918b006f2a2c0fc8141151900d60c4818b031a28fc0068035006e2a9c306409b8312062c03388db031a28fc0c38a8711ba026c5c2406791d604ec476818b031a23c40d78199030a0c7403383f91162029a1fcc067030a0c741fc4067830a0c741bc88f1035e0664475813b11da062c0c68067231624f401a813511cd019e4758067245200040028b84835f04ec0ba81ae814f24f40538b8487f323c4475813b11da062c050809b001e239a0d7c8f111d6019c09d88ed03160634087818506f20c741959239127a04d409c81af0022239a0d7caa701c6220c8d0848907f20ee431a88e1035d061609d8a4111e223ac1a588ed0316061409b80ab026a003c47788e504de291e1368040948323ac033813b06fe0b5c0ba800f2451239e47788e591ce2394005493d948a290c0fc8a4691e323ac033813b0696061419388f1001e2a62478c37f0456004464448eb821204ea470c93d18760834600406782760424006818b031a019c0668049116222bc005406782760d2c0c288e101ae019c0af80aa80cf23b409d88e101ae04dc0338075001a0d2c0c588ef11d6002c47382af04a523ae7ec88e591ca07e447448e791ce07e447548ef91de23c400548e1801a04ec1a588ed031606140c68c710082290c8c58a4503f204dc52341af83162acc5578ab1155a2aac1f483af199104ee0c58125030e04ec025800d11c2237c005413b831a061c0c581251482238446f92170022322409d8a9b04ea0dd455181f1242d04ee90b8011030e062c09288e111be23b40d7813b1542428c64541af840a485c00888ed191206340c3818b024a290447088df030a06bc19190f7153a07e409d8aa0a42f056c90b50a3a146462a90bc125030e062c00788e111be04ec4768125030e062c90b92cd1536003c0c68a4111c2237c0c28aa103f22a7487b82d715474b44551888321472fac85152d18782011a966c3270455485e0c681870316049452088ed04ea09bc54d8a9d03f22a8400781870316049447088df027543de1a49216992709d41154beb827a002a49ec20f042a2faa49dc93b127a002a645c1f9153931c602082d71531312624480770b1a10ea611d0f711312a9e2478c48954b0d2c93e4a99864e02ac1398a9891db23b46418a9f81d231c254cc275008123b64768a9918e20e4c0078125020a03fc2688c8b0516308c0cb8ae10726062c0c3813b026a0a0c55048ed95320e4c0c58187001e049447680ff153e04d45c24a998726062c0c481870042049455280fb11b62a1c966810f0282050c62b8a8d152e324c34786ed15312a96092800f05aa2efc0808c930646003c0808bbf0316061c59d8aa503322fbc46f4aa582ba0e4c0c58187001604ec09a813d15422a940cf86ed0e662a9a264c4c922e100ce0c58189031a061c543803314914b3e0868102a59b2e145e7480f96da203a8f4c2d523d1093612683a28467003c0928232a59307748ec52c387b61832946c57d0b5a02ea8e4c01f218946b67768ed7081e36621c1d1bd070542a616f8110846b09d403a8234974b0c141648ba4989309f40714c47869209c40554a0188be42a2445c6550f7b18c431683290b0e1cca1c1c51f16e106b6624838309a206b21eac57d0a3e16a405d438383323ad450081990f7a311c8d683830b52152405d91c91d720f5444551c983320e0c2fd84ff1d8546fe821860c8d031a0483251b593f641d430b89f6a35b17d47068c4983324b2a36cc5230db2312285dd0bb0d293f6e20483ec9d83059c2c84e578c1e3806304827b20c531263718531022e044c5f7c34b05792eee856909107fd2ae616a82db0d2521b618087c1868a05223dec1ad03323ad4074819f1d7913be0ac8148835b066475a81ad1401086e2d9870c835b06640d68eb709de086c62385f50006133c340c3ab175a12aa0d6c21b09de14840d68199188e3ad42fa80e91d7a1a0425784ab0b52152405d46818332065c72b8eb51d82086c1e084ef01d23af429081ad0516311c1ce88030ffe1f1442e81a70d021ef427c91b48f7b1c3c10284ef0436066462385f509562eb44f886330c363afa277c1991d6a28040cc81ad188e17d425484ad099613142aa80ba8707066475a85f50952280210dc1ad0332065c72b8ec11d6a0a2c62385f50006086c4d387c11a460e0c1de8eb90f7a0f1c75b9065074e161455c4383843606b40cc8eb5032e395c760828b188e17d40018bbb1d720eec2d884911d6e21b44d684b51d7a12ac2778383020d21b60cc87c11a463ad40cb8e571d820a2c10d89a70006311c0d68bbb1d720eec2d884911d6e0f2c1e48c49000e147c05d85890b0e16148de857d121e) (ReplayFast.packedGroup 6 0x32b43c9c6330df6335235fc1ab0f9606f40388c97194601ec639853518521e4c00c86bf17ea0bac37e820d211a2b9465684010c651e4e0de8c29070206540c8837b20ba2fd410687930802102c65686330e3e0a948ed47938a6a06f40ca818f07da204c40e8ffd0ed2018c0ff8237108a150e29a83ed103a1da40ff88131ffa06540c78193182241e42f48bd501222bac3c98a3d15d906ae2af8563104d01c60de807117ea0e546398195031e17bc2f2819300f6328c21b8409116206ac027811318221be42a18c29041a42642e7c5cf17a91be60de8afb09fe1be464e4543872a150a0d5c5e50bde01c41ca8437194601ec5fa8c730a6a063c0c881aa916306f46398535194601c45fa85e50bde0e5421b807b031e064400081ab828e06ac17586fd211a18cc6564071809600540ca8191240601c404046f98bf632ca251c1950326010a24fc1950322293456b8a7d00ae2c9a0dec1bd093e22c486984a300061be2458c49f037a063c0c881930226127408046f9872617e224fc193031e06f40c8814902261be424f839310d3001c2fc46f986f60dcc8bf84ab0cda0c022f5c41d074d06f60de83ad0bd633740de83ad01d21be2422c04f015d17ae2f585dd031e064c58e41bd81d2334467081bd108a4aa441348458bd6179427081910326040400d923e837b33848b58199071e0e040c8837b032600748ed8101212a019c00584df054a06f493a4827831e06441bd83730f960c0402981468df331942ff8cd08d7f00044224231881608f460140fd832a0644534805d149d01ee11880fd259201ea2e2c66919a908c62e2804f04611aae02781488b8b01ec07e81bd0df22b82118c0fd0356063c0c881470b8a05220dec0fd00f641ac64c918b00f606f41c085eb0dca0dec1c2804b233a08c207ec0fd001201ec1c0818f06e6064c08882bd0d7e33522e5c40115c903f60ca818f01fa02bc66b8441046e1aac670838103220dec1c28373028e05241758535202e172a0d5c1ab0f9503f607e86ab98be33842ff8cca81fb209c67085dd0bde119c1b9919100f6065c07e86ab0802338c5f3840918423052355c827040a21a429a86ab15c921160c78191028d03f61028195108a111462c90db047a1f547f688dd117a03f445883ec81fb065c2008ce317fe102407e8cb691bb436c3ea8fed047a11140c78191011e2b1445883ed080201646718bfe916314d4434c18f03220522422c20506f60e1458f840119c61d84118482799c231f23f4c7cf0f8e06ea3e5c5dd06f617941b983010aca45fa0d5c18f03220dec1b98b35170501ee03d838506f608ac0ca81910356012c04041ab800600141c2837b045600040d547319fee07fa381c1f70c1906ae38185f880f706ac1c2837b045601ec1168431192e0e040c8837b032603a465d91db0202134415246f98bd617740c78193071e0e4c08881130576141a1f9c66923c506ae1ca818f032217bc2f28071086e06ac1f883f3029106ae1bd838500e208ac0d581bd803606f20d5c6f9070a0dec038822b03561cc42f285ef072a10dc1c882310c5217ac1c08cd50c1a182c1f286e50d620efa37cc5e50bde0e540388437070a0dec37c822a8e6301c42f285ef072a10dc1c2837b0456004437cc19700cd06f615191da80e301ec03881bd044e45bc51c44a1894217e22a1c5eb032217940c991db02020a8c27041bd80e201ec0de840106f60e1411684250c52150a0dec395040a10042ee85ef0bca0f9c21a8437044e18a403d80710df21cc40de8c25185e1f2c6048467088a3a9c11b86428f9706540c787ca837b1cc40ca818f0b9e06f43e5c24f015d06f62f783950bd60f941f385dd08ce190c30681c5037a42948158cc48e07063c0c8837b06e61f24381866d17051c0e2ee818f032217942b28703028d1f262f585dd031e17bc2f647318332417a37cc5e50bde0e541f3843700f610d43148227040a10041b987312322190c22086f9183e30948ad8c088df30e041c286f903ee0fac40987f9223a0e6a398c5e50bde0e541f3843700e206540c780b1080217bc2f2839507ce10d421b822700f601c4102844108c645b411b8ea7184a1be4398476da15e43ca398c38106f60e141b98bd11896331466646f9840a173a2a1c2051866173c61985430332417c5ed83950bd617bc1f28ccb078e42942e8c1c50c19173e0ca81932435171638185eb0bba063c0c88193227a2cd466e8b1c8a872f6c6198381070a07dc62f911d1999112e09484d702010fe626a84db01750d6600d835886cf10247f441158a5604521acc35903650d8e00f91c906b32e4c0da42938a5a2d4a0eac7311882132439a41d384f2039a0dcc51f0b0e02ea0c2c6f9171d029e160827f0525026e23e84370872162c317406787222be201bc3e90ad6213401ac8450a8500ce01a81090312019c0c38035031a292401b8905158e241c01985d10b8a061441381b90136029a0dcc905120e022c22580a6835f0ebc2254185830e06240338021006a00dc0198ac70ba2173c40581af030a2b220d7c189030e2414483818d0eda2922053c76d159100de01a806711da06240c681870042029c01b8a49158e00e45538ac1159a06bc56491a1187a09d45628ac303721f244348bb883730d9c1b181d303aa08f41068be4835f061c0c485d10b9e2ee443787e9030b)) (q (ReplayFast.packedGroup 6 0x246446d892b0eaa062c28e8aa31556226438d830b12260c0438280370c6e246a01bc59708d600da555c51d19552a8e37386ed0602244a41bc5890b0a20dc550c003000e065c0409221010d20de2be86a50bea20da54ec5e10baa0fe243ec87d0b12242c2c2897b00b222e4531857d130a161c3198003000e021c0cc8a9d08120fa476d8f1712fe30f44b7823d1c5e028c0a44a9d800e46f42c385850c66298c7ae84cb01d23eda531c58910fa161c4c5857d0b0a25ec0018007010e46f414385e10baa13741fc84cb14c62a744c58615130e26142fa840707d237244bf87111b9a18dc3824a9d9bb603a46db4a638bea065c207840b1d123e147898b750e220bac3858f8690fb000c00385890b0a021c2be8587237a17842ea8567032e0fe42658a6310fa085410c86f98df239b243ec197153a21f46c44a9d841e36a454dc0e91b41298e3198003000e021c531891915331a9454bc19714da0834538cf2b08123c5a536ce8d08123a7a531c1970c66000c00380870626298c352805d13ea29b47528e9f0a7e29be92180be94db0834535cf3114cb03a47844a6393f601743524895841a3cea43dc92d0c362462352cde309cf03a46dd436581ca0d9405180a515cd0d9657680a11601048e12e8cae81e314242f380f1024600841b28b4914d61d6407280e700aa22142d0859d15de028c59f4365804214242f3818b0b2a0d9443d85d300aa1eb407381551646298a1b2c11b0eb22d342948102824714240c581230b2a139c2e983650d49139e3d690b102aa04841658b048247142458882cb0d49032613480c881e314240c5875705a603c40908ad50f362224427859516564654273812281e31d5c36684e30a12179c01080f100aa221443d85a10b3a2bbc5358b3f01460392078c02101ce22545328a6b0ade16540788b2f004a29c2535cb2b004a29b2532ca6b165a11ec5324a6b804a11dc5374895965200945354071803a133c03840f383320e4c33582bb09fe2cec08b8119095a03cc44a4a9590061f143fe8fdd182d08ce2d583be80d30004092823300d20102434c00910d12a4e0ba811295230f1c2228e08951f2a2c7794a8d841a1a9a545c0e91d992a2610681a6950f17ec77d4a7d82920c7418046c9857614141df83bd03860704303863d0d9129de092811294eb3efc1458e9e83c7077c0f180aa94d30f6c1d34a5d8b620e9c23e849094b7083483c4a598726339a52bc38f001a065c1b981f116b229561ec804494a703a47824a4f847a4552526c38307fa01dc080407180e212a2525c47f0916337a4efc9dd13be17e2524c003000a17e2340d1bb0a9602ea038c0710d01291603890f6892301c424843f980e20fe20dcc0710371290e0388c46870701c41c14a4180e22eea51fc07116e128e6038928c87ab01c41ea493d80e247a21b1c07106c50d660388358920f01c454c48f180e24a5a476c071242923ae0388c4288ab01c422a442380e2108a2aec0710ab923960388b5e91c301c48e544d380e2134a46ec07118c122f60388c78843f01c410f48b180e2321a422c0711759209e0388b728f9701c45c947c980e230c2036c07100d917c603885f08aa701c42a945e380e2178a1e7c071079d0e2e038838a870f01c41c347bb80e242421bec07106f907f603881fc817701c405d40ab80e202aa3c9c4b51fd11be60748e668d7f01c433583ff215a12b422d91d08d5701448bc45ef80f244222f4c01f03624484314860c8bbb013c0be91168b9f13e42aa84ac8a87069c251d23320f1127e00e80fe870b13ec62b4381883a18b21bdc53f07d90dce00891668483014462241bd841a409489241ab801e04020cac7bb1025064e00792bc832320741f5418f8e2247da07ec5750ade126a03dc1cb034901c60de807100f61f245fa407b80e201ec0c781910d5501ee0de8c1109461afc2a1807b00e20e040ca818f03220dec1c283730f26094c0fb80fd18962f4461281cb0172296c5258a5314b2295c2b783130b36090466040fd870a1afc1c084a30f2607dc1b982530df2173c2a1807b00e245fc1758195032603f460f8bc90bfe08f405c8c2f14b2291401483d114e903f60ca818f0322083410087d50f0a03f45e5823d14ba2b9c56780590bd103f610685dd032a063c2f78193017206ac83c8a551486295c049840101fa00a423383d1093d1e4e25186f90b9e0e342a186bf00f601c48bf82eb037a06541bd8373033231cc1808c2917aa083405c820114da1f3c3ea90130f0a41e420083e90816025c65682372305128e25185ce8df3150c0de8ca28947004c1ef84a28bcb083481745cf8bca17bc2a18055086e1afc03d8071037a06540c7819118e6328c64b8c291822052484c8409041a00042e746bf8a8601ec038818f03221afc0a4800124e91afe0ca81930d7e00448b446bf831e06440388149032e0004004854300e206f42ee81950bde0e141b98c7319461f246278ce117aa42545fa8467193a30441298445047a02e453b454380e2063c0c88053029106ae05c820d14b901c60c7819300e21be40894071837a06ac0388c97071a328c03d8c730a6a06540c78191032632a43e586bf032e007c84a905d17ea209c1f68819105e150c3c983a9095e126c27181128f2706440c983a10201150e1c681950f2632b410a854314cd209e1c684010816) (q (ReplayFast.packedGroup 6 0x21f433883150c361c7444e87ab10221c840ae8003000e0edc04386330b2212c41d589d5155a153454b4895862a17d438389c50c361c7444e87ab112a2a8c49789db00ba2ab2551c3150dd62756489805d0179225644a8def00ba244a4e2c197139a27f43758895158e086410a8e74912b065c55688951d5d12c61db87210c66000c003815d010e20442c883ab03320c6448083010a9215340a2832f068e0d041a189c513aa24b448f8919125e2444482890d10f61d5418a85a7030e095c54b8dc71b7636746ee8de3055212c24eac9c5063224041808343068e0dc4390881102ba16440a2887d0006001c1db80870ce217842b38313017e1e8c29e89d5154628ec4a789a1197e022c04680e311a92a8e30d87ae93ab27f44a08995197e022c04680e3118d271618c890106020d1c1978721102205742c88145076e159c4c5890b131a24cc18b85a719812406390881102ba153c2c8487d82ba065c39083b71022159c2fa80030332001c08082df054a0db418183191546062443e870b0e0e15fc04386331202262c50989fb13b2017455580bd0c321eac51686390e86268415e81f904ae0ccc4e281ad17e23684154836a9203000c00383b7032e204408082df054a0c642fa872110fa1c2c2bf808715460de42f08901113a1eac3f1872b1566178455888b892030edc39081971022000c08082df054a0c642fa887d0e1615fc38386e71546177c4248cbd13aa26043398901131127562ef861b13e219cc4fc89018e861b9243ecaa31202065c408800302020b7c152831906060de439083b70ace21f45e2901110ee10b4513898513aa2b0c467805706ba2ab43d58ac7113a2b1243ec1971022000c08082df054a0c64003887d159715fc0a64ac38bc22ac243ecaa3032e2044001810105be0a9418c83030e420edc0038591010e21f45618acd1596017410c821513f639c43888e749597159c05e8ac70f5622745654acd93b2186c4e64acb8ace065c56289fb05e62b2610782f51b010bce6d184070a9a369a178c2f305e23682562c71115892b1e0cb8d8f041e36c2562c7191b5a0bd46de4ac390fa0edc3908003000e021c55181971022040416f82a506060de414385e10ace25ec4c589810c2a261c56080bd0f4e4154561839712f200fc3008953131214543399162958737243888dcc958325ec0cb8059081e102c45c80e304823e1c7a18f1323563a2243ec3b70e4218cc0018007010e2a8c0cb881102020b7c152831906f2178443e897b130225dc55680591172039c01d8979072e27467ca8f1705ea3d1a43ec3b70e4218cc0018007010e2044551819702020b7c152831906f2177c56089cd13a201746f58dc710fa12d43728b3b1bc52b062f08aad00ae2ace02e88c7156304940734aaf82ea051a556cdef1b760bd46d54aa3920220440018721076e001c4858925123e15fc5e280870c66246443d85490a9a2a8a555c003178a151c2a58aa3952e37ac6e384b51bc5298e32a862e9203001c0cb88110006040416f82a5063214d40a6487d93b2275c33989d08e4320440018197064a163c3908837a3f60a92390c581000e163c3908149068a053240fc91f072e2462390c5810e420c942c78aac807f00fc831472b80ae01644bd43b7832e207c1db858b0b1e1cac41b481f86422044001819720760dfc16f91f904550ede1908811103e14d41db8ec111b50ede19085df0baa065c1db920911da08aa1dbc87d15460c8440f867112020dc413a827314c60edc3064a6391aa1f8c3d5889d197a1b9c376830111850ede4808321103e2a8c43e826b04e60dc40c4858d0a6a19c400383b70fc61eac44e8a6319790ede40885f50a6a12ac33885df0baa159c5098a2d0eb211ec4778a1d0c860edc8ae850690fb2a8c2c6881f0a6a19c419085df0baa065c555861311da324c115837104d621f2555c58d1546249c49687551022247c0cb80030202207c29a86710ace001c11780791166063423d88ef1242042c0a44aa3832e09dc3149208903f2a8c40f858d0afe249240fc3210bea204434886711202159c46d81671542247c48c86130c5a180440f891495470c842fa88110d2219c4480856702a22a8c5138a130afe27ec46d8aa10c2618b430089e9103f144c1cb8751097e20cc40f48db832e236c1174aa382a224041908007032e21c43f186130f5608bc904889d15420dc465e857f14c71b9c55549018642159c0cb8055045e324c115861306e209541bf826b04ee0a94338872b0c5a16342bf887d1202288c51388cf062e11ec38e889b16da193a480c32100aa065c649822f0c2608ac1b8826b04ee0dfc15286710e5618b42c6857f10fa062440880030202159c00387af14262354516847b0eb20524477810b143923be2ca84950a1648d4427487d924a24b4459890d124e2a8c23d9187101e226a408c1970b0a161c54e881100aa21f4117832111b718b413b822a9023236c26e881091b716242c281970c26298c41bcaa1045d20460cb80f50afa16242c38585000e000c41b86330c5a0c8481d836f057e0b8446d8aaf102223ec48087e30f56227442486e70dda0c044774aaf944a28d43f187ab113a212437386ed0602275a408c1890bea1d5c28e881113f6289c55686e70e0a00dc31b8a06955b001c555c3010299204640887e291b7159c2fa8925125a) (ReplayFast.packedGroup 6 0xe44698059101e212438e86e70dda0a2c4eb8ab110570c6c559480f80b245da054c30f0ace02a4407889d0a32147428a87ab11e62784171858520c6277401c8157118911d606282170ace243c23a81c9125a180c302892b122a1464407c2cd015219d46114475818a177c2ea8007032e072423a862d0c5e15fc47682730456189e18d814c88eb085c48781c9125a0c4449380c50ace001c4ea91bd0b0a15f448c8627124a11d41bc837720c61f64325886721821c6c38e86ed0516244c179831b1561189e10b890f039224b41888927018a159c00180ff020e1374171857d124a189c55989130dda3dc41458fd28c4f246423a892d0bea1b9c38587050e360d1c44d80ab04da203c48640c5842e000c0628587020d0ede19481970c4e0bc613b822c8393000c2c38217020d031610b85670006001c1db8a65237a16142be8aab05d60bc44db890f12ae26a44d883170312071c0e481cb10562acc0a4831b02da18cc0438971041a377405e83e90f52293c4d5876f018a35e405188be9057085c4db87550ace17d437387050e36226c44f8b6d174608ec4c786390c9a26ca178caab14ca15f42c28007237a0edc2b382f1038e07240ce8a990c66262c485897b130a06244158985131617d44c687050dd23dc414587ae90570c443aa85671582261c31c863712de25fc11e823b0b2e11ac1f48ba310561122560c31108ea19348138867047643044b7871d0c7a0a2c4bf83e91eb92a660018007032e0c6c46d808104ea271411642f192d624241888a9905e22ac418d8ab30dce2c92559c00710d92ac600180070c66021c6dd42f180aa08341788952955729942be8aa3800e053254cc28b15352a2e23583e90891218e1978862938b1954316487d841a36723afc217135226dc18b85670dce0bf459b884912e2227446d87ab00aa02f21dbc007076e1d7c43e89c511b60c6c5328a818afa0532532c21713ab000c08349c5842e2406001881090fb085c0cc887d041a25c44c5828b0cf23b344c085850c6521f610b80030332367431988118b0a041a3afc21700060664003805510223b34446875f0b0a468a408c2170bbe1754001800711da021c316822904ee223407f857d029205341a2812701551d7e10b8567051626dc4878317017a1eac44e884905ea1c8610084e78f9a3ffc35343b7842e000c0cc810709ba132c8708ef485e30c6c46d42178bea20441db872110fa1a4417082170afe2404803870506320d1c05589c515020bc4532820f13aa057410b857f10fa240480383190e4217d4382834710221a4417080ab0ebe0edc54c84e7076e05742fa82170ebe21f4480900706321c84408869105c215fc3828347015627545408a6505e2083c54c867100060664003807f04f2035c54d8a8b039603a46a44a9b92d61ebc4844a99800606640038ef31bc601fc067826f04f2035c7238d61047a072c4aa4a659502275410b887d1202401c18c85f50e42204434882e10afe1c141a380ab05e21d7c0ae83b70bbe17540018007035a29946d488ed00fe3cc413e827901ae2a640e58d3694cb1c841db8aa3153618bc5324a9b93aa085c43e8901200e0c642fa872110221a44170857f0e0a0d1c055815d076e000c13e905d15352a8e4ea8a9b035a2a04408815d000617d4390887d0d220b8410b8901200e0c642bf8705068e02ac17883b7000e01fc13e827901ae2a640e580e91a652a664b5861712cd2a0610b85f50ebe065c37c89d5042e21f44809007063217d439088110d220b842bf8705068e02ac3af815d076e177c2ea8003000e065c5408aa31b1223b403f80cf1d4a09f41378a991bf52a8e0748a8113aa085c43e8901200e0c642fa872110221a44170857f0e0a0d1c055815d076e177c2ea8003000e065c6c088ed00fe033c73f827d04de37dc54cc23d257d2a0610b85f50ebe06640cb8baa93ab20442fa872110fa1a4417082171202401c18c857f0e0a0d1c05582f10ebe0edc4ea8215041a065c4e28b9f1cfd27560cb86f9043229ac4e2c6590c5d240610b857f02ba001c258814c912b2ac40884557892a142c27542f1842e15fc0ae83b70aae0bc22c8ca81197912c600384b08aaf0edc390898b02ba242c18b887d0ce2159c3738cbd22962272178c00705e225dc258c31910d90bc600382eb0299085e0ae8721076e204414385e10006001c1d58591010e18cc258821712f6262c485897705e2016445c854f0aae18544c3827d1581155e2a789d10812155c2a68f2a8aaf155c2a68f5c8aaf0bd42a68fc085e73d1c2048f5c85e30edc3908217131605744858317096225dc408897b0c66000c00380870b220eac43e86710ace0bc4373855685e30c5c2b38aad05e6153405e87ab113a1c6417a8be2842f12c41db87210c66000c003815d010e20442c883ab042e24b44fd89d900ba0bc42a68547832e0dac1078da3080e369a1b5cd83080e361a178c54f1559085e0ae887d0ce2151c48c87af120212c42a3815d1232159c408872110fa19c40018007076e021c3198895062a1d542fa86910baa185c4fb82170e56231c55386d7028e05ec3a74217939a065c5638ac9139a2b1c17889190312001c0cb81ad1afe368410b80bd028e1eac5c7836b0d6e0aa44dd4547876e1c843198003000e057404388110b220eac30d89c50a8e152c54c49c58ace)))) (q (q (ReplayFast.packedGroup 6 0x161c2c280c50ace0c3c05e87a90f56208444e884913f6281c1f4846b08210bc60b385890b0e15f40628567144e24941888b24840f001c313816682d3065c1784167842e000c0ae8106818b03140ae821713aa15f42c48aa3042e162448785850afa26dc0b386130a3618ca0b3c2170b12243c2c289a9007e000c0038197015225c4043861b00ba362a054c003000e065c117831b040d00fe0b480a9007e184c10b8003000e065c2c585810b0e059c4d483fd075608bc4b882190a8d05a60548217000605a429d89a882d3085c0b480a9815200fc10b85f5051611d41ae80c50dda1c7434b858f039236b238ec47501520a2c26e84cb0dd303a4799435d842e000c1ae847501520a2c10b8003000e1bb438e91bd0dd11c7610b85f524b63cb223ac217000614ec23a46278b122a0223ac03f0c2611d40018007032e1c742be8589010e020413a862704591c7623a858f842e000c8ee4475807e083c054828b0c26085c2fa8003000e065c1179075018a262c30a898708ea163c1d586970e3a103c3748f848e3b085c00180071bbe1ba61fe8583020d163e3099075000e46f42c7840f09ba377a2c7c1970c2608bc2c4890b000e46f42c7872b11722b743ec84dd1f09163e6ef84df1b8511d60cb803f0c2608bc1079075015203144c58615130e0a2414582170ace072420384750afa16244c2890b07d202f44bf87ab113a32f43748637131911d62fa800307561a5c6e440c5842e000c1ae40a9842e000c06280a906bb161c2c78106818b1bb4062803f0c26085c003819706ba16040b383fd045e3c14107897086bb085c4d48169807e184c0018197136e185430d89b302d225c2062c03f0c26085c06284750dda26a41ae840b12e2368430d8167136d1bb610b80030a7716344084475818a00fc3098217032e083c4b8835d080215fc2c68aa305d60c6c817822d088209ac13b864286bb065c309822f042e000c4d48167136e18544d9816984ee08b4193831b154615f408340c5807e184c00180c502d207246d0820f20ea443c26d83aa8393184c10c840b20e905a6062803f0c2602a40b3c003000e065c2c7808701020ca40e440c58b1602a601f82170bea000c00380a90d2e041c0b381690b1a160c46d83ab07fa03148878f43051b103c6db40c593f627c44bd8679041e3c2a054c0a90dce15f42c48585000e46f401f85e10baa13741fc84cb018a1c444fd8a27051a3c14107898b10560532146c4070a7e3d12062cf491ebe3d9c203853f13e902a600391bd0152031426e8f5e818b2a742be84af007e17d426e8f0b1e923dd4107835c81530a3c146803f015215f42c48585000e46f425785e10baa159c1fc80c486bb1c2c1758764838f45447ef40c58332031476481c71ec5081e04081c984ea08b20e3c3f3024717f47b040c5818a3d3414c83f31e95031610784071fbe48f448c87fd0eb2062405f8fdd0f56080409181fe815315f40d68f0f0bfa0fcc786403f842e17842ea8003000e00fc0d680a9018a46f42c285870b1215f426e83f9099603fc0e4828b1e123c147808f070c5a18cc13b81c70a7e3c3c0a681490bc60d54171813101021d7469980a30396257c1f4895c838f18cc3168277051a0a2c0d68925144e27d433a8409144a368430182e70452259481981c710c507267968f191e66081c79f853f13ea10240e442079e7218cc3168277035a17d4385870506360d541a3835d015604c469d81cb153507264928871144d031601f80a9042e17d4001810702ce05a42c6858f11b61a5c3198f0905163ce2054c2170006001c054810702ce05a42c685830b1e236c4d483ab07fa18cc5388daa8153085c00180070b0a161c2c4857d1352243c551851b12e218cc043805d1b5500fe0ae82170006041c05484750392085c01f89b7062e159c0018007237a16142be89a913622a8c28d8971010e08341038ddd07d226ac05e87a90f562db444e88490a7e1ba46f189b9098e371c31b84030c9e26ca054c03f08ea072405485850afa18cc062851b86361d7c55940c5842e00fc23a81c9015215f44d889b7062e159c4d286ed14dd02a623a81c9007e031429d851b015227142bf8aa28a37085c4d689b70bbe175402a88ed0c5a180c28d453b842e00fc4d68475039226dc062862f12e2180c106851b936a19cc43840a9832e09cc0544355832e02a618d822a807f000c10b80ff0392085c2fa925b007e072406282170bc21754003819706aa27548de858507f20d74054828b14ea3e446f5820d081241d21aec2e30006001c043808104e600e48314355842e000c408862c815336ec10682f320e900fe23a81c9018a09ec054835505c600fc83189e90072180c46a8a3508f2146416688d5061e159c0cb851b0daa220481480bd02ae0d7402a89fb131618a4117451b8eae235418785670006001c1458677142646f42c2857d13f6020451380591b6e2214265853b1b710d5610b800301fd02a6062827b08ea072410b86030c0a02a44f3851b06aa226444e879b0e3a24044fc471d8f560c3c2f08567017a015402c88d303a6008401c88ff059604821aac30f0ace000c003835510921c7450886e7051646f42c2857d074e27e451286ed13ae2acc18d863305e62ac228dc475061e072406285e10ace1434289851b1436284447f83d50b0a0b8c51289f920c6) (ReplayFast.packedGroup 6 0x2c3c0dc8525020511c6194832507122c1c2398ac9063e2c1419b82cf162a1464566832b15a206243f988a1205a1a7c3508b0f160606e4238810f15d100de23981890dde00dc2cc8ac71616174c04587ad0ee62b9c05e8ae900b2028c52f476786520c7c1928b05066e0e2458382cf162a14645648acd06562b440c4858b0b022c2458884730dde16645fe42cf86520c944b88973059e17e2394c6df01750b3e194832512e625c456487291632180c57b8acd07122c1c1958ad103120c7c5828683059e1a6c36d86b101762c3c2c585870b0214345848b0d162211cc43942cf86520c7c1928b05066e0cac568818906ee0c0c34386e505ce2c3c28485291552167c5868029059e2e743b3812114be01543cd8add15ae213a394c36d0e512b36192832912e225cc1b687530eae2c6458a87298e521b6c855874e8e530db405d87290e9e1abc2fc4ac986060cac1948325063e2c145688593159202fa1c4c32b06520c94568831f06062b341c480bf160a02ec2c98ac98f46228429e8acf15922ba2567c5930b5e16ec5888b19066e2b3a1c4c325065214bc554852d162a0b4c2908b0f06562b4418180bf0f4e1e6c1c4446188c20f92573c33502e52b361958325063e161c2c0846f820e00040a643f581ce0ca4192832b15a20c0c8b240e786520c943ba846f16160c7c582833506562b444b8897306f2159c2e385750af215bc5868b09162216ac05d852b0a4e2aa458382d302e21ecc3cd81210042009452f80e700e60fd23bac329063e0c94582833506562b443ba857916121224243847d14be2c4c585808f02e6451c3da477588d20ca418f832506562b443ab8189159a14f43f98519160e12145738b0888e31d5c0c48b0d0a2a2bba237c329063e0c94582833506562b443ab818906060de42378b0f0eea11c43d19029114214f40b9808b011e297c072802115f62c3428a876b109a2aa4236803b160d2bee194831f064a2c1419a83d503722c442d98b19159f1bbc39f4775864a0ca42378b0f06562b442ba8afb0a3e2c32238c32506520cac5688303017d11be194831f064a2c1419a832b15a21d5c0c4830306f2143c0b887b10a7a1dcc8148b01017a44443f98055160e11c4237846b14be2c4c58480e7159e18942c5877496030c94194832b15a20c7c582833502e21ecc41f850f06da15d42b78b0d16222bec2eb8527160e0ebc276869b0d3e2c6437b874e95f70ca4192832b15a215bc588856701760ca418f8325160a0cd42d485ad161e2c6434f874115f346044554aef8fe614f45664aed8d3e1cf2575c6890dc92b9e194831f064a2c1419a832b15a20c0c2bc8cc095af0ca4192846908e611dc5848b13159f162c3128089087d2b365828ac9866a05c2563c473109a40a405e805500b2038c52f42cd8a2a0b32562c4950b2a450a561d07321292b062c28ab3890a02ea2f7c4890bdd0b9e29882e70dc906be2ce81ae9563062c28e885495570f542be849d090e15940a183fa95471ad43434a9d8d6a148c2d99112819311ec0644a99953a2a6479082191b492a7674a8d85042a39a254cc20f041a374a540c62f14eb11f48344a7186320d0c0554a6d8caa18fa20fc41f0f911ce624181d28de71bcc1018739046e191a513c52d08fe02ea4d6ca270175008e01189ad115d29963a5863e91cf000c00388e693e322ac3db8cbe93bb196c30649b18cb6190a480c65b0c7d0b6e16d82e7136227c448049b193ba0b9416d82e7136228d623f8a27890218324f8c65b0c863f640ba811092030b9c16d811713ba0b9c16d890093bb0b9c16d8523022d2716241847f116e26de012895a936725744b388b70006001c04189530c62016c30c8d08936300fc05d85b9022126b601388f28047008c01488c4934b16cc382498f92aa06744b74901807e240405d49578b6a141a496c97f075e260a495c91512420ebc48d492596f63b62487c117120316d4088462783320b5c31348ff807e149432d80ba913f066493e489982e2498c39e48638b42169c51042cd8cee0b3436848438232044c1a09118905717fc7ab4811800e0d0c53e47658b66191a3afd1a70c7d1c762ff8f248ddb0664089836b0232191c16c8627869a0af22c7c26d04a5162637b862c8a7700fc1de83bb0b62146e22880ba88eb03a4786436b8332044c88d811886bb41040d3431188fa020a187cf4f01d23e6a178c4830101085e24284870c1104ce00181330201081e29782e31c01059e1399062818b0c7c180403f8006001c0cb803f02ce16142c38589237a081c17880870c66085c06289fb131601746c5830f06d5085e0b385870b0a081c17886330006001c2c48087237a00fc0cb8919121621ec6c584db14d903160b385870b0a081c17886330006001c2c48087237a031401f8217032e0c44395847506ba39ac7378e71081619d43889075118e27e473a861701fe27dc173827d0bc50d7618881670b0e161410382f10c6600fc0cb835d1cfe132c5cf435d82ce136c1ae447589ba059a1aec20705e2001c0b391bd0b0a00fc0cb821512f6103c2058e88862300fc0cb8003000e059c2c28589040e0bc40438d81099603a46c4430f89b6059a178c1670b12161c2c2857d018a159c2fa80a906362acc309862d11b61b9c382805505e218dc187891b125a24641f485970622210a187c2f102ce)) (q (ReplayFast.packedGroup 6 0xc94568803700e62c4c2438b090af21204585848f14be122c58385d908d2062418181570f521eb43b780e70ba644442d185970b4a2c3c58c8b1115d21bdc55540e786560ca41928ad1006e01cc58984871612123c52f805909162c1c234875706d22c540658603004e2bda039c03706560ca41928ad103120c7c582875900e62c442b780e7090a11f45838b0b02062c3c299911082070ca418f8325160a0cac568807316220554194832500e62c4401b80e708fa2c2c2cb8485160e0cac568856f0eb2179c234818912e20c7c582897306ee0db43d190291142213428c8b1515d62a7434d91851631039e194832506562b440398b110ade00dc23483031612039c2ca85970b362c3c5858ae9090611fc52f8b0700b209a405e87a90ede042c06580251551039e194832501ce2c541928329063e2c141958ad1006e11a43ac807316221dd4574856f03120554814884d0a1e147408140e786520c940738b19063e2c141958ad100e62c442b78759006e179c23485e1031225c44b9837706da1a245758a9d0d5e2c3c0aa9029109a143458383db095a1382073c329063e0c94582832b15a201cc58880370bce0ddc19b86ef0b32039c58a8aeb0d361cf4452902902a9039e2cc8329063e0c9458286ef066e0cac568856f0eb200dc23481890eea2ba407388ab10aa2ac428781039552042c58740e78e7a1a7c3508365161d01ce3ac80370bce17841958329064a2b4418f8b0501ce2c5408186e70e4e1c8c37b8b19066e04ec584857900e62c3c24e84e1059e168c585847f22010b3e194831f064a2c1419b803706562b44181877515d20b3c39e86a106cb043c58142cf8af211a40c488a5115640a442a81570a32297c2468b06827711a4244847d14be2c2c13485a30275040e194832501ce2c5401b85d908d217841b681030912121423e8a5f160e2c2c1348519059e1cbc30984170c9e15944328493093a20ec58783af0b3a13a434d869f0e9e2c62167c329064a039c58a80370206122452f826908fa2c2c2ec846906562b440c48971063e2c144b9830306da453c58c83370b461dd48138ae9058e0b4c1678b028207040c194832512e625c434242cf82122aa2039c50f0eb200dc23485e106560ca41928ad103120c7c582833700e5040e1948649006e1784318872e81cf192401b85e1064a0ca44b889730d12039c39786310bb2178420b84a10ac9039e1bb80370bce2bac194832512e225cc81f4037864a0ca44b8832b15a20c7c582897306ee00dc2de85c90aea15e42b78b0d16122c440818b19066e039c58a85290d122bac34d8365162640b44548b6d0c96184c16743658c4a0b3e81f91cc81cf0ca418f832502062c641958ad1006e15bc5888575161a0f542de856701ce2ba42d780bb0a4e14ac55482d3160e2c3c34f8b05066e465443f88a12059040e194832506562b4401b856f162215e45848575161a25c44b9836d0b5a28e429385290a562c1c58a8aa902062c4c312847082070b4c1b68329064a0cac568856f162216b437b874f0d3615d458685c912e225cc8ca888716da192c3098685239903c636d80ba80e7167c34f88551156222439e86cf0dce19c4397403786520c941c4807316262b2456680370b0202ec078850906520c94583847706562b440c4836d0c261c9c948864b0db6148c437874f161e21542cf8b1881e30c94194838915922b3403980370b0202ec2848b07162611dc1958ad103120c7c582836d059e2c6419b86090dbe148c3978b0f0dce167c5fe403782060ca41928b1101e20ca41928389160e01cc589847715922b341958ad1063e2c1418183790176162c2c38b09161a144c01b8b190c7a2bfc8c6886f0f560552078c329063e0c94195810308820e240398ac9159a0c0c1bc83f501e214c430440f1961a14245828ad116222c1c589847703122aa40788155161e1ea4814852316da213458a8c7f231a166c3b58a5f00420d921fac329064a0e245838073162611dc564832b15a20c7c181837903721d02081c329064a0e245838073162611dc5648acd12e20cac568831f160a25cc181837906da2c2c36983f51622040c2c381b901761d06587852b01e22aa2369c36d0e4e29b42fc92910d5e1d3a1fac63f059f160437b874f22be1cba081cb0d0a2611dc0c486d280e72b245668329064a0e24583832b15a206244b8831f160a25cc1b682cf162a14640398b190c6e2c2c236810307ea11c458886d38b2e174c299c7ad02a911c62c086f70e9e28cc39743f586520c945868b0b160e25c418f8b0512e60db439386250e9e2c241d285f9072e1aec58783b9075e3d047c082f51e21040e194832500e62c642c38329064a25c44b986390c6e1d8434290ab0e5d01ce1948325059e2c54564831f160a0cdc3b380bb00e606e42958b0f1552167c34f902d21d64622039c37906520c940818b0915921d9c05d831f160a0cdc1c48b07059e2c5428c8acd06562b440c4897112e60fd458785330b3e1a7c841902d08da11e44538b0b14be415436982d115ee00e439c80e5009201cc00543f586520c945868625063e2c1419b832b15a20c0c2928aa908e21a84581810f15d2169c1fa876b02e60084012808b156e297a238c337231221fc44088a120521d040aa80bd16162c4402a8a7482072b243b380bb06520c9419584710b3e) (q (ReplayFast.packedGroup 6 0xd1c1a9822b00fa051a5fdc38d07221c7c332870716460bfc2bf88e1086d10ae38f86650d222ca41708bf506422fdc3168485085646fa5fbc71f0cca09dc2f180ab0e161c1c3a4854f0cbe1ca25fac71f14c52fc62bf85a901752f9e00480b5016209bc5384be58b5204625f1c0bb17bb00fc2fc48318ae620c25edd1890a3a1dc25ead28517ee457a15bc5490996129a158c2b7056202aa5e8c00f14c12f3e6b682151bf92f2e35b8c34979319ac25649c9809a27225e2c4090f252eee151900097732af420580b910263ff486e45e983e20f7c2f44bad82b241725d5c0e91c2908ce1e88232973f1c7c3174ad9824a2b62588c39316212e767fe87f900ca0e7c0a8907e971308648424adf914e20fc2764adb8bae177c8974ad98002010a2bcc57915b215cc2ba8ada95b315e456c857b171115e62b885770af22b7a5c9c2fd0e0d2e0e1c783910146119a5b9c18d10a92d862c58b6096e30024962468b864a1a2a5b0c6250869263e4c7819d12662634238897e96bf1cb4055475188da1d4c2d1875088e70e5c2b88798810b11cc2b880848ea315c4289885110421d42238c33d08e12d6673b80e91d152d366d38ddd041e361a19dc59f0ea60cec3548cc321052d2637e8c408d170b8434582a4967f0cfc39e45918b221f8a59ac01f11d52cbe290852325212cb624380ba965717fc0d685f89653199493c4b278e5a325434c4b2581ca029413c81be964719949524b1f80e200742fa806690eb056443a4b1d881e0864653839e963301442ae47998a2e1e62583c47f091a02c254fc5fb1a7908ce1de8a5d077500ce58c8b1318f62a7c64190ff0066129c1198b07238602ea583ca9f19062c640198549094d00ce58f83c1163a31dc0198bcf031606342578b06963f2c4c63d8b19077900ce58c803314a12c7658c8b1321ca31ea58ccb1318f62a7c27e8c8296272a7c64183930bf617fc64781ad162319ac2fc4b0f878e0ed41f784e30a6a0e7425784a68a3704940884363868a0d8a20fc04d083d117e22f851a9617161405d4b098b1a02ea583cc270059029624180a4960b337c323827124711fa611e87e920350e8e47090c28497092c1d14b0386820d2c0a34b0194e20d3c0a34aff853a02aa57dc1eb03612bde025814e95df179c826406b83ce01aa576c04902ea2bb405585e320c12bb60248249019e02ba574c30504fe2ce43f382f895cf14bc29585e70bbe419421b411f858a047a418c719106212f2211c04d084524f618c893c95bb16ac23e80ba95af14b437243d3802646bc04483d315c6147c2c285b1233602ea2c3c6d70cc649842c3869291e3065c47885f895a301342ae43dd8a524a22035c1bf071a0f7c00987d9008a122495e809d00d60f72567c36d06f2094a566c40f042a188a371c6650dc6135c7f14881a1ca43d41e885b1110113c633584ab0952151427880ba9593103c5ee40a5814a475a563c48301752aae13681f706de094a554c20d03fd2a7616a82bd06da0a9253ac01b2575297e8ff802e947302e420587f692e717d416d82b30d8d22162048cd8910300741d3906508fa0fe243fc3a3056a0d3c088428185020692439d207020921a63888837881e08648fb4833841a46a20a1c14314ed1f2e29a8fe88f5b17ec73947a78bf635a23cdc37906fe0a9209ac00f024a0404082815b026a0a943bac2d502211dce15d922e8ed70f1c66c476799623fb48f8839a8e8343e42828ea88d9f103c36746ef85ea06f2369c159002a22348f588368d9f086485c46af82da05222e9d1ff0349173620090468b933a4c1458fa481bb010491480dd07b9170e2678bbe8b371004836459989a22efa299c5250201034e06980b08a33167c57644e984f60b5c05544a199aa08aa23bc7430c8106be23681ae81d7062c2ba80ea88e3169c049926687eb0b8c0fb43dd84de038a1c4c3510e9d0da631690c90c610d962fe8f5685cb401467882e50d0e4392167c86911c90b1e1a087ca85870e4c1c680052382041a132c5ad0ac9032663f8b61019105562dc85b10225054e306860904da04ee17280aa8207199c26884a8810b144c1cb905080e70f74832403786520c9401b808514be01cc586848f16261d64181832b15a2040c2ba8469031204ec1948325006e021452f848316161234583832b15a201cc58685750bb225c44b9837706060db42d1859d0b2e2c645878b110dee2a74360874f162a2c0c34d82c7232a4524440408580e600dc192832912e20cac568831f160a25cc1bb830306da02142e18155160e121423f848b16122c2c58980590b4616742cb826916322c3c58886f7153a1b0458a8b03058e0cc40a9415586060cac1928329006e01cc5688b0d0aea11a405f87a916da055458982690ca10556181832b06520c945688073161a15d401b80bf0f5220843d38833010a040c240848716162c242d1859700b20e5c58c8b110ea212fc37b86130ce24732042cad102062c342ba84690312021458987590277174c3d680be810b02dc5688b0d0aea11a42458487160e2c24042839700b222141d28bfa82072c342ba8513160e12342458a5f1626039e05f91470f5101ce01b832b06520c945688189063e2c1418180731626122c2478487160e297c58480e70b9a14642868b15161e1a245ab860316062bdc1988265058640da073c32b0652) (ReplayFast.packedGroup 6 0x7e40198125035a0b6c0cc819703ee24c40ce81cd1a2d055e3738951128e167c00380030dfa24ec19b873d1156142c3a98141022614c419a86ec8283000c00386e70d36416c2a9814104ce251c4a8859f0ea6055c4a2850b05961bf449d83370e7a22ac2d083358b5600fc56e80bb128211a4241857116e622d2165c50b12a2167c37389490ad212542a0913b108d055e1338951128e167c0a0855320b61a6c0038157029203bc08941578a521d4c0cb868b126e00fc00180070dce1bf42d58add127602ec4a08337060a1204241873d129622d445288ad04d206348148ba302ae0b2c48280ef11bd099e0a0905b007e13a4089853104ce16ac51380bb09020b6c3068a7704da418a133c69b0bea1b2c82d82db0aa6050427481130a6216f419a80070dce052439482668b7b00fc2fa86e708d202ec2d5870d063e29145218729146211ec46c43358bea1b2c82d82db09d2061c2a9869b0dce0cd4386831f14861ca45108a291462168e28585690eb22b1219ad05b022614c443181870282154c34d803f0dce1bf42d58add0176120439487511442276c51885710a160cd43ac877e89d3050482d85530bea00fc274836d06f20c7c38681130b5614c436f80ba89d3154c274905a8b4314c408944e9807e11dc36b84718caa1cda133c0ef1429050682d855305b617d436581410e1a0c7c3238a4319bd05062fa86cb0572154c37e819720b61a2c16d85f50d961a6c0cc86e704ce05044318471123e1a6c003819713b6282c4dc892f12da0cac66f83b7148626344d180b5131e024c0fc8df488e305042a9905b0bea1b2c3738471125e0cac2d0447190c617d436582db0d3600fc19f8b3f115222ac5b687b702e6022c8c58471065602ac274825504f21b5c39b86130c9a23440478a048283065c82d85530d160b6c2fa86cb0d36000c00386e71276251c4a88905126e0cdc2cf832b0e7a02ac4508141126216862748cde828309543a98337174a06340a088b504fa252a133c5f50d96416c08985530dfa065c345869b0006001c37381510312168c2d087530b82167c2de893b066e1cf44508267020d16f634d81990dce247a133c0f50c0e180449b89311296099c5d245a18aa61bf4510895113b6168419a83090b7a171c66045bd8dfa276c19a86e7061228842d081710f621f9c17c87b3107e1a6c07484ea8b47168c510895113b6282c4f685a1066a0ebc286817109da20fc3d945a38b4617042de8729127d170639489468b7b000c003850d0e5224ec4a18337075e2b7c39e4553a0b617d434d803f0dce1c1c38281130a62154c56e8899027e24442d185bd0b8227a450e894f140e14341d78adf167d16f648289210b4624ac48a8b3f0a1a2b7a2d1c5bd0b45170644c803f0bea1c1482d81130a62154c56e869b0dce15ec488881f0b4717042cf85a30e2a278a40fd05b0bea1c1436581130a62154c01f8add122215ec0c488990ea61a6c0cc86e7103e247e19f8b3f11561edc0b9808b1609207e4a38943103e24fa488c03f15ba180466f48998bea1c1482d8707022614c42a9869b1442254451d85a1030e226240fc50d075e11b440f48998eaa00fc56e8a0b0ab604fc1e780bb125e27b4234857b0a1a0ebc40fd26d0fe51d464a089fd0e53218c19f88988c37186430d8a2c8e2b280c4a18a0b0a1a2d522a9c5f50e0a15842a946df8cb624422a9c6e720b617d438386cb0682154c36f811324b20b6c2fa87070e0a1c54298803f103e246c39483791222196c30080bb13c225e44f489a70b560c7448a805d0c3619e43a8491b832e47f240fc03f000613841d383db07f218042d58a648e530b6c0018197054a1ca236fc94110c61b7a394c13f020d154e00183c1074e416c16d85f50e0e1c143658341022614c4394881f127a244432d855306ea14c401f84e113a9244601f819908ee337c12985ab11b7114c05d481f8cba183413684768e5317d492c4715863604fc46d88e101511b7e4fe833f06772be45a540c98eb21d5c51540798cca1c7c594869105c22fd419080c900f209dc05586df068e2c8c19d85ab090217e40cc803f0db31b6405d433b80f22ca45fa82770cca1c7c34882e101920c8405586df127a0d144948715091e45841a38b230c52184c33885f9094200fc02a80750e524a142bc85a90ea2245448f891b125e2444490881f08da144c19d4751831221c450989e9140e27ec3a88a3a9253199438f86910c0201e236fc71f0cca01f436f865f17c524361a883430e0d1c5638f8b2917ea0c8403c86290e2a001c00188db010203b408847158cca03242fc40798e3e18b433286910dbe0324494871516522fd403c82e10c1a121405d807d0ace1d8203ec70b0b5a1c1a03cc6df0e3e18b417086130cca19c41be85f92086015403c88ed00fa1d243838567134221c448688b3123628bc49349a1940e28b446a89a1145f024489949298cca2f7238ac47d15ba1eec59145d586820af22b3c34300d911c6497890d08e2246a215c5a724ca1cea0d4c5a7010903261c6838f07222ca45fa83210cca1c7c34882e10c2619c43738bf70c5a10ac5fd8bff035229d45fe86df0c1a238405583e5086e324c12a80210ace17542c6876118da022c06487150f5e226c49488d796da1932064ca2f0192235a0d4c32106fa06a45fe4bff86a201b25fec00906e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2862063c209014e143c0638c7f05b6085c4fb40c78412029c16d80c900660d4c050811f06ee0dfc234803f0006066400386e70802098c156820504c2016c10580830c62226c39b876f0c36031c5e38dab1b3a022c11e825313390ab6200837706fe00fc0cb8269178e1854309822d0e6e262a134c37706fe065c4c38a230b1208b2105c401007e000c0038197040a016c04186310e6e186c5e38dab1b1628b410585770e35098e200818d21fe11a401f85f50006001c0cb85350b2a15ac25690ad10a22084131820500b6020c3188a990e6e09a430d83950825098e01f819704c6184c11687370523261c30a898a84c715ac2f38469007e17dc2fa8bc7130e128402a841308220e541f484e1140a283c23f839713c90826053803306a61764050811f06ee0dfc2f384690bee17d40cb86e7119a234410488b9045a128430988ed0c5a231c37b88cf0b2a15ac131886f0c95098e16d88d3019211a455888af05c60502104c2db11a623441bb8469007e0814131820911aa1cdc30986310c9e11f424288650c86232446288231fb2022c0d742098c2e0c5457e886721821c5c42486750ce622cc45f80fb1195028624780a0823f029c1bb90ff0006001c08f8481090e122c31c865702d20fec04183a70166315c1048291130627cc501899b00b602442a38d788523001c1fd8197052225e44bf896f125a024471e8e391c22084c71a429180060e9c00383fb0bea065c54c826913be0ebc4f7426980b6151c2a94209832e233445c88c9118a0ebc54c411f8ce2029c16d82bf06ee0dfc234819704121c7c116811f119a234446988b90a1e098c15686d4823f065c053837706fe082438f822d0066061416d80c90ce20afc373860b05ae0b8c16e8291023e28644e98983137e09a44d7411f8a1e1b54443888916da2b5463f89c1023e23f2148c0c9138628ac4eb8989136a09a61838269031a0cc413f87f116722db482487e7178e0a4410782f68413029c16d85f524221a4a053c03306a6196c0cc80a708fa1214321860d04da05d412940a780660bec1a9865b0142000c0038197014e03540558723064e18b4040822e81ab09ac1398a351361029e8238c5700660bec1a9865b0142000c3739087041204e409b85f10cb618c417d867106a602840cc82bd21fe11a4001819704aa035408b80ed060a466c07780a7031a139425f8a9900b6151c2ff8d9c860b03bc1af80a7918222fc4618305014d0d7e31890ff08d2065c0c685bd09ca12fc02d835f169a0fa450b44bf897e260a272c9bb13ee27342d089a8897f261c4c2897b13021d642b588ee86bf065c54c8b4d088a35ec2728d76841300cc17d867106a6193410443578cb6182c304826d08fe26c217dc65b0bce1b94871860b01a611fc13686428413000c00380870cb618c462b8033014243fc23481970dce12fc2cf820905f62464459890b10f6171a17dc591197a1cac44d90cb11a1082632d85e70dce09541ab835f0156178c069832d0b821b9434685790e32224c44d889d0fca2db43d582fb0a821f8c3958209117115064938c7f1165028624185410142190a326c007030a1bdc0a645d58cb6179c0cc819705ce438c305847f1556190a2cfc631032e28b446a89fb0b3e262a2e3ca9900b6154a053c331014e09fc3ef87e505f117064ec89cd12262cdc4bb45bd937a28144e789ab0b431d641988ae88b3f016c30c8a990aa737b42728de28a83066424182070c8511263b7882916da031c224840b178d0aae15591288a332a2c2b590e889d3114c00380b3091e190a06ac453000e092406a80b2897f28644668a1d18fe248443390c11979034e32d8199032e182c30483e103ed024e0cc8007032e09b40fb80d304a5023e0478935012222d2047c093011e22ea206c007015e120c05a433b880216fa19bc47f0c110b3623e84810c59081e137825283f304b40e6c2070c1d00ce019811903320d3408982d90e860af20a0c60f0916182a019c033059a07340a085fd035905060198863028217d40cc81970dce0dac08c811305b2055c15e8707065e0db41b883370e3e08b419d89db134607e44c6433d93ae07e44cf43378332050408c811305b20af41b8832f02ae0dac0e6803310c6061c0cb82e7153a0cdc53b81f7081a1d4c34f89d7133e0cf44b4440d830e276c4d18a3712da1d5c19ec25916d22e9219bc9b90d3e26d219ac12901750b36510833f10c61b9c19d42cb85ba246a0e6c1cd0231099e247863e839b05040e680330dce066408982d9057a0cbc0ab8863000e1ca40b8814713b61ec407687e713720c1417c41cd828202f401986e7000e1ca40a389db02260a0c07689b8806700cc4a28951128e167c0a085f50006001c373836b0232044c49a82d90a560cf40ab870712762bac4a6869f0a1e1464453883f09d603a478681f912660edc3204033828217d40e68033017a1c320e6c1410bea02f438341578332175205ec199108500ce4a3850b12a21d4c2cf8003000e1b9c37e893b066e00cc4a6869f0a32229445388ab2052413c82a82cd126e044c192803f032e0b7c07682a5120a19c438f8189061215d442a80bd097e11a402a840d072a10fc4a0403392a2001c00186fd12760cdc3a98947028206640cb82db0d1624dc18281570d5224e415e836b02260db41b8893505ce19c438f822d1266) (ReplayFast.packedGroup 6 0x438c23e80d5250608b20d0c28b0cfa0682104c0b108ca236a047cb4b0e762534350893880fb016401f8003000e065c09780bb00fa121c9068081064e197c116407d807e04bc05d8059004a0664003807d0412023c23e80b10b110cde2fa879d0e09023e003819700b204bc03e800301020c9c116803f01aa02ea03ec8ed0c590166012803f0bea06640038197045e0164314862b025e01f404780bb059a02c4321890d232101f6047807c825f00cc2fa85a9134901f60cb822f00b218ac01f85f504ea12241aa807d0175036e2d08608811f065c11780590c52036c0194059832e08bc32a8197045e00cc1b480590b62190a046c08f12862324046899680b300cc01f80590176036e29185210c1101660cb822f0bea17dc316832901aa1282012c02502ea00cc09784f500b2000c01f85b5066e179c24683bb0ac22a9c66f850680b304bc01280330b6a00fc00180070aa602ec24480590272021a02cc02509ea00cc2da803f0aa602ec24683bb01b604bc02c85f50ac2141c0bb85bd0dee0ca436282db015516f601985530b6a009401f80bb091a04bc2b0848f0bb617043044553825e00cc001851f0a4a04e408044f5807e00cc2da802502ea120c05d812f0ac613d2097c175004a00cc2da803f025e120c1c580bb0a46154c55b860889eb13d45774553800600fc01985b5004a05d40978483066e035c001803f006616d40128175025e120c19b80bb0a3e187219bc0bb0a4a0cda097c1750aa600941a98033021616d401f80030b7a2adc13e88b103ea04ba2dec55302ea00941a982070c85167e16d86088aa700940ba85f50e1a0d141038646866f038c07082791161081e0cc8206825f001c05585e30aa60532012c0330216009409783370006010c0128305a372395a10bc0e91a5900960128337006616d401f85f5042e0cac182859f177e170434a87370b7a2cbc05d45c18a461ad429d89568b3f0094182821706560cdc01985b5007e06e42cf87370b7a0b6c55145bd8cbe18222cfc033004a16d410b81b90a3e0c1419b86890b32182424083bb0e86141a189c8e30b3e25a210bc217004b0cdc0018043006616d401f8007032e0094040807f062609dc3148487045a02ec1bb852302ce183a189c0a70625168616d83148b3f14742bc457780060402189c00306250aae0cc819705550c4e0218199032e1824155c2db0e05032e019803f0e3e01e4949862f0a3e2cb2012c003004a04bc07f4025866e000c02180590dce167c2d080251c020b7407f4057841a3402012c003008615b40cb896912b2256c47188b712121d5c169802508f2015c4a98577045d015e0cc831304c2015c0658cfd055634022bbc613076e18a44b5895d0aee0c5c40788488b430cdc0e2860e8b3f182419bc033007e0e2c2da85210176122c32180330b6a00fc29080bb02ea05dc19b819906ae094a2c8c003020916268c88642866f00cc01f838b0b6a148405d848b0c7e0b6c019803f0b6a148405d86b515460d842cc8c6e825f065c34582db0066176c5518003032e1a343458217020101660878033807e06640198059025e0cdc05d85890a62045c1a586db05791626019812f16de139402c803f066e13ae27480ba892b289450885691436165424a84ea8af30b4c3b88c6a89d713ac25e904f107915b60c6818b115d154e19582168a8f1c8c5c94541800e0924626451589ae01e2287c569158913a608b8a7b0a6207e2272c19917dd0cde0bc8032825f0cdc02c8033007e04bc25fc1790175008e01188b7136e238a1afc45d039d0cde1af84e5066e12fa272c305006512fe02c82db0c1e00cc01f85bb0176149c10544ad85b6183a209c0bb0823149c307435f822e000c16a80fe866f0b5c08b4059866e120402c8900866f016417b803286630ca40554209832e0db4922405d841201744bd431582ce1832182c5f5027204dc38642f78332190431f8453069e11fc129826d0c190a4623f80030906011414888e2857f0d2c44f40598e860162156c2d317b50a4623e89c5136509a66ce85ff1ba50176104805d1215098e7218e2f081235e2104c26300ae0822131c8b300b6246210bc5f50272098a104c05d118d061630d8290823f06640cb8d9d1b16072c684405d8e56017445c40c7890a1832053c2730c1900e60cc819704f200e40fb40598cb600cc1a980a705b60dfc0cc805901160ab202cc0a705b60164515820906ee0dfc2fb85f5032e031c4c4822d0942184c02a9132818f029c16d805914560824063821713f1031e02d86192265016662b80a70412031c4378795030a0afc04582f7006613a4229840116da063416d80c906a6028408f837706fe43fc2348003000e0164182805501062bc41028a0504d2167428c43058802063401f819706d208ac39b859f0aee21442ce897f140a016c57842f786ee0dfc0cb8a1915e2015402d822b130501660cb850f0a3a145450c88f9141a2bc402a805900b603bc115890a857f00cc1a980a705b60dfc0cc82ad84a60cdc321420b8006049c08b82d50209061606380a700660ddc1bf85f70bea065c10582ad12f608b4250862d030a1bdc5a742ad85b6085a105c867218200cc1a980a1023e029c16d83770dce085c1054263826e1c2a105c205007e27dc318873713f6185c18a88490e3624642b6813913e9031e10480c718fe)) (q (ReplayFast.packedGroup 6 0x1faa02cc407041e3fa47ef85370ffa200c7ee88590f8a08040ff86230346069c199825906161c6416490e6806b148c05d4033843243ca014c34f06920442012c02502e600cc01a85230a4218ec304402582e6029401980350a4601642eb80cb0a42000c2f384910a4a142401f8007004a25bc4cf88e913260b4c0148995086a10fc1f88055149a22ec23c82610f2100a601980350a3e00944cc85710a42264c1cb852511d2148c4cf82d3014a19c43718799004200a47008954804b05cc05285f5006600d4291851f0d221c8c0128525025e1a5402c85d70196148400185e709221424338803f0dce068416e8e010942008402182790c1202ac31b832f00ee04840478341010a25ec4a089f913fa273412b8b4b0eae0722042c08513da28dc0d48a14810b1d4c042893f12f2279c4e58b4b04ae0726169830720950216042894d128a06a61698472810b1d4c2d38b4b010a229c508905505a61b52090c12f11be23cc47b9059120606a447a407780ee10fa047c1c902421e5c56a88a11112023c36a8a3683930b1416989c2834300cc01a8523076d05ce0198025006a029429185f50a3e1a5434887230a42182430791b904f602ac3a38647148601f206ac043060900d601a865b01a905a622289ee81ab00d406a808b006600fc05d81a1031604ce0cc81c8806b00cc01f81330436176401a8cdf00660d840b48c6e806b00d430640d5806a00cc01f81d3014a0094019803f0332001c0b982cb090e02ec5f885b3034203540c58a3f16460d0c62482710412094a165c173006a00cc01f80db018e02ea0b9c035004a00cc01f800702e6082416580db035a1832165c007004a05cc05a8251007e08242a080330dce123c31c80bb0b2616a429d80ab05b60d6a0b9c033007e06640b980bb0342036c0c581c98686469a0b9c0a500b24a4c00383fb004a000c0cc819708d2196c66f863f0c861d1c7ec820704a60af404182550392099c499897f1172261c4bd89750b4a112419c87b502e5099e5e7820d041e35e210dc035006600fc0e9c38b0b6226b20e4c1971bea384c70b81c91add062e2d887648127083410c8e16806b0094019803f0332001c0cb8093006a16c405d8267090612043208aab0716000c804403581260094019803f000e1b9c323863f04da180c48080bb0b2616a40d0853b01aa0b2c1a180ab011608240fa803503a601dc10d4093804a00cc01f85b30e8e1d0c31380bb031618f45d98092831700fc01985b3017626c401f80330b6602ec3a18451157e05a62cc80a4825f061c0c588de814b029417d84f502d20094019803f066e0fa41d3812f08e2036a19bc033007e11ac17d833701490bee0b480250e86189c5d980330e8605a431385b3004a01f401f82fb0175146616d8686874f00fc00380bb04ce167c165c1990595099e229826704110b2e1a1858e814b05a405282cb000603fc003800300b205a4171803900fe00fc01984a1095a146428e85a90dfa12741ea88ff09c2292c66f8a81074d1476012800702911466003803f004a000c01984a102d20b8c01c8209095a05241ea81250ba912b60018101020e0b7c48d44a18a3e14ca052c033014a0fa429285f50e0e00940b484a1022200fc44f836d08d51286019852324390fa62fa870d034205a4012803f017616241b683790dbe0fa2235cb2f0e6d029601281a102d200cc01f87470e86227c05283e9913e2ecc17d435b806a086e4a089fd13e22d2a0b4c033007e05a41c5821b0b6604bc29d8a6d0e6d00d601a835b02e61ed43db882911561cfc5058a8b145100d64a189490ad62a2c1f4803510490d6e0c3835b067e0ce45058a371452271c235851905b21474481421b807e00cc0b485210176001c1c5848b1496009458386431fb20bea0b4c025006600fc250821b06f2277425686590e6e05a2256c9dd09420094019803f01b6029210dc033007e086c29284ad0a76277405d44ad8066086c292803f095a02ac3a385a1017616c42a945a18e8e16241a1859f8c821204323458980b200fc2fa87070e6e195c31f847d0c6103560128033000e03522a9c1a10686191a10dc4a1043514ee097831f034113d61958336894300cc5ab860e881b120430443b78a42183a10dc025022106b6290848d0175068601985f50b52086a0b4c12f014b02ec03ec525022101660128033007e001c02c807d00ea0294290848d017603562d48148814b016403e80a501b200cc01f80d50c12148c099c0bb01b716c42d9863e81ab016403e80a50066036401f83b7025e02ec03a851f026502960528167035a0ddc16d929102d1029602c807d01aa02940d080d1006600fc306860f076e148c09780ba81ab01f406d8025006600fc003840d016a16c405d852301aa183a06dcab701b506b62cf816680fb0094019800300fa148c29285210086183c0b382d7022106862fa8199232224343a383b70c7d0356290852302ce2cbc304837702d101f602c8205004a00cc01f85f50332001c0cb807d0e1e0edc194820901aa08dc135919106a208b43d083430e3e11041c585b10e1a14ec30686090a6a1a040e286cd094206b42ff84f50e623c0c0d08f2289eb3e740d08f4e835b06640d687311dde068476444a18332065c25085ff035a1cc472f44a1832e3a443988e6881ab00cc01f81970c86190423b838b0f76) (q (ReplayFast.packedGroup 6 0x940bc830d02320d0418040bd807e028c001810702b600942fa80bd0d2e1cd416d848108fa0c54318411d92ca258445b896712c606342d140bd8146000c083815b0bea12a42988025007e001c17380bd02320ae4180830d029e02ec2278564817b028c01f8003020e056c012873305ce22342fa84a920ca14c4003819702ea05e40848137027202ec3658a41090211f424182cd0c7a18340608185023a05c405e8a6a82e30664547411d800641940128991072e274205ec23b047a098c16040a383f202f400180a3008e07d412a80a3000602f40238355075e09f408e817702ea18dc055922b02be04842508116824317d408786c3057d047600180bd0146011c12a80210a12009400381130222147c27b84f30d82227c0ab832f029e0b1c0828199032e2a743388121023a212c3cb8a37129a14f42d3817081470ebc1aa80bd156e028c088860f081b0b5c70043af84aa02f400183af0a4a147c021840d1c0246e4082440d817a183a1d7c355017a17d40fc8113022e18dc36182bf0c1d07e612a80bd03f10d5605e8608867329f40a74255817a00fc12a81790671095605e803f04aa16741aa4255817a00fc12a8355861a0ce212ac0bd007e09542d88339881a02ea189c37106f20c02168c35506e20c0212ac03f0bea04640ab86c301a61eea05ec03f0bea0e2c23f82550f7602ec3618179017a0c3212ac03f071617d4284852f0a4e29ec549811302ee095416b889f007a1a6c3618637019303242b68003032e040443981390ce20c4c2bc88f911fa23ec47b82d1115d0c4e0648a1b142228ac51288d305a311ec19c4255807e0e2c297811302ee29ec2938509004a17d40018199032e194c16a82bd0d361b0c31b83af01560a9412a81010ce22e6409c8313150a184c24a82d10da215e444388d711f91cfe012873d86320c02329c5270a5e1642186c0070b5616e40a742c1937626a483a89f7118e0b041868652830b18c40c291b4889b11342b2433d867a26222cec02506de0ddc18044ed804a18fc30486db0e9d0ebe1918576835f16741d781af108213b239dc19920691cae29785310c1d1ca627b82bc8053191c0cc80290ebd1c8e08986c102211c6e3238199159e3f64521863e8e3303a477b47178bfe3d0238ac20f041a36ea385c34902310e5e4ca8999072e264a382c5ff1eb11c0e2d68a6c870719ac2558383179119de2db86768def066485a46ed9fba1de2370c505023113c633584f10aa212aa1c0c38122061b8431846e388fe1eea370c32923251b7e1fd83fd089e112236acf630e223d7235ec57f0b0a129a35dc48923ad1ab65698735064a2f32354c4cf094d1a863508de3041a3a92350c2150c9e362234fc0190a151a4e1029078898f02ec26390108843009483e44178842105c5f88a3e8d1b009452c43f78b5216c41fb4687907202fa340d095009e2d94058826f226919f659d84ff095e1f2c5e446798cd601c233bc6bd186919d62fe8f3480df103c037467380a62392327c219041e36a2037c06f073511262a884488c9b108420b80ba8c971c44539463ba1fa0e6a31ac24723ce02aa10bc2171a4918ae25a882d227d14067808e1b047a3b12133cafb0155024e1338d6f012637d21ddc3bb077e140455944579e020f5e0748f14859f115c3b08a6d0caa18ac31a8389059e1bd4316841708420eec1eb80ba8c6b115c536839111ca4a8c00386bb0bf118ae06d92a28c4f100483c461b88822e2a30cc5fb1fa1076622b90f483af075c0ec80aa8c2f08343e28c1a8c2b08342048027155112ce93084b3250917de2038622804f1f543e6878519623ffc031839b004e068a08ac51f0229177633287230d2504ee139813a8bb715ec53745d5802206c22e5c5cb1b3e17ec6cb45cb8bfe171e2fe8dd68b83083c89b41ab824a06aa2dec47d086d09e613c8042813b00040238041013a09bc44145b39fbe101c65345a58d8230e41df455d80a615722d0c025207d167e1e38b808b1f12dc1e2839c8b131d543ab867a8ae33034554456f881249248924553802a4ada2a0c48917e114ee16e8a708a67013c05a451d9c2e0bd47114517881e08642518cee83c7078c0df450f80964aca285c391164113d603f8081040a172a248c7270c5d09965c78147029e160c13243b9878211041dc4479a15a0ff421080ba88e743bc04b447188e211cc5a1867916a111ce33b8675168911c658b8b150ce62c32235c535217d11861a280ae8893151405d442b880e3f7c1cd84af07822f521f8c025071e41f21f4c65d0c1504be09781ef03d602aa1dbc5b117210e866bb820d1bf50d5e0e483a106ad0e9e00e84cf20c903ae28b80ea86b70dc458043578bb2118219cc50b0a1d0cde1c6903e8617135c85d429189020a42183c33f08550c162ec85dc814b02945e640d386ae034a17dc56f017d0b4e1c88a3285970e444e442c795b6074a162c5b917050a7e2438b6084f700545d642618cc6496212bc2d7058d086e23183ba83cb0c7c5a441d38afe2b720e4c527158106a65898c7a83431b5c3318691064a49820b9c6c70b661b12097c29f0e5a331a065c1e50dc2182a060c22f04e61ab201ec48d007a4a02052cce5003e0eac890868f0c0a18d2047c38d0181021653f83910016010c026912280ef083c3e187d50346069c10081ff05920964145828f0666) (ReplayFast.packedGroup 6 0x5c63068121814e028c01f852d017618045328120827f028c012800702fa02c429988110b5a2d6a090c03f014e14b405d80fb05b604360ab890e81f7001c07d814f007e12fc07d80a70a46001c0a782db02e103ee05382db007e00d407d85af0176043427440fb807e029c06ac113006b16a401a40bd814e0b6c01f80bd0a5202ec33880d501f6246c06240d5807e029c05e85290176000c07f815b024205e400380d5029d04860518025026e04fc1808811068e191a05ec671014e0b6c001819710e501d60cb832700ea324a053c0290bea000c0cb80a7017a04e40908691020a1dd44394121814e02f409c80d587aa044a064c0a301c2445429940bd817a029c0ad8029004a00fc2fa8003000e065c0a780c9171e16ec1a980bb09ee2e6408b8973015621cc29380d504f2103206ac0bd000e053c01280c9171e0d4c2dd803f017613dc053897302b60fa405540c9817a001c0a78177007e05e405d80c904d2048408784110415032601f80bb005217d40018197022e29ec28f8691020a46e443940bd814e056c012813706020d0408840a7804a00fc00180ff014e02ec062873f096205fc05e40c5800e4b12053c003020203fc0cc81970942135c26284d5014e2a7427440a7832e1e6c29385d7095e0a1c0518025007e17d40cc80070d360f7449e82d5028e0534152903b0aca05d456783fb0802183c0e280a7018a1e3c22b40c5832e1be2053c8e7055a0cf2014c025007e000c00380a701aa031401481f901761d3c0648147040e03fc3478100840f17d429281090d8d032601f80d5005207e405d8129014e00fc06a802903f202ec0128a850192149c94840c9814e00fc06a802903f202ec012874f06561ccc54285090bea1a5427b869b014617d436382d501562a4c08986590c86081c06441f98b7616b40fc4029814600fc11d82550b6a02ec29281750051095612a823b007e05e4275425584760354053803f04d20b5c12a8179082509a62fa8199057a043c3614255804a00fc2fa837705aa1a54399423b81aa03140538025007e17d40cc8007028e0cac3998255017608ec0dc869504d20b54394426980fa08ee2fa823a84ab03540fc80a70bea16a411dc6c30e760462062c025018907e601280070292053c195830081ab00fc00381f902ee035405d81130b52053c1a0890e81ab05dc0fc80d50a3e044a06ac17703f200fc012836d0e660dc405385f500061a54909823b04aa038c06a425582ee028c12885328477148408941f982ee00fc012836d0e66029c01f833506e217d400381e50d2a03bc0a381490b520d0408c41e5800e03b40a38149127a2f92054c179004a0664003823a814f029c0f280a9007e009439a803f0a5a02ec0bc82db004a066400381f904770c0415e8be5029d07e605187a0814f00fc01280a90e6a029c93f82db014607cc3d080aa82cf028c00392aa814f029c344803f03f214c405d8025000641940548735032e1a2c16d8199000e05e4446823b07ea180c0b383710c620c0421b8559029d08ee01f802524fe1cd20fcc0a70d12065c345859083cb1b5c053418d8146001c078c17d016102f62d481128153029c01f8199000e0cac18f8147029a16bc36c40a78146009401f85f5000e1ccc397836d06560c7c0a3814d0b5e02ec29685230a5212a42b283fb0c4a13b2051c0a9014e000c05e80a3032e03c434580fe81e302f412a80a9014e028c16d803f01e20794166818c83cb02f412a80a9014e028c16d803f032e08bc0c680bd0006001c23e82f081e3079416680f083cb02f412a80a9014e028c16d803f031b02ec291811302e3045c086c6db09c903c605e80a9014e028c16d8441004a000c0cc848108fa120c843804300ba06142e88aad1b56367414881f920c6044c08883710d72227a05ec0a3007e02f42d885230176114401f80bd0b62028c29180bb0152000c52e802501e203ec0c68a85021a146427f84e0821b1344663850681e302a40538003007e02f42d880a30a4602ec241804309020b6c2fa8199032e21cc306915f20c6141c1b884ab057a04e408840bd8152029c05182db007e001c089811702f204e427280bd215a03c205ec0a305b602a40538113022e139435b817915260ef4233848105ed02a6051803f071605c451340a7814614c4012803f0006001c05e85b1021602ec240847d0906029c040814701520b34318831f05a102a600380bd0216029c0a48147000600fc05185310b6202ec23e84830102120408682db004a02a40f281850ba20494134849d089a08ea134c003000e065c08384ad0e7e19c41b8835b20ce2a6a053c15b004a029c54280a305b603b405e803f0a6216c405d84810bea0494077869705562a8c306826d0c81029e051803f0a6202f42d880bb08fa12040cb863102b2029c1154171861a05c418e8254817b049405e426392ea25dc4bd827f05e5016e45f897100b626a205ec3bd014614c401f85f5032e08ec25480bd0d1603b412a80bb090211f424182cd154208bc02e81850d49095600382548477028c298803f000e03bc11d80bb04ab05e42d581488477028c012803f0006001c0cb848108fa120c040818d045e017411d81850d121cba11dc19904d107e60b68175149e35e20c6c47d0902028c01282cd0d121ef205ec0a30a6200fc001810702b605c405e80ba82e3)))) (q (q (ReplayFast.packedGroup 6 0x1441c88344877f17ec72543bd847a493a1ddc01505810ebe32a836904a90e5e8e18422871717f47d3436b89be01e21aac4d100f10d1600e800680e3199c038433f880221da122c24521650cf62198306866f086c92a860520890cd632a91072062442c8e180ab0dca1c9c948919d0c5e0f040e2820524310cbe203876718310c5639380aa850b1f0c3ee81a521aa0a12186c1c501a60702183c45f07750bc602482f086072d8c89642f78fa61bc2178c015000d0b6e220902e80270e34009800685b3222c43b42d7871e0672169c01504d105c625a81708007000c34f42d180061a02166c00321690b06001850a810b000c042408f8006023a15fc00317a10aae0018c048527000c561429180060b4a13fc003066d09e60018bea80cf000c033426980063f82132c0032535098e0018a7e84bf000c91142558006460a11dc00319e9082e0018b84840f000c55d41f9800629820f6c00318150796001909483bf000c5bc41cd80062bca0d7c0030d0906760018a328333000c83b4197800620020c6c0032111061e00187d6830b000c2fc41719fbe05be658807682d3083c0a04167800619a43f6415f880e01dc6588fed1fbe0e6c5ae83ed096e12e423685972045055e203867c827f083c11e813e8283101c25984af0b6642f43878287198d04fe927900b21e504e627c84a6826f0074832929124fe1354845413380062c6a090c761187245ea08fc40918a5047620390d680b7003402d410d8d9a4a42084d17b0cee1d8207dc21f16fa2f32077c2a3100e137c25d40ed822e07148db40e380062e1a06ac2050d39034e93f8293233903263a5917a818b0a8c26f9260817b0f4489540a980060e34519409f802207c45718a5721b2295404f8aa6814f12bc93040a38b1610da050c0030fd902360018b1080eb0934055405d852e07b202dc00320bd00fe15d929c80771d0c536402987fa42b492b402588fa2c2a011c5950aad002e06b81df0081001e00580038046196c00180230bb2028c01281990c7e190c1c48351000e05d4129826d0052045c35a81408053008c2ec802517960502003c003004a1c8a001c0030cb6008a001c0290006008c2ec80a3004a00fc003863f0c860d443a784ff00b62e6c24483fb0aca00ea02dc0a30c7e00943218351004617643a786b51fb2034a014c003023200a40518023000e198424780b1033248e401180a3136100a6001811905b2008c05185d9004a18fc5e580d28007008c0ba810902ee042c092802906f2023433080a70046028c012803f0332065c34d80a10c8608dc555919104f6183424286310e6a06140018e51012614744bb40038c62001c05183fb04f60efc0128003029a017429a8ddd1ba62ab46d58039888a405a001c631000e028c1fd827b077e008c2348003032e03b407781390756047408f805b04c6067454c8a9702d23a7a014c0a302ee05d4011819904a626c2011c03f004601d40148039023204b425f4039814602a401c871a8153008c16c8029007e001c0968109017616b40a78149011a0dd2014c0a300ea00e401f8007005202a405d81790232053c2d6871a8153008c298852f039900a6011803f0332065c04683f500521cac05d4029811a02a403a802912e6008c0018179023207941ba8106815301d40518039004600fc0cc80070a5602ec0778179018a052408c808d0b5a48e4323402980ea008c01f80290a5602ec0bc811905b2055c07780c4805301d42fa84a90046028c012803f000e00a429780bb02ce05e41b5811905b2055c13286468053008c01f802906e20de41bf80a9017614c40e64029804600a401f85f50332065c1fa860f0a620b9c05d869702f20792053c0a3004a190c31f8b8f06d501d601f80230a4a02ec2d485b5004a001c0a7881101461d9201cc0230146009401f80070072149405d85b50b5214cc01dc811029d00e601180a3007e000c00383bf007214bc05d817d031a14cc01d826f060a2d9c1b58973148a07942878159020e0c6c5e180868073008c01480a3007e001c05e80c905b614c405d8593018a05f40c6814f0a6600e42d6836b014614cc03a808b0bea1a6c3658a4506060c8c053875501aa038c01a893f13da272c3758306819302f401180a3007e17d400380fb0d8e1b0c16c8b8d02ea2d945cd85ad028e291405d815f025a032207dc0a3000e03ec086817b0169043607d834916cd03ee0118b6705b2139439d40bd817a167405180230bea05d45b2836b17361b0c01c86390c1902f6046859d0116008c01480a3004a00fc29880bb0b2604fc0be86030a660d0c31c8a7106020c0c18d8b6702ae1a6c053875501aa038c01a89a7127e27b44ad80bd12f1038e0518a0b128626ac4af80bd12fd03564a38a21135e260c4b180bd830e05bc19f82c904be43b2053c0a3140e27a450e80358a1a06ba011c03f014e03ec0118603006a04fc05d8523152500d605382db01f6023401f8007017a148c01a80bb0b6a05241ba890e817b008c0538607017a03ec1a28112817b03ec0468003032e066405382db004607dc02180e3004a0c0439f89fe811b0094189402381f6029c01f80230176148c2948113026e15da011c0fb014e0b6c08680fb014e028c012803f02f2008c29980d51021008e05381790006048402380fb017a028c0b88133156e008c04686d71a21) (ReplayFast.packedGroup 6 0x8ae118822a8a3b14741c782d30b4215a62b78dbe8a3b3d5c32a874308ee337c130823708823d5430a84b50a3a14c620083e88a53083c38a82d31ea514766da817520da147428745239e0617f43848f0c88c717fc01d81d91e9e0b461c782d308c6086e10d836102ea0b42132c2650bfe00ec6998d4305a6340428fc409041a314c3e187d5236109960ec8d4484ab100412a42578076013c1328257095203a412b803b009e099438b42578bfe095c007803b009e099428f85231ba1147e29885290076013c10581d900aa083420485690a3d095e07482568a47033429e852304f515a6027800f04ca05d40928a770ad2146a12bc5290a6217fc12b453d801e013c0ac920a84af00ec007804f041609940ba812514ee146c29e8db5019a143c13d8257008114f60ec8055041a10242b4851e8a6300ec027826503f603a401d804f001e14c429e8da08a6300ec02782650a52082c00781d900aa10240ba812514ee146c2b485311e1115a6597865501b6141c23b874319be0acc1b48261004a21ca2abc0e91e8505f6027855b02fa0522294c5ff0a5114f60ac80cd04f60204291c2050802049429145318432147a294c03b009e09940ec830e8a4b3c140748f288a4703343f783988a3f10e4117897c8a3b0bac89c450b973a1f32091c7a50862048a144c5c31aad00ee2ff803a82470f6c3ae403b8076048c44080e9071a17f42d082078b863e9a01dc5ff0076081c7158289172a38b2103c2890076081c2368015039a38da103c2890a160764091803b0a3a081c28f8b951aed147e106840924960a0c7fc42079aea38dc1068409177e166425782071c75147628e85ff1c6914760748b951c81142e01d82890bfe38445ca8e14851303a40914207851642f201dc5ff0512081c0ec81230a1600ec074801508da12960e68f7a807717fc091846d047a00ec1de84ed0faa0a1c65884a5111900ee00a81cd02b217f4074823d00963e8c7d3851d0a3e110401d451f9fda1e341f780990a6a1aba28ec5a102b21f540ff8203040a0bac8368b71244a23b2286c0150399142e07485ff08da11547cd42078512048c07485ff040d11ee2f181770a1d081e00a81cd040e3c7a236c015040d0a262ff8123051203a42368b95071e168423d446d9ba2315c27f85c6851311b411e8123041a03a428581ff0faa1f343c28cb11fda3ffc2fe82890bfe143462b8b9509fe3dfa286cf8d02ce3dea285c12301d207642858f83172a17fc7bc450b824603a42ff868d041a07647cd838f07b2357c0e5851721e63edc3e183af0f0a189a1ecc26515c60f6456c922b156913ee0748dc488db048c074846c895317fc7bd4469871e11a2236c5ff08da2e541c785a10ce911b63468f1e88d717fc7cd445581d20e3c2d0846c870b102425181a2851308342048fdb034e01941cf839b0ad20a2c14480bf0a2620e425e42318e86225c85f41718bfe3c0a09dc6690e8648ec25441238bfe04ec09186e70462303c6098e1d1c1e388c1c784211c4a084c7138669070a04cc71081711c3508c609d812308d6142422a84fb077a083c11887cd1ffe43cc3468d4689f73c1c62b84fb0a1911ae09d812308d60e3c285851d077a083c10987cd1ffe43cc11885a11a9914761c785fd0a331684786450b871e17f4274c5a11edd11ae7a98f0304560ef433481330faa3d046588fed21bd08c61e983bd0faa0e3c57180e3088249341188db288ab2e547b2422b9ea63c0c1098f56827717fc09d8e1d071e16842fe8e2682771a3409d850b08a904ee0918655036e08ac33481850e8604cc23b8cdf01423d0411b8acf08823c0c1308f55096a0fa4200869d040a04ec39882ff08d50fa67f383ea84c31c7c1308b2322be2114316422b83b2048c32a81b706ca0e3c05083f105ca143411e822b0c861e84274422b8882146456784e907d20bfc1a7851d040a08ac398804b255d147632a869d0c5e026c37d8af68a3319548bd82550dea4062286c5fd1e19142e33480a10a131a347a844f387be2ad202dc04b00b513b6807924e824717fc09144eba316034a274c6552322094c5cf83e984da0dfc1f48ad724fd139623e84668277464409d917b0ec21d14636412383b23d3c1c785a1024513562208730897717f47cf44b38812474a258c3d307be45847d244ad8902119a254c7430cd242fc38385810e6d12760a9849595de0632247c5fd1f6111ee2fe8de688db17f47dd413ba4fe04ec94844138bfa3a621cbc5ff1d2507661af81d915a2104c0ec8391072e17fc24741fb8bfe3c7a0ecc5ff082607ec8238563039e209c23d81d9082611b2247c5a1071511ee1c884698b4217f47c640338432128c01944558bfa3da20fdc5ff072a104c0e790470ac6014c220847d104e11a422a86a1087e16340a6814905d605b40fd86731c6d07ee11e915303f511560e7847b2386115223dc4130ac6073c823882708db097c1c544698ac6073c823882708af19cc78f44138bfe104c1cb85fd01d2097c7ab44138bfe104c07486731cf1113600e81e488270d7c209442381d23c0a209c5ff0825021600e83df024a1f6420a8084882703a420980530846073c22088e51a8638746da81cb017208f48928433a2b2025a211c8e51e05104e0298391041510462208096881b19cc74943f588020f0410290b887ab35340ce8d4a868b)) (q (ReplayFast.packedGroup 6 0x3f5c1268aec8d4b056c0a6469f8802200c1cd461f8c3e02aa34bc5fb1e191a5621887e08d1f17ec78d468b98323dba344cf0700f63ca2329cfbd00f63daa31cc3c711090cde2358db8863b194c73e424b9d0a3c3c6e0846b1ec5091619b82450d1618e2122c689049e3f5c1228175063a092c7f8850f01560b1c18d906c8d1705d415d851a8c73013c105839102ea18e2344c24f0a6705d42994685820e15f416143058b560c12299c04f0a6602bc39c81be8c730c7431c8a768d0303a4787431d82ea013c18e8b8c8ceb033400680408cc303a47ab4631843e18c218ec149063a47941804375829e0dd40a4465380f63a72282c50516c9193e6588ac88c7b157c1c144f7825a13dc54946398b5215942ef85068c6f05b404a4627901220744018b0e83bf13fc59d804f02ea077a278c3930c4e13c2261c66709863832313c0510726157c132907319f2129c0ae8a3e8c4b11e40bc84f903be129a307c053032518262fd8e6481db0aec07691d88c0717ec6ff45f98bf63a3a2fbc48903a62e6a2edc5fb1d4112ae33584aa8ba703a42c145c58bf63a0a2c8c0e91cc1160e2fd8ea88a3f014c04745178c9a1b7a278c051000d112622484c509e1141688a8b9a885f0064025842f24bd13f622080b71735095611b825488df03a403d43f58ba600ba000c0010465028e32a80a30d390f2e05c846e867715942c1814685db44ac2c8912c852b1104442407b856e01ec2868d8911023a2c20487410bfa0adc03d8e610d9214346c488811d16102488591c300b6347c7368c5d220e093405582951d560bd480a8201046e1a840e1810901410a5615b8ea9071e0a642108ea509fa49ec32a8727252246746fd862f0782071405c820516d501ee440807b052a0cec28682ed0796072c01d83e7056e17f41fa851f056e37a46f382f5225a195489b820501361a721facf8f0dde37121e5c2b71db2366c204820d004e0804141924a877306746f342ed856e1a84176803b039643cc89b85fd0f8a0bd47e88fcb1f1e14141dc42ed98c6319c76c8ef31b3616cc013820105da0bd4141815f0d9e20dc12b83cb10610cee02d82b7071e34b46a8851f0a2d01ee14a82b71d7a220415b805b1a6e0e3c78a850d1b5210242fe8c531e6a1f0c0ce807b05163cca198c0a91e690a564408294856b442c83c8401220e1954126869d066218b214ac295056e0e3c2ed850d056a11ac364910b238606148838655049a02ac19d8de90cde0bd4396862f0c5a08142008ff88677195415b92a90e4e3794372862f0c5a0a2c1fa9290856b0a542e285db0a1a0adc1c78dc5041a1b2488591c320560ad493d8185220e195471680ab017217d47c785a502120bd431f823706d2110419d45f58caa4aa439386e501a618b494881c508020f045b54307860e1a722edc5c5052a0adc1c785db24a230643c281971b8a2e2419b8e2c8bb70a5415b838f1f1211ac0cb8de28b8b0a5402d82b70b8a22046a845c580b60adc1c7846b0a2f065c6834295836e22041f3829488df145c10c81c50c423234324911c886f1e2c04b4295856e016c2e28ebd052a0cdc70a4295856e39b469b838f01160a547988407032e36a421c822f0c9e02e4533910701bd0a5615b838f032e36a488586c9238610dc79986e505164a448ce83c1038a0a546154437a2160e3c0cb910706c2195412680ab0542056c396862d0c5e10dc18d84dd0afe11ba2e2c2b71e290f661c785c480b7016c1c7800f03ca0f622eac2b70ba303a476c45c7841a08022e0c54f217d16ee024857f0b06482a19ec8e1067a18ca2dac87f001602aa2d9d03924ed058e0b1814c87131d841c48a6c83d307a42ea45a786d22ddc31745a39f323e4c3fa8f968147028c317459d832e36da2cbc1971b21164e2af819e8b2311041e088848b17195417241b3852e06ca2bcc5fd1d050ee620383b88aef1c442fb41e38156091c0f1457195fe06d2048cabd081640f404890dc80d301a42ea43b9903a200c1f583b9073515be32a869d0c5a0894399409f871e004404f80068adb2e246d045538cc6467a09bd161026d0e0620e83808a93012c2a9453b89062c921adc36f06b514a618b85da8a47162c35643578a4e0d5a005c00d00150ede1c986f6859b0e4c166432788fe0eda11ac32704691476136853a858b120c162403b833600ea0c4c189229913f63728b53223d132617a820d0e4112a62a484c888bf0e2431f42b7a12e13f48ea82b708bd11ae204856f18ba15c2009c04f002511a62d08f4a88c7003c0fa8fe488ab03a4115c5ff071500ee01d822b05270e4c2b08bbf04cb079407c829284af083420490bc845700ec027808f045508c60748f1e8457095c1158265046203a423484a8846300ec0ec845501d2118c23585ff046111ae0e5803b05a615bc2fe87091bcd08c60e5803b009e08c46e88159002a05d4287814905d614d438084f50b823e8c32a8b5a8463072c30a9125037a08dc3e182eb1fda17f4118446383f617f43848f3488ab03a422a846a84cb17fc13242d182522a4a132c0e91aae0e3c2fe85a11ac908ae115803b0bfe0b447a0422b84ae00ec0ec822b0bfe351c0e58f5b1e0e3d44169856f1b7108c61188fa68457099423185ff039600ec29185fd0a3a14a487991370f861efc1758fed1fba07fc11b822b05a6493462984091b75) (q (ReplayFast.packedGroup 6 0x215c8ab815b19f2116c0a686e50a2e009418d8319063e2a642384063872237647d48fb31e4e0834029855f03260a2c0d38cf91aba1f0c05c878500c6047e20086de81c30864207806280eb0e3c03a811f01c219cc1198e1e81c31434339811f00ea0adc005828d01c20cdc7ad40e1872a092c15b838f0d92442c070853f08d649446dd8361220e09340c28655015619bc051872d040a18b4200920481c30e5417386c900b636dc10680b9205616941b080e105e619548bd823706d207fc19ac401004d0bce6db8395087208bc7ae840f14cd0b9e02d82e71a890a3603a8673023e002c15b828d11021be2146c2f305190c36882907885e722047a18db30a7e0834364902b183a16941f783ed0882443c53682f2851b22047a6411f80ea383c03a82b7071e0a34339805b1a663c14783853f1102065c7808da1023e10247ed885f10260d841e58ffd061a3c22146c07500163c3a03ac28d056e0e3c005867300b601d417a80e900f6357c44081970df2376c1068833004e06f4200840f038a3edc0df83158caa0da2146c67302830adc3944075856e03a4329400b801601d473c8df7028219cc18a828d092239fa18ac05b1a3239ec73b82b71cfa3604204828d1cfe4aa474084b5073e1ff41b08783061b1a4c051428d8c261b2435b414180ea002c4408e7880eb002c03a8509066a01d4005828d1e820c347a783151b6a05047a984918caa40c488591070156238424841419936327c373820f080e084c7ab81411eaa12d419ec16f073d0c561868f4f062a3d4c19e84b2862b08341868f4f04260c547ab84b502823d52186c509061a0eec6da430da53e3d5425a8391062a3d4c0c286690a8e1f0c18691248a8f32c42e6839e867b12bc25a86da862b103c54a839e851b002c03a8e1d066a01ac28f828d1ea60c540918db4862b0e34210914500d6350c10680b9026e442c1e08ad7233a071452f81a2851b3d3c1c68213051316847ab4075a5520e3c0058335051201d4119c8811c3611ac0cb8d7080eb0a241f38335056e002c03a82330df249442358f651b72470c8859107049a0c5419e4233856e0e3c11985a100320b9414686551ec901d63648289071e002c19a888100ea3d2c23584eb832e36fa03ac38f032e084c1f3807508d636ec6de91c322161b94702929107822e0440187c5014645048ce407585ce3d1c6d9820d0172470c885902b0bea441c03a43a391c21a72173c05b1a8211ac680428d80b6084c60c8d4d1b7e1e145c44289856e002c14486731eb50a261c7800b066a168433982891eba3d7c32a8361110228047a184b52386442c37280bb233a4a4439281c50782494c31742898ce63d7c14488811e850a261c784b5183232c41cf81970519037e33285468017002c06f80e90d1a3a4a12ac2470c3d057e0f380d32539002e06f800b01d21a3471b400b8e76037c19a825501d2002c1b584eb08da0a2410990a705763e9a005c0e904aa1cec06f83350dce13ac02583a300d600340f3929d19724af40af85f300160b9a1d1c2550e760cd406f80e909d6012c35c910b002a0564126910707451ae6373846d2006057a275c46d1f350dae32a9031019623845cf42e781a61d0c35782b080172ec4640800b007e0b9a091c0190096056409142898b323e8a12ac0df01d209543468dd084ab037c12a80e9066a1cec10686b906d61a347bd82890ce206448158441057613ac3b0436b845e10e4346836a8d731a347cd436b841a1b9c7bd815f081225f421042899ef63e9403c84af0965057e6698ccf1ef63e940af8fa284ab03a406f82550b86374212ac0e90e76037c19a87450d720dac346838d00d60a2410685c9034e1f0c3df87851fba41e412a81fe8d730e3434685a10d711d162e18f9a8e77037c39d80e90aba38da39dc0df0e7603a42ae8e928e771cec3a0c39108411cee07480df066a1cec39fc3910c1d1cee39d8ad10b92491c7d18b7505d64ab239dc73b0aba17246e8820d208e069c251c40109451cee2ae8d568e73223429588748a53107482340df856e037c33980e900f6390206fc335110219cc07492a9056e01ec02d8d5f063a1be41c786e71f720a2c0cb8ddb041a02e40d387c30f0a41e402f840f0a52441c1b0824d22163edc06f80a3015640ec1948a788e470814051456d8ac6411c02992b902990cd63918f030e46220470786732552016c6998f051cce3c0415b8f07071e3c2c25a856d1e12451415b8f07066a3c2a2b6cfdf0ffa065c3c1856c8e6f03a46fd472b81d20c72150c2a113fd16d609291e10b691c8e34687230ce61ca607486888e471a341184721801e04948f0890701fd1c6e2048b9c8c9f193c60c46778266190433b86428d170fbc2fd8fed0d163c3238ac39305e11bee2e38df08a6717ec79744c79f8a17ec7d042bf8bf63f0a127c24f048a0afc122839305e214ca260c4c1098d1be67c1807b1e891bde0748e7a82c7153c2f181628d6f399c35b8e7a8dd7083c31146db80f23d5236cc5fb1ed11b462fd8f348d9f10243b346cd8bf63eea361c5fb1f1914c603c9293095e14c20c8c61708120642110c205044208a4158902a8967185c25946c19b8a32d46f146b99f4e084c7d146ad8bf63d82122c245208a093c0f386ad0a651ade73f82991d051ad638a902a8d4b02ac2f186a48d5f1c9c5c946ad849e) (ReplayFast.packedGroup 6 0x1fd412583cb1a11128e2fd8d6a823f0a2c67c84a3023e1fd41258dc707974a5423c411f9b9a047c1e544a39a06092c6a9444987fe157c02983910892128c23587fd1fba45f400380f9050617ec37d44a3a2fa1e9a224d17d0bf63e5a1ffc46d07ea0a2c2af855d00a60e4422483ff08d603e4003446b878e0e6c200915681f3200c65887c5050a069417581c5029a053c0e080f9021e129a1ffccff1a7e33e41ff845b08f221a469c4449a2fa1a3a1fac55f22fa0f3e2fd8f3c806f147c005803717560f3c0748e491c9a0a2c1dd824b1aed0f3e5d59047080203a47168d0f1c920f1c14583bb074242e201bc51f00a60e4400583c9079e0a2c1fa80e90892065c145839108d611c41e3803705ea092c6f181850caa0a14337877b082f465c0768369165e105a01bcfcb1bd208341e5910b049a19548838401015600dc31644719a0e092c6b3446b85161fd46f48d67081e0f2a224cf8f04960eec6e243f5879e0a2c1e4851f0722002c0748f15032e03a41c88da91a6e02e41e381850cde47640e283f4879f0f2437480e90776379410680d320560aec33743c98ac6014c1e443cb841a150a1e4c24d220e442c3524385a37611241c1438195924694566433f9b66109434e4337888a0f1c67b43299ebe3d6c2cf8f42864f100485242f3811a0bbe2fd8f4a851b17ec6df41d1811a064e2fd8d4c824319541c040d387220612031cd63078e3e2a005c0630242002c0078e79049a04948f081e306f203a47498cb901a500a61c981928017018c00581211cf239a468d8df901d23a4c0798393032e00a40e88e87076e0e4c74d82f51b0a3a4420482391d2a061414687d5202a08dc173c10903850a366c28e91081202e43c2907900c208140a8809a847348c4829905683a3018c0908e791bf2346c734802901d23a4c1c981971b0a02e4079801d011e133c1d59065080207443548555027a0f3c573810083a304840058063049a13e4193874f186e29b411b87f71d2900a609080631a3637e473c80e91d260e4c0cb8d850172002c74d8b1f0abe014c0cf8cf91d2e0ffc36f853b08b6193474a822f153200a4325412180c6002c1c782b702423a146fb8e7d0ce6016c73d8d190a7e399c0cb8d810172220473b84091fb6204c7fe907921ba081473f83610145048615b80630ce61caa081c151029501d600a812080c7040c236800b00ea018c7ac8f031c3a040c64d8c9f1b6a0a347a781d11a8601ac7a084090966064430b8a950886111c40e839b07da144c29c880c83a3083464d80b905ce3d042048c8d0c2a0e14013907907820f2411c823f038a07442e3878524fe0bbc42f8f53204e1882173c20d00e2133c7aa82b51ea621dc20090790f0a3ff43ea881315520fac32a8237175d0ad65c4840b0e221e1442f86ea851b018c03a810307260a343078d42851b018c03a8f031b6a083470e81030172157c58f805322ae215c7a084010882009c83c85c70f020bac8098637029d048690992b11119040e03a80631c3a002c7ac8f511e0604847a7853f051a3d040818db502b2065c10c81250b6a06ac43a84af0642166c7f4421982b2012c00a8218851b3d3c0f68db5041a3d647a8902b05760a3420081330fc219ba146c53f2409048678183910a3e014c1dd81931e8236d46a1820d20560aec1468401081e3d4c32a836902410a361069079004e1e140ff8c19046e04847a941038a7e3f6c06ec20d1839018e03a800b00c638fc0748e370726065c6ba8e1104960a2c1db8e3a80c703740818062831f133c19f410399720494007824d23c2078c1bc80d383ce48a2031c0dd076e002c03a80dd00c60a3415a8103031e0bd41c9819701a60a2c3fa824b1ba603cc126910b220e02ac0ad809b040a0a9a069c393032e0bd46ea80f3106608343ea91370f0a07148158b8901a63eaa0c7c3b70726065c6d280f31e460a2c0c7824d2216441c32a80ab02b6026c1028329034e128c316409b8caa1a745be8ffb0146026c2ec8388831f36947908a990816063a081c3931a6a065c1268d05041a092c815828705160abc88381031ab10ad61c98f271aba03cc0cb8dd9041a093481582af056a069c143828b220e3ecc081c0ab09a2040c0ad92ce856b1f0c3df87851fba2e245548faf046e0482146c3931f42355478e81971b9e02e4419820d04961f54143828b0f0a40ac7ce805f09a2040c0a892ce849720cc106900c81c32af48828b8881bb018c03a800b01d23ea40708f1f01ba3ea417a812501c6012c0ac8875050e16d45ba831906423e8c5a78b7123e6159206ec2f5024a003c0748dd1041a44dc0e280dd1761038603a800b01d23ea40318f9b1e3e03846e88233802a065c0258159043308645a78b710aca17842bf875c84334794180831b06f21522070c0e91aae20cc10687d50f0a2e2415a8fa280c70eec03a800b01d2018c10c80e10b263742070c51f059a014c07483911e3e3dec17a820d1066064c0de87d51aae07143c280b9004e06fc0708401062a3e8a10cc5931f51018e074839100ea002c03182191b4a37446ea80530abe1fd467c86251ba508660298075001603a4031851f0722061410c866b23b23c7c0e286ee8433442c126910701560e44337819304320bd41068833226e40ac3ea87cd038a1e147ff80d30d4e35647be8fab081e41e210ccf230abe))))) (q (q (q (ReplayFast.packedGroup 6 0x47c8a2800b00c600140c985fb1e1a048c1d78dbf0802083418690d683333d940708ce91b71047e002800b00c611141c6811f04fe17ec7b780e119d236fa08fcd491a66084c13f8d4c80c70014031811f02423c14099866f245a07b41068db68243014c090411f871a45142948d451e0a00740cc8db70172083432a910b075e04dc20083c115ae424c5b54063800a018c28f8f5c80c70014005851f006f3c141078007a45a1ab2002c11f00c6001c00581a1059a0eb401b8bab0bf603a47168e4d1c960bd40b486630dae391c0c2865525224674004800523de032c0e281e1007a22f405581bd1786477c6bb4037806e17ec0748e2d1c9605a43a18e47034b195413040378cca17ec01b8e188343001c0388063000e002c2fd80e90152392a08fc007076e047c0318007001603a472083bb253e0e8472682f5226e17ec0e291d91c95047e5d58063800e0b34031409b8dae199c34881a103a9018e0058063013603a422283e7047e0a142fd82190562047c11981a5078e336444284010352379a158c44507ce3e246b083c7110a08cc36042858016001c031809b047e03a4222838d05620a1417a85fb0fc21a5420085e507710a162fd82848563002c0038063013608fc07484450bf60a1417a82b1205e10043f042b183da1a82142c0a91fa108fe005800700c6026c07484450cca0aac11f871f00f212bc08f853107d20814200902b183a4a0c55c83ef04ee14d42f8423f8556199422285fb043200dc7e44219841e32d481582bb1f19026e03180070016026c0748219047e08cc6ed820d205617ec15d8fba847f03a41c8823f24820a141ff85fb1f1a093432a910b220e0eec0558de70e5a083441983350c590a160748618847f0e44074823f05ea0a1414885fb1f923e3410782010faa0eec6588ac91bcd0a1614883fe847f3e3c6b381971f96193c6f4421981d20e3428f819d0d99026e07480630016001c15582190e82026c401861706d6376a10cc0e90e8206fe7db92010d99026e03c84af0e823e0c8e28d5e80c7002c00380e91a6e018c7948445049a026c78a83c7066e33644428f31080236a488583a2813717ec198406385221b4202fcb9d102500de36b87430047037c36291070561001e00380230726002c01b828b00be1a342fd8063049603cc0cb8d7a80c703cc72a405f8bf603cc70c40378bf603cc7294007801600dc22280230726001c031809b05161a340df85fb01e6065c10c823f032237b4685910b220e189c126805e847f3e641258dca8433184c65a85a2837f002c14584450d1a007433c84cf08da21dc83285fb08020f041f588151026206440e88051ffe223c3b483b5034e138c10686a91be614d41c382f50de5026e0058023006e018c34684450726026c2fd80f3032e35a47cb86391be1026e00584450cf2133c23688770bf610046f88fd505ea1792031c00b006e1114011839301e6018c0cb8a9f0bf63c6c31c8dae81231b9494840638016008c01b81ed153e0074267887720ca17ec20083c11b5e442c86b80b910e6205408d9070806f002c0118393000e00dc14580630d1a03cc0cb809b0496024204dc3ad098d02462fd8de080c7002c003802301e614ca02fc7c50156069c0ad8205013500de07982be8047002c01180e91c2a441c01b82050a920e8201bd02b05760efa011c007001600dc074805f088a018c1458091023e06fc10c83c70bf6336420084050806008c3e181a7040a41b2011c3c70fa21dec6588fed076a163c8e283ef09c6165401180ed107633ac67687f28433065c10c8cb5092235820dfc445034a0f1c2fd833719b222146f38de3080206a618a9196834b0644683411fa20e024c102820d0a923712049d02b05761b0a048c28b088a3c540488d3701261f0c0d381a5040a0714836827b0d7606fa049c3c7075a1f446588fed076a163c8e2839b07de17ec25c84030b2a06a464291428123111469b83c7110a36a2031c00b00be111401b80e900c6358c7c58cd9110a0cdc2008de51f8e012c8368159002a08a43ae80750bc2179c270405f806e03a4003800b1f063ee41458f2900be1f0c60c8285034e3edc17a820d1f7a12446ed405f9f72357c1458cb1238a12bc04883c719620e6c20091c5095e1e143bd8f291bb608341258ac901723ef47db805f005a0ebc0a8811b000a0402048c04b0da500de0058007071a00dc0748093023e33a4222828b071a024423883cb047e1f0c2fd81a7034a08340e291d91bcd08fe3c68fed07d60fbc200856b047e0b646f1423f8172092c11f43cb8fea2ee46f44091851602443e185fb034e08348a28de68123024437384450f1a3fb41f583ef080215ac11f83af07950ffe2fd8d648797378c05c8d60847f025c04a823f0a210246107821309da069c11b87c30f7e1e147f68fdd0122465c6f3411f85160e340cb8ddb04963ef42d086cc812703a41c6801d03323794106902b0bf60aec7e64037871a33a4374828b0016001c0748f29088a36a469b80b90bf63cd48ec9197038a08dc21981a4800f002c28f8037000e0ffc08f846d0516157c2ae83ad0796112423588030f8a069c0d28093038a428493f8cf907c91126689824b19f50f2e719824b1ae5047e02985fb0c7a394a07cc5fb1ca5001e23683ff0abe1574029839108920a2c08f917d000e03e467c846b0946) (ReplayFast.packedGroup 6 0x14005873f0352001c2fd803f1edd001e03b820f18323fb408e800680ef00fc34b4063801600dc002805901d2018c22280770bf6024c65a803f1f91024e01f8f3480ef3e2478a820f0125018e0df8f2880b31cfc002405783ce2ec4092809c806f01ac0024031803210c444583aa800b0014018800b006e17ec02b4037806e0f9c01880050016388403190fb1c360164714853f1fe608cc6b8405987ce303c60983ad0dce383c2fd8e270e8619a402c80df1c45016659e8ff51962125c03b805880c70014018800b00c617ec71381231c1e1dcc6b840639c46002c2fd8e272402383a02bc0f31c4d00de00580050062387c02980370c7a473a01bc0050062387c1c8800b1a1a0eb4710803721f6386c02b80630bf6389c0ce81851c4a167c3fd88031c1e1ddc30b80ed1ae21ac459791bb07ca4a42031ce290722388c2fd8e27033a389425a8711163a0eec6b84057872217ec2d08e26806f0014018851f1c3d00c6002800b00ae00dc222803107260bcc0e883c7110a03cc2fd84ea8063002c01b84450062001406e806302360f1c66c84010bf6047c7838f6903421a7208fc00b000a00c406e803700c6046c22283c7110a17ec66c8401023e054c32a91ef019618b48838b5e82a70f9c1198dbe823f00dc00580dd000a018c08d83c7088a00c44428cd90802047c0a2c69d111608a403a411f9b8236f429f84b51521046e22283e71a8e353c29f83ef1a66207430b82331a01018e06e8031001600dc222800500c60f1c66c8401078e221408d8743110a047c32a869d22f608841b4411f8922368208dc5fb092236fa084cf07096a3c2a031c3e7075a018c0c940df8d5e061432a8a6d22f6292400491ef093903760058037088a0f9c0188057000a3d1406e8f4d0bf614fc7a583ef103a1da48cb82331e0208dc5548db281bb002c1f383ad0bf63d2c031c7430cd21abc32a818514da45ec524903102a6002424a40378062015c0058005006e018c06e808d0d5a014c2af846b0c7a455c8ba87fd08021e0c2fd819881bb3d0c029863d05dd018e6a2805301b900de01880570016001401b811b00c604243568f0501be08cc3b98db681bf47bc331871f0e860fcc06f8707028a18d48cb41098062034c148800b000a047c1e385fb1e1a195408480cb049a0eec0558dbf0e5a185c34f862c80c7018c7a1411b8016001402b8031006e046c0b783290bf6200c7b087c523b2071478291251b6e1244119416f8722065c00580050062014c0b781911b721dcc7834191878e06446de86550b3e1fec3bb8416832302e43b983c71e1647642cf81c517e505be08f83910cde061208fc391078e411c923840107361ff43c185fb0b42066208dcf430bf63d2c780922d040a083419f40379a8a0e4401b819d032500de1c88185006e19bc15d83bb1a6648bc6804037872216840c9403180ae002c0028031006e046c2fd811e8237015c002800b006200dc08d833701e60bba08dc5fb023500de222803702de3d1c1e38f09032233642fd8dbb08023dbc83681a1840a48b20b7c337034100de6a08d491a8e101c2fd90d71a9a204c3fc885b1fbe10ac25a8d4a806300140058031006e3d72018c0310ce2015c002800b0722018c0b781e10bf606747b741e1872206742fd8f0d18320eec6588ac91b7d05be1c885fb07a9018e1c8819d05dd00c602b80050016018c018839303c23d7c7a18f5d02de1b5478283810b3905be6528ca10dce2efc78284af02de47120f0c0530abe0e0c42b91570882116c17783c708d61fec40283b509c6009625384c5004900c6005800500ae018c0f080311ebe3d0c7ae8f5b0daa12d458e82331b6d00c60d480311ece3d947b58f070e220e041dd8db8806317ec0188f091ede0aec1dd86b4806317ec1e38213043212d45c087110ff61ffc658877710ba19ec1568031038a476460c8f0c84333c2c9008f7284273c3c9008f768343068478041e180161b9c0f08f5f194232947ae832902de3c120f0c00b0722411c20081a9078e17ec28c84e9073632c460c41a99e023d1c0d0c5fb041e48b47a540639a8a014c03180dd8c7a064a031cd491a9635046a384b500c6353c3888b1d07763402031cbd317ae1b9c8238d3308020cf202bc00b000a015c03181a1071a06743f08695080217ec86b8f0d01ba36fa0d0c00b00c6111402b8005034213348b98bbf0a6a026c34541a18016018c02b800501520aac36c84450bf606a2031c057071a0674005800500ae018c15586ad00a61074679910315ea153422784d301760e942968b27049a29ec15780ab048e196433b406380ae001403182911eba480478240638016001400e85fb00ce3d8202bc0050016015c03181d108da420433c840121ae204c2fd8ffd03333c3452d8dbe823f03cc7b7411b81e63532031c00500ae002c58f80f30d59015e0028063023e015c08d81330cde3c1c09187731b71042612381092331046e6a3800b088a0e340cc4057823e002c0318445000a0684099866f00ae47648cb81ed038a08dc0f0922d040a08346e086550a7e169c3178b7d07de0cac40a8819003a127c3bb882f020e046c25780310766126a0f0cf0f1b4214fc05c81d5886e0fba02bcd33245a07b402b41a1888a17ec0d081a9057607b435a8f0901c236820d4cf770a7e1a2a0d0cd491a6648046a6411f871a)) (q (ReplayFast.packedGroup 6 0xef41a2818281f722040f78881047e09542ff826101f63d447d487f5096103ee1ef91610462022426d87d90802004c07d818308760ef424392c30faa1f340e28fed1ffe33bc1bd8dd884ab220411f85fd0bfe0954130cf5301d23e8a12ac20f04aa1f8405484011f6a3d5c7cf92691f4d0956107811321e61efc7ee90db0466060a118cf4f1f421fd47ce41839c7638743fa8e3e822735646a187f51ab903ee1c680e280b3007402c40a58bfe029207ac42714d1029611880ef014a17fc07d40a5824603bc00e841d0bd601cc43b80a50f7a0fdc10f86050306431407a811281df458453a860701dd03ee09180df071a061432a856f01f619bc200836d0f421d34399844122f618bc11b82051d4e0c3a039c07322422fb41ed83f8849f220412788810bfe03a47a9424f8bfe3e8a123c5fd0bfe3eb211fc01d007e0e340f240c5818a08fa122c2f5246108fe11f8881003a0e340f291f4847f220400e838d0bfe07948784239836e17f401b8e9884670e34226423188463c7a110c6731e0908660748f74842703a47b141fb8bfa1c72062c08b018a00fa0f7c17101d207ea062c0c503a317fc0e88881046107464408f02818b031430981d103cf137c8b08a750fc20a8c30385230d31078e2fe85ff1f6907460e8888103c617fc11e82f504061f3c80980e91f4a3e6c0878085083e14d46ab8dd1017208e4950809683c717fc11e8f4f1eaa1c4420f8db5042a40f43e6885b0c46100402987c883a317fc440870501d23ea2062c5ff018903ce0d881eb0a91031606280f311020e2a079c0c501d222041b240c582460314079888103a208f47d28f510e22405417a87cd021e216c29a8be91ba205640258b4f029205dc39e836281e7031444080e903a214fc11e8f55021e0bac0798d4303c307c427940f387ce022c0108a391b6a068407941d183a222047d441d181d222047ac416386ee058a0e1c2b70d11006600c84c0837f0e542d941b3856e0c720d4c5e70bed06862f0842e83330014555419382460d620c8c19b08dd063e1c98ae082df00342dd415f802a484a0a9c11f1cc104ce1278004824707bc0d9411f848a001206ec57f00ce159202bc4b51fd500fe01f80dd023e3a7402b840c823f037401f80571d260f9c18e40dd81ba00145d440dd80ae41bc06e82d7023d037602b906f01ba047e074857881bb059c06e411b85ca196c21d40dd80ae0374837410f85ee406a06ec0dd11020e3c2fe80e91d0a14fc0cb80e9021e44ac89683c11cee0a546c0410f9b1a3a3c5e28eb081e72d3c003850e81db40845f440df885a136c43b40dd80ae03a473c86731cf5034e11e901481974a2c8ce405780ae00fc00285ff0b21027622d8655233a49fc2968a270c9a49c423c4073803a105420d805987f201cc05d40578bfe001472c403f800a023415b80370826397201bc5ff0c1100a633980230145009610280238eb6470c183400b9fba493a003c5af0ac9001600280070046002c2fd808d1d05008e00380051cfa008c74280251cf614fc0058df7088a0fbc40a90130bf63a0c8cb803f046e34641198be1012d008e003800500160934883910b0bc602ac0ad85c50e8619a401480230b822ed416185a0804b001400380251cee37dc005873f1cfa0e4468c83c70776360405c85fb1d0647640ce81c51d0200bc3be8b80804b00140038df70016147c73d8e7d088a0094742853f0bf60fbc74181ed0576465c40a8d81046e404c04c809702da02e428d8d18804b09fc2e24007800a001c012800b01e6180a012c007000a1cda003c005006e009402b80070016016406580d301ba00fc02b8cb9000a009400580ed01be0bd42fd8ea1013a2ec206ec0f301ba03b622285da81bb03741c9819701bf17ec75084091b1903762fd8ea10ed63482069c0f30f59032e07985f880b303cc02c40258016001402b915710ae00dc065845b00a6157c31e87ad05ea002c00284410f5a093419c816d22aa08dc0e1810f0049032e005800500ae014c31e803700b317ec759405780ae001401b800b00b2032c0748eab1d3a39b48cb844505ea08dc2df8409007e08cc6c440cb800a174c005405980ae001401b800b01d23aac39f83bb1a3e362473683c701720bd42c1919723b208dc0e282030dda00ba02bc005000e2d6201bc68d0016001400383c901d23a7474585fb1d5200a47528337007e347a011c7430cd21b5c01140298e8619a432a917b0d5e40c412a400780d607b402b8037000e002c00280290266023402c84450f5a420420085fb1d660b9c17a809d846e16fa02cc08d0bb500a602b8037000e002c00280f300b211143d685fb1b1a00a475640599a3a3a8c6c38e9f1cd60bd40c7823880af2c7c00340378d1a001e0f6800b000a001c222803701d23aac68f8d89017239b417a85fb1d52465c11b8473040500de005838d000a03a42d0858280532ee46904007800a147c5d34005800a00fc02b800b000a001c02c8037013a00a42fd8e451c320cbc727409d8bf603cc71840938cd6034a02bc00700ae0014005803f239d015e0028007001603a401f83be800f0014003929d1762195402b83490196078c396862f06421c82014c393005101de36b919c80530edc014818480af00fc0af402983ce4a740af86b32339001e00380051972015c014406388162cca003c063006e) (q (ReplayFast.packedGroup 6 0x3542ff8bdf1f51008e00c80d5013e17fc074822700463d6204fc0190132084406a82190bfe035400d80e91ee23d6402b809f04d214d40658b4f02b2012c3e0421181aa084a084c15900964272014c029003217fc5ef8f1e8053084404c801901aa294c014853f01d204247f58f08847f14d4103421181aa3cdc06a8680840f0564025886d169d03d600d829d044606d204cc5ff0032006c00184a501d2000c2ff850d1e8100a6113810b1921006606a801b000603d400c85ff01323dd47aa8f671ebe3c2c6de853f00b610247ed8d4b10263ff40898e2506c2415c83c8f6d040a00a204cc5ff01aa006407a8099040e36e47a88f5b0bfa0bb47b4420781aa006c25a81c7040e37046da853f00ae36ec3c98401022635c411e85fd1b7e1a74896820509a9081e25a80d508120d9c1f4853f08823d642fe912d1eed071e00d8db71e9e071c0898e1e838f05c411e80b90bfa3d84896912b08820f0404b839d0ff21e2204ccf0f1e0a04247838da10a7e0d9a00cc0f501aa006c2ff81c7003203a47e78fb91bca3e9417a84090226392411e85fd0b7e49747e6401981ea17fc0e380d5003603a410380191ba237a40898d77047a034c2fe87cf18ba379c8098401080e44b40918de30882195404c863102da0ae4370401981ea17fc0e380e9040e084406a801902b9084606a801b081208fc17a821118ba091406982011c8e0814127c10b0369084617a840919a6333c71b823d01a616fc3ea844708861e146588fed073e30ac7ed84b9096e2134427902910160f3405c907900c2084417d423f9f5217f41768fd0840f035400d8fbd1f36376c17a805b1abe044c720823d0bfa406c05c8fbb0f9e44b48098410838f03a46d48f291e3e17f41768f34821719545be40f58036000c2ff80f51e8236cc7a1805b0226000c6a080d51e9a3d1429f838f036e386c28080b903aa110466a912d0cdd03d62ff80f50006006c07481131ef503d62ff800301ea13ec06a8003036e03a47c7910d1c5a3dec80a85fd00b61f3c7c68d512026186c896401982ea013c00c810b060202d405783710682120c44a415d971a013c0ba8aaf02ba15942d48a770609064e20782150a1648c20b3c4090cf9035634680d4829713445dd413b8812316c7ed40d581aa04ec2fe85ff1ed2059c7a840d58276081c06a838f00360794339838f0bfa048c00d81b703260f641f88cd51ee63d8432a84b5029618fc8bd84410216060c1a783e90a1e10246df4193871e027c2fe851916fe006c0c9820501e616847b782151b7d064e2d08f6f1ee6389c7b084b5038e436a0b8c05b1a89044e1c781e481ab04ec2fe85ff02e23d5c334825f0e863d3c089813922f629b411b810b0882035438641138246006c0c98112846302ac2f1817b82f6143a10ed27f15ae4672103c13b0006081c1c785fd08d1081e09d81ef80061c5a09dc13b0036073409d80e90bfa07bc0b38f3500060e3c103805b1aca048c00d8de7081208740f28e4a843b379c1c7818507ce08f451c8fc90caa052c31f844108a21c8c75342078b423e320f7c0e9027617f40b386731f7507ae3398f8283a323740d84115822a13820ccc251030202ba09dc13b08aa064e53a81eb0546199409186d70bba1d0c96380aa8277048c00d8003032604e409d839100a2090422e86ab030a152c37f928f0c8e197432d8251087e02ac46e90b68277064c09c85ff027603a478f8f9b1f4e0a647d141938326097c22a41938bfe03a471b8f1f1f3608f42fe8fa70e8604ec536917b0882042c85f80d58a6a28f406a87308307087c57d82528277048c00d81138226042c09d84768273048c00d81390e8e087c0d881b503d62bfa0a5c7470dea087c317413b8cba178a09cc0fb22f5044e3a18669176a04ec0da410b8246006c1a181930a3a159c0d840fb8246006c1288249043e15c207ac00307ad032e091801b11ba03ca001c0cb071a000c2ff85fd11020a22065c8810bfe032c00185fd01d2081a065c27f0005032610e847b11b9016633284df22c229d4151907a8067087c133401986da0a740c94003800600cc8408059099e0ea4242801909f2155435440598466000c2678033075242042428b1f056e007402c80cb21361ee421d858d2002040414e810b02960c041a383430191016626783a92102121406f80fb00b1032e1d39081090a032a019c233000603d401940fb8aaa04e2065d08121361aa2019c03f000601c426782b7003a0e9c43b808907b619e420080cb0bfe03ec27c801900b22a64019858d020e0a1c8fb8711091d03ee0018b1f099e21dc1d383db0d7a11b421d40f5874e0f6c06f8059099e21dc15b865501b61aa451e870281970adc12340c98c82191c2438466806735747d78e3f00663762052c7610b6e45ea018c0f500b1000e001803111020292062c04f067100c61198030810b17fc25d4031800606dc00e80f501be01641c681850caa00c426f8695011202142db917b159e06648ce8683218e18ba042c6550f421d848c88199019500c632a838d030a00c433780c9159e431c2d340038006066c062824e8007074407d8881047e17fc04282471f5e02a40018fab1ba613247a94085847e22042ff85fd010a3e9c7d48f51015217248d54085910217fc2fe808501521982042c23f110203ec042820f0bfe044c87987bf1fba) (ReplayFast.packedGroup 6 0x4c601f82dd008e0f041438393071a0e3c1028131095e0d742ff90d11ef50a262f98279050a02ac15986dd0536118c0b98075039241b2142c125071a00241c8800d06ee0a840b2832510e601fc04380d90b0a298c21a4279824a27fc05582b30dba0ba20f9c1f3001a035c092804084d3101c7794267819a002418c826714e21184055426785be0b7433a412f864604ba130c00906920d2c05742558bf63bc20cacb5d041e0652128cc691ded093675c823f8bf63b0a11ec01b11d508d611a8e0281f303a4005400581f217fc70592c9000908e607a8206846b0adc703808d18590896003803b007d075e15b8eca8133026475c41c1a11e093405582af049a075c0e0422184ea433210ec3c11919086677885fb1dbd056e3938225053a056c196421385aa42a2108c6630dae4984663915f02e61b1c1f081b88413082c67e41ef816e32320e8c0e91dc104c60988101046a01020b8c1dd02e106964788669034906be0ed811e834b23c40ee866502e3467461f821c82df1d0c0d2415d843e0dca078c0e91a490126066804902ea2e6c078820908a6052e0b785ec828b17fc00386e701320f9c0a0414394c62ddc34e413f81d23b22060c45b00a64aaa05ec0e91da502660038e6900763c9a01ec0c10105009621480ba801717f401e800b071e19cc04c81cb004a3d8400181970ad23d2a012c03d0132072c0058673071e1c240128e1f047a07e42ce40258016143401e8099039600940058709017a00f401d800b041a07e40d1823d0f8638a47f6853f060502f63398d71017a08f409f83610eda1c8c6dd4025807a02640e5800b056e1c24710823d027e07e43b68f65004a36e204cc00b0ce6016c2fe838f075a05c46a6800302960bb40cb8d0080af13840af403d8016001c01f85fd0e123a0a005c1ef0bfe07a401e839100ae060c0ce8f55096a026470e823d00a6082c6a181cb03f236d48dd8159002a1d742008425073e3d4c00587fc81330e44028820b05e200aa02bc03d0bfe3d442fe8142807b17fc0f4803b03de0e540038f4f0132124c0c1815d00ae198c36b81691ea60674948919d14920f040e2815908960514004803d04f602041028326828b01240ba8149160e06bc1f240579eb214fc7aa879300ae10040a28f5282bb17fc0f4803b1eb23d3c04c853f092607bc6da926f03a20bac11e815d1c3902662ff80991ea107e6106901e83d317fc0038e7883a33f6c7f78aa8838f1a1c25e41b78caa1d848bd85870dc6457a0d8c04f04150136026838481b7195459780db0a0d06be0b780f10ac906360038238830717f44154167869247b2078c04b019a1194078414b9e82016c6a04143856e024c7ab412f8092487a087c3930cda3352053c711014d005e00b81d081db17f42ff8f7e81d70d0c06ac0ab11ba07a2008c5e9002207c41b983df087a21ac02240cb8ec21e840c1837f04a500ae22e82410d5606a428240078056001c1c980cb047600ac003839300d3082c0f88068819700ac003805f01a607c406540d38726082c8be84ff0285032e092805d003608740d8843d10d60102053c0ed048900ae0158007003607e2015c007056e000c01585fd0bfe02347bf409f872619ac66a402b800e035400d805f005603cc06580f5040e089c29a81770a1e0bac1a38341056e17f42ff809f1e4a38f47d88fb5021e091a04fc66b09fe1b2a015c00700be0adc011802b013317f42ff808d1ead00ae091800701aa026404f82b70bfe17f40db80a7081219f46ad802b1c79029e15b808d0b9500ae11e85ff0bfa0adc20480b9147219f41238fb519b6087417a80d3038a16fc3e787d50fd2111c22187770f0a32c4154802b00c203ac1cf409f8bfe0adc0fd81671b49026615b808d0109017e1c9801b033e09e40a540298692146a003c0070047006c033401984423c0a003c0190546201c06a801b0046089c00385fd0052154c7b440298006006c06a80190546001c2fe85ff013e00a44038023044e03d41028553014e3eec7e482f5080e08fc5724029800e00642fe85ff00bd001e00c80230bfa17fc01480d5100e089c07a82050546006c001855301d23ddc7b780991ec24a1c17580068053035440382270546006c2a98474800f2234103850f09ba001a011c019004600a42fe85ff00be04bc7b482d71ea104be40382050546035400d8003013e029c17a82010f9a1c6c6f382d71ba1029e7e882d71f51027e7c682d71ef5017e79a82d71e3d00a60118019100e0814151801b000617f42ff80290a7e03a404c805f1b7e0b5c6da405f9fb6102402f40999e960b5c7a040298bfe17f406a80e91eee0b5c7ac40238032008c53a82a301aa006c94c85fd1f76198c66386d724c2154c097830b035e4a443d080090319008e29280190bfa17fc15180030aae03a47b080a7038d006600c809f004617fc5ef8fa48047027c00c80230bfe14347a84023803202640148023013e08441098c91044e035408542138bfe0bd407a80d50036081c29a8213039a3e8a109c4070de2206c1f64211813e00642ff8bdf1f35027e011801901ea026406a809f0422084c11392730caa1ccc317421381d23db4203837b0bfa17fc4098f731eaa1fe48d98b3c842314fc00d8211044e41b42008792842303a429f80570bfe07347a9409f8bfe006400d80e9039a3d3a011c0190046)))) (q (q (ReplayFast.packedGroup 6 0x3440d48080816311b40ac804b002a02c4064905d0102088c10380cd0afe176420c8564819b0054025815901920204058905d0446081c2bf822703da0eec21a40c98776032405882390afe12240f68435231e003494040c9816211b483680750446081c00680e50bc217641dd85648163003405840c38bf63b42058c0150162032407940b1824e0a5c43a40ad802a012c0ac80ad07f202ec057c12902bd02b62148081091a4482050cecd0de23b4a02bc075001a11b40ac804b002a143c55781770eba02ac2f085e7024e0a6c02b408784f61224836408389ea2adc241864480ff223426c887480eb05640258015010209d48364067856e4b2a02ec165002a041c763805d008a13440e8405d802a27fc7638eb904523b8c0b281070a560de433887f51dd211b40b1808f09c101060b28015035647ac083402f802a012c03a888d02be04948f5402d9fda1e1420590dd09fa2af2015c4b5073e03a43fe88030ffe1e0c7ee87c5105e21742c4802b093200b475a8e59041a171c89281a703fe019412c82c9005d00f61cf88030f8a1ff47ee8783041a171c89282571552019412c82c9051e0ccc0c4402f851e0ccc07e8188805b12d4015849901d2006c1cf87fb100a3b1c0168d2503e20dcc0928067156a01041028027078207ba016ceb500360f1c01e83b51d9a110406580fb16c900ae25a839f0ffe21743fe87830ff61ddc07487930c56009c1c88053041600bc143867f0d4600ac00d82631d8e349411a83b301720ab4016402f8722014c105839f0ffa1e0c017802b80aa3ad46928e59041a41e40158234805f0e44029820b073e1fec3bb801b04c608d47638d25076602e495a802e808b011402e8ee4808b3b3c07480451de901f6178801502b21a140b94045811a011202ececf056e03a477a40458bf63bf2021d227041e21f2013c13f00923baa007cebb008a011c72f83951b32010c10681bd001e07140134047833604fc77582b7008e3b7a02cc05903cd012615b80491dbd003600680e2809304fc775808d04a9011e72f809f04a9009e32a80a122ba0862007cd9904023b5c77691ad0326009c0078d2a808b0bd47644043850e092c764403d842a48f41cf87fd0f063f7486e907903fe48c40618c7f06662242014c00d0475005e1348eea801b00a402e8029002e05dc0228393071e041401e800d0a360db45228646807b01140238c7514ed00360228047071e00241c8800d02320d241a683410c8e190424084670b56053a006c045001a00f40968521008500f61c9838f0012141c2d4814f007a062a023c0cd0302098408c807d016101160048045019a0664014800d11ba035409781b4808b00a40228047002f07c400b40478be60e3c1c882b90e9a1b2c3238641031612b2022c029072606bc56780d5069e0ae428d403d80520e4c0d78acf01d500a61c981af071a17cc0048391001a00a4056804901160114323863f04e2094c91c834f02ce0d0c365807d0a06011c386890d0b020a7c30080bb01b2195c01e4047872600241c8833b0012053a022c125015a02bc15980ad0e861d3405783770602003436e807f008e011406b80290106190c3a585f300121b1c0d68655045a05840a6857f010d02be006807f008e011406b80ad0e961d3400480ab054205944ff810120760724043407f815a1d3402280d705120df443a40458052020c321800d008a04440a540458052020c32180ad0e9a0e340048391001a48dc05780450156477c32d8655086a05ac2c2807f06fa041a088c0290106190c056874b0012003429786550cba21e424580bb001207242c6807f045a0c840834083815a1d2c3a6804901160e4c0d78009001a094c136826b0256035c022807f010614bc2428b08809300a40248393035e08d40668b9a815b04c40564105869a041408c812d157d04161a9834d022102b60568029024a04ac321865d020a0d4c1a6851a820b04941c981af071e0034082804707c62afc08b82bd05aa21d2082c393035e0e3c00681f5020a02ac55f81650941052e0218605008104ae1c981af001a0d4412980d7148d02b61c981af0052191c31f82712472094c1a7851a805300a41c78391015a036406b80cd058a119c0c585ab029604ac0aa414b8012052a056c02900124334014838f00120e440068159015a02045cb84e482970dd408c40af808a0b8c021403d807a0112056c159071e0e4400681730b5602b406c8a82815b0e3c0048081015e28f2014c393035e0e341c8800d015a00a423284530492056429e850f02e6052c21a80dd04ce074c28a82c2805300341c981af015a00a412980d7072606bc8c8827a815b0e3c0048391069e0b1405685b923220c44233414b8bbe052a0b9c00909dd03fe48e88711411012607f817309ee01220b9c13101fd02c61c9838f001202c408c85b10a0d04c60668393035e0e3c00481250cea0e64082852112ae141c0aa80b081ff03fc09880e907260e3c1154131871e060a082ca51154a29da07fc5f302620db41b782b901fe0a9428d835324d503fe09882b906da08942f980ff0dae331c930858704221b1c0b981b90cbe1cd207fc13105720e4c1c685f3001a049408280ff07ba471a098c1f304f207cc09880ab06420a12098c2250be6002400682b302561b7416e811702e6182c458865502c204c4043873d1595) (q (ReplayFast.packedGroup 6 0x75a019c13300660176003803b03b201740d9868d072d0176003803b03b21bdc01d800701f20514733401f803e3b1a025c0151b2500ce01f8e5906be002600a807d00f2009c0438235001205b403a84450002043c2e8840921ae2054809809501d202e4696817702460572004c027010e08d403e8079001201d408780e90036000476c840921ae204c7fe812300c201740814009804e01d40438235088a01f403c80010a6a15841f7881d0ed2002407482eb0dfa3af410082050095002603a84450a6a0fbc4098ffd0ac200040748ed9081201840a8814700121684019406180ca018410280b906e634b2043c13900f101f603c80e9021e366a03cc07901d21a346cd4079804e03a403a807d00021a3476c840900f201143b387c3151a4b2a03ec07d007d01e603c84af0e3e01d4204839f06ce1ff429a8fdd0bf6427c17585c707e63b0a03ec29302a501d603a838f0b4201f2041c40907d102061c7821a80ff03a46cd407d80ea0b3c00a807500fa000402d838f08420adc013819100fe03a40d98d9b1a5a006c0918113046a02e48e186e51c0a028c9488205043901fe03a807d0002175203ec2b7034a047a03ac01f00db08f4099401f83a2007c0878e5c803f000476a80e91dc215745df8027095e3ae400f8257002a365a00fc28b06aa0112000c003003e09fc0008133055601b42c58ec680db007c001806d000204cc29480270322170c0e8406d8006007c13f800102663974155858a803f000c000813304fe170c00f80338bf63bda00fc001026609fc07480c28003170c06f801f024600c42ad805d02b600cc0bf814f0002007c091805d01be00c40ad803302fe1d241c685a122f6036c385405d85fa0bfc0194057809e2aba025c6330c5e121c5d04041856e3b1c01ac5fb0cf23b42017c2b71d8e00a62d080c2804b17ec77f401780163b1a00ac04b02b211b4012827b20da021c014802f008200342878149058e0c4c0728015068602d200ac02f111a0094836800d04f6015c0258159008205242a080870052143c18980e506ae022c2c280bb0ab211b41638017023e005402a830106ee0c7c0c38b6703ca10d427082bd0c2619c434d80ff00ba00d449187af143d017648b87af13d500be02b8029004a021c836827b08da0564025802f0afe0b1c05d85af0a1e1cf41b8835b001a02d4072405788da0054014802520da175c39c80dd005f00a45a78319040d00a6012808720da056400a80290afe156c05d84a105a20094043906d005215fc2ad80bb005e0fe4057402f804a41b4200846d002e047c0148563044a009c29a83ed10261fe4043857f0ab602ec21a8515005e12bc1cf89248053012c0ac8149008207b40144041804a021c836888d0e72161425f4029809605640a4802504f60424014861d04de09f40cb82c50c8500a65a782ff05fa012c0ac8149004a021c836827b002e161401480ab054a09f426b8b9f017610d42dc81ce805300941bf800d0a910096012836d00522d3c17f82068053005c01485af0a1e010401283430b5616b41b68371045a18a43224041804a00a42d7850f068616ac2ec8056805300940ac804b008217842be857f111a0d6c0148057801a0564025801516ca1d72014c0150096056400b802506da0dc4116804101be17842ef83bb06de11b408f805705a600a41f281f724fd015e2f0875d00b6119a020c3bb002e00941b68371045a01f417f850f06a607b4020866518a901061b7836d002e11b4152807e804b005c02b803f08da047c0ac804b002a00340e6806d02da05e4012837906ee0c6c8f5804103ee2d3c39c920f0a6a02ec1608565044a009c11a805d088a0fbc40a9013012a02dc040848717861832012c015001a005c02b846d023e05640258083178200941bf812705c20a6c116815f03da483c27085e70a4e1d743148610804b11b400b811f001a020c5e0806d02f2015c8c88159002a0a94055844b00ea09dc04c81a10049026600a81cd001a02641f2860c813311f4321407d88da01f2041c06d02f20054006805702b2012c44688750e72483c09380bb015601d41398277018d01f62b2820680db0054006846d002e047c02b919102b2012c287814905d60c6c18085350ac61c042a7855b044a009c03687390176020c965406d809605640a4850f06360c042a7846d00da049c16a829b02be07b408a406d80ae11b400b811f0a1e0c6c1808225046a012c0ac81490ac6009c2ad854f0dce14d41758015039a003415288e10156112c03a8275017613d42148ebf0132348c19b8eb680af012c02b832102ea084c055806d0441015e446805709ba1ce443a815900962abc0ba812706360c040a485e302fa01d40d480ba80af05d403e401782b2012c058909d0162005400b85af0b56143c02b81b5180e2f9c1784057802e16bc28785a90ab602c40ac804b04460c045818b66802f14d416580b100520b4c003846d002a03348368227044602b42a7857d02be22345f682df0546079402b817511ba0bac5f391e50882009c02283ef1032223c050802701d23b647708d2d002e1daa056c0cd20da02c405680cf01920b2c236856501761ce414b85e302f62372066c0b1015a033c165802908da00542bf85ef0aca03d46038230815b032416581590096005482e8081044e15fc0568434819302c40ac804b002a) (ReplayFast.packedGroup 6 0x1e143ea885f207a2b34310857304ba011a037c087081e124c0378acd10be21846588769073648c41e28309012d01be18b8215081e02c486e8091015a01ba058c317081e1e0c3fe839b015b0f1404bc575038d024618b857501cd021e10a840f073e48f43fe878310b243740328acd062e15ec07340858fca002417c404f80123b32023c4bd219620d2007c047001e00e2023c009008e0adc0f4804f001f003c333866b02e204ca007c00f026501d60ed8d32808f17fc0cd81330bf60024023406380123ad2027c5fb008f0234768403980120322016c009008100360058009807200241c9801b03ca01a4023802d001a021c0038235088a17ec031808d1dba18e4698403980120e4c00d81e500be001c0068045008e00b40438235088a42042e18679004a100403185fb019a00f417a8efb007240ba023c3930012006c0f2805f002a00b400382b7024623ac0238d97008a3ae402782370d1a00940538ee30ec202940468aef08ce11fc048404f856e00240038015003623ac6cb839303ca01a4694823501723ae4016804714723b8c0008025202a1f3c80980970882032a01cc20500c100b60048053031d003e1c98cd4801b08f4004c08d02660054016800d056e00e4004804f1b2e3b5404785c3103a200c007404f800603b2004c2b7092600240018e86807304cc00682b7092600e40c68008807304cc00a82b70b9604cc00a802d001a0adc047881d100600e45df800f009e17f40f184c91f61013e15b8667033e04ec2af8084801f009441987cd1ffe003a01cc803056e12bc268839f0802103c3468039111602b201cc88b048d00b600682b7002a36940168f1102663ae40fd82b7167645f425785350abe0d9c78e402d856e000c0998eb8801b17fc006813301890036099802d046e17fc027800d0abe15748be8025007217ec00a8d9e8073092c145819f0089003601681330bfe08dc0278039046a0adc0138445001a018c02a807522fa023c40e83eb0812020a047c7c50ed22a2414185c6810708d401384450bf634c40588edd0002029406f838903fa04da03ac5350ac20fbc012881d0ed220ca031c2b7011a00542e5400d82660adc00680d300ea003409985ff005a08dc0278039046a009c222820d01062efc0008063095e02ec1f4408381060092031c0270002170c117843900c63b6a03ac1330bfe00b411b804f007208d4013844500ea020c34680248107092c145806d008901d600685ff0266009c0168237009e0e4c036820b008a04d414584cb099e16f405a81951b3a1a344454039872613c45b28039004e110402282930516009412582f5046602d4153820500ea06c405b4075878e3364200869d0175013e1c9803f01a2013c2788b65002a023c01384411afa18e472d40398952199c2618b65219e173c563402d8bfe00b4099839301a200e4691820b0362165c0298235004e11140368135095e133c0418eb680db0e4c10584d1033e04f40d54039807202dc55487cd1ffe2a340228071033e166469385350abe01b493780268073005401c80010b32010c02284e703fd00e600a8393004a0bd410187cd1ffe00e401380530abe08240cf80748073009417a82030f9a3ffc1c981b1046a005415b80390a6a067c0228a8d01a7034c2e540d1807e06c468a402d8bfe04cc01680c5802a36440628eb7019b19e411f40c5818a009c2af917d047d0316204867d047d00b62ff80210d1a0344099806d04061f547f687690726033401f81e502ea13c400a801d004e35f472d86271fb600b422085351cc61e8406240cd81a201b410187cd1ffe1f546588133056e005406a80cd1b2a19e42e540cd82662a34022807109a22cec06640d5a38a12bc2fd8b3b1b3e2a34166804481a304cc068806d04061f347ff87d51fda32c43e787c7056e035469485fd011a356a06ac2b70726003c06a803f03be063206ac1cb050206ea007c2b71cba00546cb8a8d008a01c4333819f1daa04ec2af800e81a30adc06a80d101aa04cc2ff802481a3357474d8133002a034401240d5800e08f4012406d85ea0354036802481ab0bd400382b70bfe357474d801501a3072c0fc8dd8819f3b1c69283371d9903362fd8edc81930adc063c0171e0502f615b8e1c817700540df40b7802a33f205ac0151b2902c677d80e10b9502be2bb8024815b365c2078ee281571c6476840a18c423bca012c079056e0092018c01d00610166077805881330adc0f54095838204ca043c007004d01f63b183ec80f302f477c4075951a0112030c10b1799009605e8ef91dd20e4c0c2866b0049017674980071dc100f63888215203a0912019c7c310be068c0d38621038a0a2c324915d0089007e15b807b1d9500260a982b71cb9000600480e900c2007c02e8001072200a2000c00100ba3b1400a8d93003e0eb40048027081200cc01580448067017400f816f0185007e02e807500da012c02e8075000201b476280790066007c1f88045001212d46288673004e10245e28537007a3ad203cc05d00ea00040368ec5003e0fc40228009096a2f7c6c98673008e10241f48441003604e40654061834a04ca004c0790012069403040098d1a002403c805d034a3b2a004c079034a0eb402e800880f301740998061075a01e4004c009072215742d0825080f304cc02e868d1d95018602e801f00ea))) (q (ReplayFast.packedGroup 6 0x432480a08027001400d8ebd040a085440381b51de60a7400081428013001475e85fb1dee3b2c0018ed907220674022800902a6006c12f802505ea004c1009231040a093c7794013800a006c1c887cf0faa1ddc6588263046a01a46968053078e2b245fc8ef3038a02740654009800a3af402a820d05161324153807905d60022008c00316f603a40068eb500223964106800f0bf63b4400980270722014c0ce820b008a349425a802b078e1e7c200840f038a0fec04e8ecc8027003475a800f0bf63b440088e5908121b3c01587c3008a449436b8169038a46747664011801a015400785fb0006006c5bd80e91da23ad4008802708121b3c01587d5008a0a8c53a88070cc6331c102830b254e07fc11b81b68023014c12f8291008a00ac200840f07fa3b342a6856e801b012c002801500fd0026000856c8007000c004806b001a0f4c007ceb9002e00140e8400d8012005400880090006004c0028003002a0024035800d00860f7c8b0808909b608bc2fd801d071a0084014800f0b4202aa007c0450516010c012800f04963672014c3ad071a093475f85a1001d0086004806b00063ad40018015001201ac00680430112136c1ef9161045e0eb400e838d00523b34007c045004a1cbc3888b3107620ecc5a08a5d168d0036017800d001201ac00a800307be45840228013051600b40078d92802701ac010838d01a1003e001800900d60f7c8b080450fb210740138401005e184c145820d002608d4222800f1d4d00be004806b00060f7c8b0804500d61f6420e8027011212bc20083df002608d422283eb1026214c086867e801b0784004c005003a0024475811e801300740068009005e0304039402f84c600fa004c881000a000c1c6802f005a002403c80298052005a016c0031d6900260178017005e00240018d250006009c29f802d003a000c1c681e5046a02e422281d51772003e11b8003001e3b32017c0e9001100b600a8003114500360048003001a03a4025400d8012000c960888100060024006851f004e00b41198234805b000c1c685a10152011401284c90a7e083400180171a4a111415a87311d9a08dc007c0df014a00c2006c003001a147c013400d8006003469885fb110234a2006c009001a17ec44080e9002d0036001801d071a00340f28234801b0f9c00a8003072a022c05c88811dce020c222823708e62aa2004c005000600546cd800d001e054c00280031d96048c02c8009071a1684016840117da448444583db1de60fe420580c1004d00b6002802505ea011401e8ef30242018410f8027040a0b6c3d0400d802a0074001800d07a22edc07b9161026e136c339811a801f005400280031b3600241c685a10152009402284c91d9500360028250801300140018ebc800b01d400480870092003c0278049000a009c0ab8049005a011a002c09300da00bc0248015059a0114002855d0049001600680350fea0012017c06f005b0124016400d8092003401f8007005a001c01c8049000e003c0278009000e012402f8045001a08d400782b7072602147628ec7009a009c08e80cf1026216c1b9802f040a02ba01ac04900c5003601a85ff001a0adc0048f02801b003401ac049001e013c01a808d0cf2019201ac049011a014438a8035006e02440248d7d00e201140538040806f01440248035056e39740138093006d02462e18024806b023402480350526009201ac04900e2011415b87f5006a005a046c71500120212028c0090092003c76680510e2a0044042c0490109014602880878092030c06440518cf2012404380270482003c38a86ab0a8a10fc24484870aa22c6422e8051013e117c05940878e2a012400782b7010e3b8c6978d9d1db60f1c7f985fb0a6a45f477d408780921c54042cec5000b01246c98005019100e601c80090092030a01cc049007101d602485ff007101be02482b7177a3b72036c049001e0adc5438ee280cb012415b824c80930234099805f03ba076c346904500ca01240368009001e0adc7ac8db51e06350c7aa8f53017a3d04207871120ae1e1c566406580920194036800905dd01b659a813280cb002414683950bf6003c7b780051e95012604a80f50265011e0048ec4800b011c002806f0972019481e80492461019610a840f0faa1f343c2885b21ba0194566862118fe1c4c8984049808e0854002840f066601243c187850ffa217c1cd8acd0c420f0c388871304ba01b43284049866608dc002806f097217ec2ff8047042a103c86e806504b60c2405f87a30f521f6c5b6824318fe415c310885f00121d9c03a8bb11da2024c02440759a8a024c6a6406f810e011a036c08510c9011e02385350bf601b403780750126024203ac0091e0901be0998ff3078e002403a406d8bfe018a023c047095617ec0364047881e011c2fd867d00d9011e2fd84cb008e01b60048f0c808f002478280530d7d00160238097000a0fd47964005808e103c03684af073e1ff440b809700de0e4c86b82650009025e268806c8123157c797406d881e01b41cd80470ffa205c04891710a6a3fcc8b8800f177e157c04d853280db011c1c9806d012e199c595409790be3fb4048c06f09560f3a037c5350abe3f6c796406d808e01b40048f0a80db0f041e3840f17aa01b454f4047881e124c10a808700de18ec03283c50786) (q (ReplayFast.packedGroup 4 0x3c008803b01d201ec6af8fbd03961bba008c00b000e03a40d9400f800a003400180090016001c000801501d201ec6ed4009800a00041d6800907ce115c07480188013000c00380090002070c00780e90bfa0eb400c82ed1e19003e00780151b41003e001800702820002001c00300ce0002001c003001b19cc000400380020024001800d00b6004411a819b004e007c0788409041a003c83c4011841a0044013840918ba171c1758057171a054429a807c8023015422c808080070034008801b0002004c00181130469004e002800100b6085a001c0010012008c013840900aa000c1b0801301d2003c83c9057040a028c766400f88121e0c7fe87fd1026003a009c0b90812004c646907907823ff44098bd88023396400280e902a5003e1cf84971fb50026001800f00123b12007c0030012002c78040098006000407480051db23c54003800b00f60262000c009000217fc07480c68013001400085fd0bfe000c7a8805d1f4e002400a8dd0801300147bd8f1f000a00ec7d48007041a0bd4125808f226e0a1c2e48861038a331c36b919d0e1e2b347d14001800a000c00785fb001a004475e8ed91d963bdc004802708121b3c3e1800102a608345469125006601140e280771de50006002885f0faa3af4009820103fe0bd411b807908ee) (ReplayFast.packedGroup 0 0xa000411e811e800300140008003000e0024005800d00b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37711 : (runProg 6 (evenMask 217) (s37711,get4 s37711 0) p37711).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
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
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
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
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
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
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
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
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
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
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h67 h74 h75 h77 h85 h89 h114 h116 h117 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s37711 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3639,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4622,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1924,Z6081,Z1924,Z1924⟩,⟨(R u116 Z2671 116),(R Z7095 u85 85),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z295,Z3859,Z295,Z295⟩,⟨(R u9 Z1257 9),Z4900,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u112 Z2064 112),(R Z6464 u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7519 u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4114,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5423,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u75 Z2233 75),(R Z6720 u89 89),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3147,(R (R Z7633 u85 85) u89 89),Z3147,Z3147⟩⟩,⟨⟨(R u75 Z767 75),Z4342,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1653 96),Z5723,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2377 112),(R Z6948 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3373,Z7740,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z141,Z3675,Z141,Z141⟩,⟨Z1137,Z4690,Z1137,Z1137⟩,⟨Z1958,Z6352,Z1958,Z1958⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7121 u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z334,Z3880,Z334,Z334⟩,⟨(R u74 Z1352 74),Z4926,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2115,(R Z6501 u89 89),Z2115,Z2115⟩,⟨Z3006,Z7544,Z3006,Z3006⟩⟩,⟨⟨(R Z590 u11 11),Z4166,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1556 96),Z5453,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2273 112),Z6804,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3190,(R Z7655 u85 85),Z3190,Z3190⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4414,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1749,Z5845,Z1749,Z1749⟩,⟨(R u48 Z2408 48),(R (R Z6971 u85 85) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3439,Z7775,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3721,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1165,Z4734,Z1165,Z1165⟩,⟨Z1977,Z6396,Z1977,Z1977⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),Z7145,(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨Z360,Z4002,Z360,Z360⟩,⟨(R u32 Z1414 32),Z5057,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2164,Z6560,Z2164,Z2164⟩,⟨Z3044,(R Z7575 u85 85),Z3044,Z3044⟩⟩,⟨⟨(R u77 Z658 77),Z4218,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u96 Z1599 96),Z5486,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2318 u13 13),(R Z6829 u89 89),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R Z3236 u55 55),(R Z7688 u89 89),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4498,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1818,Z5934,Z1818,Z1818⟩,⟨(R u48 Z2458 48),(R Z6991 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3493,Z7811,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3817,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1215 32),Z4801,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2021,Z6420,Z2021,Z2021⟩,⟨(R u116 Z2885 116),Z7494,(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z401,Z4056,Z401,Z401⟩,⟨(R u96 Z1452 96),Z5189,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2183,Z6624,Z2183,Z2183⟩,⟨(R u116 Z3093 116),Z7598,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u77 Z706 77),Z4286,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u32 Z1636 32),Z5649,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u77 Z2340 77),Z6864,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7710 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u116 Z1022 116),Z4562,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 Z1863 116),Z6020,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2478 112),Z7014,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3651,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1098,Z4644,Z1098,Z1098⟩,⟨Z1931,Z6114,Z1931,Z1931⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z7100,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩⟩,⟨⟨Z299,Z3863,Z299,Z299⟩,⟨Z1312,Z4906,Z1312,Z1312⟩,⟨(R u112 Z2071 112),(R Z6476 u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2984,Z7523,Z2984,Z2984⟩⟩,⟨⟨(R u75 Z544 75),Z4126,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1522 32),Z5434,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2242,Z6726,Z2242,Z2242⟩,⟨(R Z3155 u117 117),(R (R Z7638 u85 85) u89 89),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4358,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1657 96),Z5800,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2387 112),Z6952,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3382,Z7749,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z161,Z3684,Z161,Z161⟩,⟨Z1141,Z4706,Z1141,Z1141⟩,⟨Z1963,(R Z6358 u89 89),Z1963,Z1963⟩,⟨Z2776,(R Z7127 u89 89),Z2776,Z2776⟩⟩,⟨⟨Z341,Z3884,Z341,Z341⟩,⟨Z1362,Z4953,Z1362,Z1362⟩,⟨(R Z2133 u73 73),(R Z6506 u89 89),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3018,Z7550,Z3018,Z3018⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4176,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1560 96),Z5467,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2280 112),Z6809,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3194,(R Z7660 u85 85),Z3194,Z3194⟩⟩,⟨⟨Z920,Z4434,Z920,Z920⟩,⟨(R Z1762 u114 114),Z5861,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u112 Z2428 112),(R Z6975 u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3455,Z7781,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3741,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u119 Z1184 119),Z4751,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R Z2001 u55 55),(R Z6403 u85 85),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2840,Z7155,Z2840,Z2840⟩⟩,⟨⟨Z378,Z4018,Z378,Z378⟩,⟨(R u32 Z1424 32),Z5065,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2168,Z6569,Z2168,Z2168⟩,⟨(R Z3050 u115 115),(R Z7580 u89 89),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z4234,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨(R u96 Z1603 96),Z5499,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u77 Z2328 77),(R Z6834 u89 89),(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3253,(R Z7694 u89 89),Z3253,Z3253⟩⟩,⟨⟨Z991,Z4512,Z991,Z991⟩,⟨Z1831,Z5974,Z1831,Z1831⟩,⟨(R u48 Z2462 48),Z6998,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3510,Z7825,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z276,Z3828,Z276,Z276⟩,⟨(R u32 Z1221 32),Z4805,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2030,Z6424,Z2030,Z2030⟩,⟨(R u113 Z2930 113),(R Z7503 u85 85),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z4066,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨Z1463,Z5209,Z1463,Z1463⟩,⟨Z2210,Z6644,Z2210,Z2210⟩,⟨Z3108,Z7604,Z3108,Z3108⟩⟩,⟨⟨(R u74 Z716 74),Z4302,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u32 Z1640 32),Z5661,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2349 48),Z6881,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3328,(R Z7716 u89 89),Z3328,Z3328⟩⟩,⟨⟨Z1027,Z4582,Z1027,Z1027⟩,⟨Z1873,Z6032,Z1873,Z1873⟩,⟨(R u112 Z2482 112),Z7021,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3660,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1103,Z4662,Z1103,Z1103⟩,⟨Z1948,(R Z6126 u89 89),Z1948,Z1948⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z7109 u85 85),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z310,Z3871,Z310,Z310⟩,⟨Z1329,Z4912,Z1329,Z1329⟩,⟨Z2079,(R Z6488 u85 85),Z2079,Z2079⟩,⟨(R Z2993 u114 114),Z7531,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4142,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1532 32),Z5438,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2249 48),Z6745,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3163,(R Z7643 u85 85),Z3163,Z3163⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4378,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5811,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2399,(R Z6959 u85 85),Z2399,Z2399⟩,⟨Z3394,Z7760,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3708,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1145 u85 85),Z4718,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1969,Z6368,Z1969,Z1969⟩,⟨(R (R Z2783 u114 114) u117 117),Z7135,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨(R Z348 u67 67),Z3976,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1395,Z4960,Z1395,Z1395⟩,⟨Z2138,(R Z6524 u89 89),Z2138,Z2138⟩,⟨Z3028,Z7564,Z3028,Z3028⟩⟩,⟨⟨(R u74 Z605 74),Z4190,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1573 32),Z5471,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2287 112),Z6816,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3206,(R Z7668 u85 85),Z3206,Z3206⟩⟩,⟨⟨(R Z932 u114 114),Z4450,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨(R u51 Z1771 51),Z5866,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2432 112),(R Z6981 u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3462,Z7794,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3760,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u119 Z1194 119),Z4767,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u119 Z2009 119),(R Z6407 u89 89),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R (R Z2865 u52 52) u55 55),Z7166,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z383,Z4034,Z383,Z383⟩,⟨(R u32 Z1431 32),Z5089,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2172 74),Z6574,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3075,(R Z7586 u89 89),Z3075,Z3075⟩⟩,⟨⟨Z671,Z4250,Z671,Z671⟩,⟨(R u96 Z1607 96),Z5506,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2332,Z6841,Z2332,Z2332⟩,⟨Z3264,(R Z7698 u89 89),Z3264,Z3264⟩⟩,⟨⟨Z1003,Z4526,Z1003,Z1003⟩,⟨(R u116 Z1847 116),(R Z5982 u85 85),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u48 Z2469 48),Z7002,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3521,Z7832,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z283,Z3842,Z283,Z283⟩,⟨(R u96 Z1236 96),Z4810,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2039 48),(R (R Z6449 u85 85) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2946,(R Z7509 u85 85),Z2946,Z2946⟩⟩,⟨⟨(R u74 Z499 74),Z4080,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1479,Z5309,Z1479,Z1479⟩,⟨Z2218,Z6680,Z2218,Z2218⟩,⟨(R (R Z3130 u53 53) u57 57),Z7610,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z4318,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨(R u96 Z1645 96),Z5678,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2359 48),(R Z6890 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3337,(R Z7726 u89 89),Z3337,Z3337⟩⟩,⟨⟨(R u116 Z1031 116),Z4594,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1899,(R Z6055 u85 85),Z1899,Z1899⟩,⟨(R u112 Z2487 112),Z7034,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3666,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,Z4678,Z1114,Z1114⟩,⟨Z1954,Z6144,Z1954,Z1954⟩,⟨Z2750,(R Z7116 u85 85),Z2750,Z2750⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3876,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1348,Z4919,Z1348,Z1348⟩,⟨(R u9 Z2096 9),(R Z6496 u89 89),(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R Z2998 u114 114),Z7537,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4154,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1546 96),Z5442,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2259 48),(R Z6795 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3181,(R Z7649 u85 85),Z3181,Z3181⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4394,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5815,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2404 48),Z6963,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3433,Z7768,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z184,Z3715,Z184,Z184⟩,⟨Z1151,Z4728,Z1151,Z1151⟩,⟨Z1973,Z6376,Z1973,Z1973⟩,⟨(R u119 Z2822 119),Z7140,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z354,Z3990,Z354,Z354⟩,⟨(R u75 Z1405 75),Z5028,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2153,Z6536,Z2153,Z2153⟩,⟨Z3035,(R Z7569 u85 85),Z3035,Z3035⟩⟩,⟨⟨(R u77 Z648 77),Z4206,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u32 Z1578 32),Z5478,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2303,(R Z6824 u85 85),Z2303,Z2303⟩,⟨Z3211,(R Z7679 u85 85),Z3211,Z3211⟩⟩,⟨⟨(R u51 Z943 51),Z4466,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R Z1812 u115 115),Z5871,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2436 112),(R Z6985 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3467,Z7800,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z262,Z3764,Z262,Z262⟩,⟨(R u32 Z1206 32),Z4785,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2016,Z6414,Z2016,Z2016⟩,⟨(R u119 Z2870 119),(R Z7490 u89 89),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z392,Z4046,Z392,Z392⟩,⟨(R u96 Z1445 96),Z5158,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2179,Z6592,Z2179,Z2179⟩,⟨Z3081,Z7590,Z3081,Z3081⟩⟩,⟨⟨(R u77 (R u74 Z702 74) 77),Z4266,(R u77 (R u74 Z702 74) 77),(R u77 (R u74 Z702 74) 77)⟩,⟨(R u32 Z1630 32),Z5597,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u77 Z2336 77),Z6853,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7704 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1017,Z4546,Z1017,Z1017⟩,⟨(R u116 Z1854 116),Z5992,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2474 112),Z7008,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3528⟩⟩,⟨⟨⟨Z289,Z3853,Z289,Z289⟩,⟨(R u96 Z1244 96),Z4836,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2048 48),(R Z6456 u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2965,(R Z7513 u89 89),Z2965,Z2965⟩⟩,⟨⟨(R u74 Z503 74),Z4098,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R Z1489 u13 13),Z5362,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u75 Z2228 75),Z6712,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3135,Z7617,Z3135,Z3135⟩⟩,⟨⟨(R u77 (R u75 Z763 75) 77),Z4330,(R u77 (R u75 Z763 75) 77),(R u77 (R u75 Z763 75) 77)⟩,⟨(R u96 Z1649 96),Z5704,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2363 48),Z6896,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3353,Z7733,Z3353,Z3353⟩⟩,⟨⟨Z1044,Z4610,Z1044,Z1044⟩,⟨Z1919,Z6062,Z1919,Z1919⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),Z7086,(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4626,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1925,Z6084,Z1925,Z1925⟩,⟨(R u116 Z2672 116),(R Z7096 u89 89),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z296,Z3860,Z296,Z296⟩,⟨(R u9 Z1260 9),Z4902,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u112 Z2065 112),(R Z6465 u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2973,(R Z7520 u89 89),Z2973,Z2973⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4118,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1519,Z5431,Z1519,Z1519⟩,⟨(R u75 Z2234 75),Z6721,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3150,(R (R Z7634 u85 85) u89 89),Z3150,Z3150⟩⟩,⟨⟨(R u75 Z769 75),Z4346,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R u96 Z1654 96),Z5749,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2378 112),Z6949,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3375,Z7741,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z158,Z3680,Z158,Z158⟩,⟨Z1138,Z4694,Z1138,Z1138⟩,⟨Z1959,(R Z6353 u85 85),Z1959,Z1959⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7123 u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z335,Z3881,Z335,Z335⟩,⟨(R u74 Z1353 74),Z4927,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2121,(R Z6502 u89 89),Z2121,Z2121⟩,⟨(R u51 Z3007 51),Z7545,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R Z591 u10 10),Z4168,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1557 96),Z5454,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2274 112),(R Z6806 u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3191,(R Z7657 u85 85),Z3191,Z3191⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4418,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1751,Z5849,Z1751,Z1751⟩,⟨(R u48 Z2409 48),(R Z6972 u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3451,Z7777,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3733,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R Z1173 u55 55),Z4736,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1981,Z6398,Z1981,Z1981⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z7147,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨Z365,Z4006,Z365,Z365⟩,⟨(R u32 Z1418 32),Z5058,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2165,Z6561,Z2165,Z2165⟩,⟨(R Z3046 u115 115),(R Z7576 u85 85),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u77 Z659 77),Z4222,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u96 Z1600 96),Z5491,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2319 u13 13),(R Z6830 u89 89),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R u119 Z3248 119),(R Z7689 u89 89),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4502,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1819,Z5942,Z1819,Z1819⟩,⟨(R u48 Z2459 48),Z6993,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3495,Z7815,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3823,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1216 32),Z4802,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u119 Z2022 119),Z6421,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u113 Z2921 113),Z7496,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z403,Z4058,Z403,Z403⟩,⟨(R u96 Z1456 96),Z5191,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2189,Z6628,Z2189,Z2189⟩,⟨Z3094,Z7600,Z3094,Z3094⟩⟩,⟨⟨(R u77 Z707 77),Z4290,(R u77 Z707 77),(R u77 Z707 77)⟩,⟨(R u32 Z1637 32),Z5651,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u77 Z2341 77),Z6866,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3318,(R Z7711 u89 89),Z3318,Z3318⟩⟩,⟨⟨Z1023,Z4566,Z1023,Z1023⟩,⟨(R u116 Z1864 116),Z6024,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2479 112),Z7017,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z3654,(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨Z1100,Z4646,Z1100,Z1100⟩,⟨Z1934,Z6116,Z1934,Z1934⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),Z7104,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩⟩,⟨⟨Z300,Z3866,Z300,Z300⟩,⟨Z1316,Z4907,Z1316,Z1316⟩,⟨(R u112 Z2073 112),(R Z6481 u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2985,Z7524,Z2985,Z2985⟩⟩,⟨⟨(R u75 Z545 75),Z4130,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1523 32),Z5435,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2243 48),Z6729,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3156 u117 117),(R (R Z7640 u85 85) u89 89),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4362,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1658 96),Z5801,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2388 112),Z6954,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3384,Z7751,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3688,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R Z1142 u85 85),Z4710,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1966,(R Z6360 u89 89),Z1966,Z1966⟩,⟨Z2780,Z7128,Z2780,Z2780⟩⟩,⟨⟨Z342,Z3885,Z342,Z342⟩,⟨Z1371,Z4956,Z1371,Z1371⟩,⟨(R Z2134 u73 73),(R Z6508 u89 89),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R u51 Z3019 51),Z7551,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨(R u75 Z599 75),Z4178,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u96 Z1561 96),Z5468,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2281 112),Z6810,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3201,(R Z7662 u85 85),Z3201,Z3201⟩⟩,⟨⟨Z921,Z4438,Z921,Z921⟩,⟨(R Z1763 u114 114),Z5862,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u112 Z2429 112),(R Z6977 u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3456,Z7788,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z3756,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨Z1191,Z4752,Z1191,Z1191⟩,⟨(R Z2002 u55 55),(R Z6404 u85 85),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R (R Z2861 u52 52) u55 55),Z7156,(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩⟩,⟨⟨Z379,Z4022,Z379,Z379⟩,⟨(R u32 Z1425 32),Z5067,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2169 74),Z6570,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R Z3051 u115 115),(R Z7581 u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z4238,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u96 Z1604 96),Z5501,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2329,(R Z6836 u89 89),Z2329,Z2329⟩,⟨(R u119 Z3254 119),(R Z7695 u89 89),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z992,Z4514,Z992,Z992⟩,⟨Z1833,Z5978,Z1833,Z1833⟩,⟨(R u48 Z2465 48),Z6999,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3514,Z7826,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z277,Z3829,Z277,Z277⟩,⟨(R u96 Z1229 96),Z4807,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2032 48),Z6432,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2933 113),(R Z7504 u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u74 Z496 74),Z4068,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1466,Z5213,Z1466,Z1466⟩,⟨(R Z2212 u11 11),Z6645,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3109,Z7605,Z3109,Z3109⟩⟩,⟨⟨Z717,Z4306,Z717,Z717⟩,⟨(R u32 Z1642 32),Z5662,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2350 48),Z6883,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3331,(R Z7717 u89 89),Z3331,Z3331⟩⟩,⟨⟨(R u116 Z1028 116),Z4584,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6045,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2483 112),Z7028,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3661,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1104,Z4666,Z1104,Z1104⟩,⟨Z1950,(R Z6127 u89 89),Z1950,Z1950⟩,⟨Z2734,(R Z7110 u85 85),Z2734,Z2734⟩⟩,⟨⟨Z320,Z3873,Z320,Z320⟩,⟨(R Z1330 u10 10),Z4913,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2083,(R Z6489 u85 85),Z2083,Z2083⟩,⟨(R Z2994 u114 114),Z7532,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4146,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1533 32),Z5439,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2253 48),Z6747,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3176,(R Z7644 u85 85),Z3176,Z3176⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4382,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5812,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2401,(R Z6960 u89 89),Z2401,Z2401⟩,⟨Z3395,Z7761,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z178,Z3710,Z178,Z178⟩,⟨(R Z1146 u85 85),Z4720,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1970,Z6370,Z1970,Z1970⟩,⟨(R (R Z2785 u114 114) u117 117),Z7136,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨(R Z349 u67 67),Z3978,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u75 Z1396 75),Z4961,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2141,(R Z6526 u89 89),Z2141,Z2141⟩,⟨Z3029,Z7566,Z3029,Z3029⟩⟩,⟨⟨(R u74 Z606 74),Z4194,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1574 32),Z5473,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2292,(R (R Z6818 u85 85) u89 89),Z2292,Z2292⟩,⟨Z3207,(R Z7670 u85 85),Z3207,Z3207⟩⟩,⟨⟨(R Z933 u114 114),Z4454,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨(R u51 Z1773 51),Z5867,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2433 112),(R Z6982 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3463,Z7795,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z3761,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨(R Z1195 u85 85),Z4768,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u119 Z2013 119),Z6410,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R Z2866 u52 52),Z7170,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z386,Z4038,Z386,Z386⟩,⟨(R u32 Z1432 32),Z5092,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2176,Z6575,Z2176,Z2176⟩,⟨(R Z3077 u52 52),(R Z7587 u89 89),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z4254,(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,⟨(R u96 Z1608 96),Z5507,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2333,Z6847,Z2333,Z2333⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7700 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z1014 u52 52),Z4530,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1848,(R Z5985 u89 89),Z1848,Z1848⟩,⟨(R u48 Z2471 48),Z7004,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3522,Z7847,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z286,Z3847,Z286,Z286⟩,⟨(R u96 Z1238 96),Z4811,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2041 48),(R (R Z6450 u85 85) u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2958,(R Z7510 u85 85),Z2958,Z2958⟩⟩,⟨⟨(R u74 Z500 74),Z4082,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1481,Z5311,Z1481,Z1481⟩,⟨(R u75 Z2219 75),Z6684,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7613,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z749 u11 11),Z4320,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1646 96),Z5679,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2360 48),Z6891,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3339,(R Z7730 u89 89),Z3339,Z3339⟩⟩,⟨⟨(R u116 Z1034 116),Z4598,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1901,(R Z6056 u85 85),Z1901,Z1901⟩,⟨(R u113 Z2518 113),Z7036,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3668,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1121,Z4682,Z1121,Z1121⟩,⟨Z1955,Z6152,Z1955,Z1955⟩,⟨Z2754,(R Z7118 u89 89),Z2754,Z2754⟩⟩,⟨⟨Z328,Z3877,Z328,Z328⟩,⟨(R u74 Z1349 74),Z4922,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z6497 u89 89),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z2999,Z7538,Z2999,Z2999⟩⟩,⟨⟨Z565,Z4158,Z565,Z565⟩,⟨(R u96 Z1547 96),Z5450,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2260 48),Z6797,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3182,(R Z7650 u85 85),Z3182,Z3182⟩⟩,⟨⟨Z883,Z4398,Z883,Z883⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5816,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2405 48),Z6964,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3434,Z7769,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z185,Z3716,Z185,Z185⟩,⟨Z1159,Z4730,Z1159,Z1159⟩,⟨Z1974,Z6381,Z1974,Z1974⟩,⟨(R u119 Z2823 119),Z7142,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z356,Z3994,Z356,Z356⟩,⟨(R u75 Z1406 75),Z5053,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R Z2158 u10 10),Z6542,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3037,(R Z7570 u85 85),Z3037,Z3037⟩⟩,⟨⟨(R u77 Z652 77),Z4210,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u32 Z1579 32),Z5479,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2306,(R Z6826 u85 85),Z2306,Z2306⟩,⟨(R Z3233 u55 55),(R Z7681 u85 85),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4478,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5872,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2437 112),(R Z6987 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3488,Z7801,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z263,Z3810,Z263,Z263⟩,⟨(R u32 Z1209 32),Z4794,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u119 Z2017 119),Z6415,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 (R u116 Z2872 116) 119),Z7491,(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z395,Z4050,Z395,Z395⟩,⟨(R u96 Z1446 96),Z5163,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u74 Z2180 74),Z6595,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u116 Z3086 116),Z7592,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R u77 (R u74 Z703 74) 77),Z4274,(R u77 (R u74 Z703 74) 77),(R u77 (R u74 Z703 74) 77)⟩,⟨(R u32 Z1631 32),Z5606,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u77 Z2337 77),Z6854,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7705 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1018,Z4550,Z1018,Z1018⟩,⟨(R u116 Z1856 116),Z5998,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u112 Z2475 112),Z7009,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3536⟩⟩,⟨⟨⟨Z292,Z3854,Z292,Z292⟩,⟨(R u96 Z1245 96),Z4848,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2050 48),(R Z6457 u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7514 u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z504 74),Z4102,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1490 u13 13),Z5414,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨Z2229,Z6713,Z2229,Z2229⟩,⟨Z3137,Z7625,Z3137,Z3137⟩⟩,⟨⟨(R u77 Z764 77),Z4334,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u96 Z1650 96),Z5706,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2364 48),Z6899,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3357,Z7734,Z3357,Z3357⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z4614,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R Z1920 u117 117),Z6063,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7088,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,Z4634,Z1095,Z1095⟩,⟨Z1929,Z6092,Z1929,Z1929⟩,⟨(R u116 Z2673 116),Z7097,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z297,Z3861,Z297,Z297⟩,⟨(R (R Z1276 u17 17) u57 57),Z4903,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R u112 Z2067 112),(R Z6467 u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2978,(R Z7521 u89 89),Z2978,Z2978⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4122,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u32 Z1520 32),Z5432,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u75 Z2235 75),Z6722,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R Z3152 u117 117),(R (R Z7635 u85 85) u89 89),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z777,Z4350,Z777,Z777⟩,⟨(R u96 Z1655 96),Z5751,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2385 112),Z6950,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3378,Z7745,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z159,Z3682,Z159,Z159⟩,⟨Z1139,Z4698,Z1139,Z1139⟩,⟨Z1960,(R Z6354 u85 85),Z1960,Z1960⟩,⟨Z2774,(R Z7125 u89 89),Z2774,Z2774⟩⟩,⟨⟨Z336,Z3882,Z336,Z336⟩,⟨(R Z1355 u89 89),Z4932,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2130,(R Z6503 u89 89),Z2130,Z2130⟩,⟨Z3009,Z7547,Z3009,Z3009⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z4170,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u96 Z1558 96),Z5459,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2275 112),(R Z6807 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3192,(R Z7658 u85 85),Z3192,Z3192⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4426,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1759 u114 114),Z5852,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2410 48),(R Z6973 u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3452,Z7779,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3735,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1180,Z4737,Z1180,Z1180⟩,⟨Z1990,Z6400,Z1990,Z1990⟩,⟨(R u119 (R Z2838 u115 115) 119),Z7150,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z374,Z4010,Z374,Z374⟩,⟨(R u32 Z1419 32),Z5059,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2166 74),Z6564,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z3047 u115 115),(R Z7578 u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u77 Z660 77),Z4226,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1601 96),Z5492,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2326,(R Z6831 u89 89),Z2326,Z2326⟩,⟨(R u119 Z3251 119),(R Z7690 u89 89),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z989,Z4506,Z989,Z989⟩,⟨Z1820,Z5956,Z1820,Z1820⟩,⟨(R u48 Z2460 48),Z6994,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3496,Z7817,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3826,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1218 32),Z4803,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u119 Z2023 119),Z6422,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u113 Z2924 113),Z7499,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z404,Z4062,Z404,Z404⟩,⟨(R u96 Z1457 96),Z5192,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2203,Z6636,Z2203,Z2203⟩,⟨Z3101,Z7602,Z3101,Z3101⟩⟩,⟨⟨(R u74 Z714 74),Z4294,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1638 32),Z5652,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2342,Z6867,Z2342,Z2342⟩,⟨Z3322,(R Z7713 u89 89),Z3322,Z3322⟩⟩,⟨⟨(R u116 Z1024 116),Z4574,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1866,Z6029,Z1866,Z1866⟩,⟨(R u112 Z2480 112),Z7019,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3656,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1101,Z4650,Z1101,Z1101⟩,⟨Z1937,(R Z6124 u85 85),Z1937,Z1937⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),Z7105,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩⟩,⟨⟨Z308,Z3868,Z308,Z308⟩,⟨Z1322,Z4910,Z1322,Z1322⟩,⟨(R u112 Z2074 112),(R Z6484 u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2988,Z7526,Z2988,Z2988⟩⟩,⟨⟨(R u75 Z548 75),Z4134,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1530 32),Z5436,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2247 48),(R Z6737 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3157 u117 117),(R (R Z7641 u85 85) u89 89),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4366,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5807,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2389 112),Z6957,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3388,Z7752,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3697,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R Z1143 u85 85),Z4714,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1967,Z6364,Z1967,Z1967⟩,⟨(R (R Z2781 u114 114) u117 117),Z7130,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z346,Z3886,Z346,Z346⟩,⟨Z1375,Z4957,Z1375,Z1375⟩,⟨(R Z2135 u73 73),(R Z6514 u89 89),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R Z3022 u57 57),Z7559,(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨(R u75 Z600 75),Z4182,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨Z1570,Z5469,Z1570,Z1570⟩,⟨(R u112 Z2285 112),Z6811,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3202,(R Z7664 u85 85),Z3202,Z3202⟩⟩,⟨⟨Z923,Z4442,Z923,Z923⟩,⟨Z1765,Z5864,Z1765,Z1765⟩,⟨(R u112 Z2430 112),(R Z6979 u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3458,Z7789,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3758,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u119 Z1192 119),Z4758,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2004,(R Z6405 u89 89),Z2004,Z2004⟩,⟨(R (R Z2862 u52 52) u55 55),Z7157,(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨Z380,Z4026,Z380,Z380⟩,⟨(R u32 Z1426 32),Z5069,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2170,Z6572,Z2170,Z2170⟩,⟨Z3052,(R Z7583 u89 89),Z3052,Z3052⟩⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z4242,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨(R u96 Z1605 96),Z5503,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u77 Z2330 77),(R Z6837 u89 89),(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨(R u119 Z3255 119),(R Z7696 u89 89),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z995,Z4518,Z995,Z995⟩,⟨(R Z1843 u52 52),Z5980,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u48 Z2466 48),Z7000,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3517,Z7830,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z281,Z3830,Z281,Z281⟩,⟨(R u96 Z1232 96),Z4808,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2035 48),Z6440,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2936 113),(R Z7505 u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u74 Z497 74),Z4070,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1471,Z5214,Z1471,Z1471⟩,⟨(R Z2214 u11 11),Z6647,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3115,Z7607,Z3115,Z3115⟩⟩,⟨⟨Z724,Z4310,Z724,Z724⟩,⟨(R u96 Z1643 96),Z5671,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2351 48),Z6887,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3333,(R Z7724 u89 89),Z3333,Z3333⟩⟩,⟨⟨Z1029,Z4586,Z1029,Z1029⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6046,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2484 112),Z7029,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3663,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1105,Z4670,Z1105,Z1105⟩,⟨Z1951,Z6130,Z1951,Z1951⟩,⟨Z2748,(R Z7111 u85 85),Z2748,Z2748⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3874,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R Z1333 u10 10),Z4915,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2084,(R Z6492 u85 85),Z2084,Z2084⟩,⟨(R Z2996 u114 114),Z7534,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4150,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1534 32),Z5440,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2254 48),Z6793,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3179,(R Z7645 u85 85),Z3179,Z3179⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4386,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1712,Z5813,Z1712,Z1712⟩,⟨(R u48 Z2402 48),Z6961,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3397,Z7762,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z179,Z3712,Z179,Z179⟩,⟨Z1147,Z4722,Z1147,Z1147⟩,⟨Z1971,Z6372,Z1971,Z1971⟩,⟨(R Z2786 u114 114),Z7137,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R Z352 u67 67),Z3982,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u75 Z1403 75),Z4963,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2144,(R Z6528 u89 89),Z2144,Z2144⟩,⟨Z3031,(R (R Z7567 u85 85) u89 89),Z3031,Z3031⟩⟩,⟨⟨(R u77 Z646 77),Z4198,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨(R u32 Z1575 32),Z5476,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2295,(R Z6820 u85 85),Z2295,Z2295⟩,⟨Z3208,(R Z7671 u85 85),Z3208,Z3208⟩⟩,⟨⟨(R Z934 u114 114),Z4458,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5868,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2434 112),(R Z6983 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3464,Z7796,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z247,Z3762,Z247,Z247⟩,⟨Z1201,Z4769,Z1201,Z1201⟩,⟨Z2014,Z6412,Z2014,Z2014⟩,⟨(R u119 (R u116 Z2867 116) 119),Z7172,(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨Z389,Z4042,Z389,Z389⟩,⟨(R u96 Z1440 96),Z5137,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2177 74),Z6576,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R Z3078 u52 52),Z7588,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z4258,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨(R u32 Z1628 32),Z5508,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u77 Z2334 77),Z6848,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7702 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z1015 u52 52),Z4534,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 Z1850 116),(R Z5986 u89 89),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2472 112),Z7006,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3524,Z7852,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z287,Z3848,Z287,Z287⟩,⟨(R u96 Z1241 96),Z4816,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2044 48),(R (R Z6452 u85 85) u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2959,(R Z7511 u85 85),Z2959,Z2959⟩⟩,⟨⟨(R u74 Z501 74),Z4086,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1484,Z5312,Z1484,Z1484⟩,⟨(R u75 Z2224 75),Z6688,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3132,Z7615,Z3132,Z3132⟩⟩,⟨⟨(R u77 (R u75 Z761 75) 77),Z4322,(R u77 (R u75 Z761 75) 77),(R u77 (R u75 Z761 75) 77)⟩,⟨(R u96 Z1647 96),Z5692,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2361 48),Z6892,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3341,(R Z7731 u89 89),Z3341,Z3341⟩⟩,⟨⟨(R u116 Z1035 116),Z4602,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1906,(R Z6058 u89 89),Z1906,Z1906⟩,⟨(R u113 Z2519 113),(R Z7083 u85 85),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3670,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1133,Z4686,Z1133,Z1133⟩,⟨Z1956,Z6160,Z1956,Z1956⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7119 u89 89),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z329,Z3878,Z329,Z329⟩,⟨(R u74 Z1350 74),Z4923,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2110,(R Z6498 u89 89),Z2110,Z2110⟩,⟨(R u51 Z3004 51),Z7539,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R (R Z587 u10 10) u11 11),Z4160,(R (R Z587 u10 10) u11 11),(R (R Z587 u10 10) u11 11)⟩,⟨(R u96 Z1548 96),Z5451,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2261 48),Z6798,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3184,(R Z7652 u85 85),Z3184,Z3184⟩⟩,⟨⟨Z894,Z4406,Z894,Z894⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5836,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2406 48),Z6966,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3436,Z7773,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z186,Z3718,Z186,Z186⟩,⟨Z1160,Z4732,Z1160,Z1160⟩,⟨Z1975,Z6384,Z1975,Z1975⟩,⟨(R u119 Z2833 119),Z7143,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z357,Z3996,Z357,Z357⟩,⟨(R Z1408 u89 89),Z5055,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2159 u10 10),Z6544,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3038,(R Z7571 u85 85),Z3038,Z3038⟩⟩,⟨⟨(R u77 Z653 77),Z4212,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u32 Z1581 32),Z5480,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2307,(R Z6827 u85 85),Z2307,Z2307⟩,⟨Z3234,(R Z7685 u85 85),Z3234,Z3234⟩⟩,⟨⟨Z967,Z4482,Z967,Z967⟩,⟨(R (R Z1815 u67 67) u115 115),Z5882,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2456 48),(R Z6989 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3489,Z7802,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z267,Z3813,Z267,Z267⟩,⟨(R u32 Z1210 32),Z4799,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u119 Z2019 119),Z6416,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 (R u116 Z2873 116) 119),Z7492,(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z398,Z4052,Z398,Z398⟩,⟨(R u96 Z1450 96),Z5164,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u74 Z2181 74),Z6600,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R u116 Z3087 116),Z7595,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R u77 (R u74 Z704 74) 77),Z4278,(R u77 (R u74 Z704 74) 77),(R u77 (R u74 Z704 74) 77)⟩,⟨(R u32 Z1632 32),Z5624,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2338,Z6855,Z2338,Z2338⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7707 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u116 Z1019 116),Z4554,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 Z1858 116),Z6004,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u112 Z2476 112),Z7011,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3560⟩⟩,⟨⟨⟨Z293,Z3855,Z293,Z293⟩,⟨(R u96 Z1247 96),Z4859,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2058 112),(R Z6458 u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7515 u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z505 74),Z4106,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u77 Z1502 77),Z5417,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u75 Z2230 75),Z6718,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3141,Z7630,Z3141,Z3141⟩⟩,⟨⟨(R u77 Z765 77),Z4336,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u96 Z1651 96),Z5707,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2375 112),Z6946,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3359,Z7738,Z3359,Z3359⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z4618,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R Z1922 u117 117),Z6064,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7090,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3649,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1096,Z4642,Z1096,Z1096⟩,⟨Z1930,Z6096,Z1930,Z1930⟩,⟨(R u116 Z2674 116),Z7098,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z298,Z3862,Z298,Z298⟩,⟨Z1307,Z4904,Z1307,Z1307⟩,⟨(R u112 Z2070 112),(R Z6468 u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2982,Z7522,Z2982,Z2982⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4124,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1521 32),Z5433,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2236,Z6724,Z2236,Z2236⟩,⟨(R Z3153 u117 117),(R (R Z7636 u85 85) u89 89),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4354,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1656 96),Z5785,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2386 112),Z6951,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3380,Z7747,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z160,Z3683,Z160,Z160⟩,⟨Z1140,Z4702,Z1140,Z1140⟩,⟨Z1962,(R Z6356 u85 85),Z1962,Z1962⟩,⟨Z2775,(R Z7126 u89 89),Z2775,Z2775⟩⟩,⟨⟨Z340,Z3883,Z340,Z340⟩,⟨Z1360,Z4935,Z1360,Z1360⟩,⟨(R Z2131 u73 73),(R Z6504 u89 89),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R u51 Z3016 51),Z7549,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4174,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1559 96),Z5464,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2279 112),Z6808,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3193,(R Z7659 u85 85),Z3193,Z3193⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4430,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1761 u114 114),Z5859,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u48 Z2411 48),(R Z6974 u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3454,Z7780,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3737,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u119 Z1181 119),Z4740,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1992,(R Z6402 u85 85),Z1992,Z1992⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),Z7153,(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z377,Z4014,Z377,Z377⟩,⟨(R u32 Z1420 32),Z5063,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2167,Z6568,Z2167,Z2167⟩,⟨(R Z3049 u115 115),(R Z7579 u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z4230,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨(R u96 Z1602 96),Z5497,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2327,(R Z6832 u89 89),Z2327,Z2327⟩,⟨(R u119 Z3252 119),(R Z7692 u89 89),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z990,Z4510,Z990,Z990⟩,⟨Z1822,Z5960,Z1822,Z1822⟩,⟨(R u48 Z2461 48),Z6996,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3500,Z7824,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z275,Z3827,Z275,Z275⟩,⟨(R u32 Z1219 32),Z4804,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2025,Z6423,Z2025,Z2025⟩,⟨(R u113 Z2927 113),(R (R Z7501 u85 85) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z405,Z4064,Z405,Z405⟩,⟨(R u96 Z1458 96),Z5208,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2206,Z6642,Z2206,Z2206⟩,⟨Z3105,Z7603,Z3105,Z3105⟩⟩,⟨⟨(R u74 Z715 74),Z4298,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1639 32),Z5658,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2348,Z6868,Z2348,Z2348⟩,⟨Z3326,(R Z7715 u89 89),Z3326,Z3326⟩⟩,⟨⟨(R u116 Z1025 116),Z4578,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1871,Z6030,Z1871,Z1871⟩,⟨(R u112 Z2481 112),Z7020,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3658,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1102,Z4658,Z1102,Z1102⟩,⟨Z1943,(R Z6125 u89 89),Z1943,Z1943⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R (R Z7107 u85 85) u89 89),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩⟩,⟨⟨Z309,Z3870,Z309,Z309⟩,⟨Z1325,Z4911,Z1325,Z1325⟩,⟨(R u112 Z2076 112),(R Z6485 u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2991,Z7529,Z2991,Z2991⟩⟩,⟨⟨(R u75 Z557 75),Z4138,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1531 32),Z5437,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2248 48),Z6741,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3158,(R (R Z7642 u85 85) u89 89),Z3158,Z3158⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4370,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5809,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2390 112),Z6958,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3393,Z7753,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3703,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1144 u85 85),Z4716,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1968,Z6366,Z1968,Z1968⟩,⟨(R (R Z2782 u114 114) u117 117),Z7132,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨(R Z347 u67 67),Z3974,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u75 Z1394 75),Z4958,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2136,(R Z6516 u89 89),Z2136,Z2136⟩,⟨Z3026,Z7560,Z3026,Z3026⟩⟩,⟨⟨(R u75 Z601 75),Z4186,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨Z1572,Z5470,Z1572,Z1572⟩,⟨(R u112 Z2286 112),Z6813,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3205,(R Z7665 u85 85),Z3205,Z3205⟩⟩,⟨⟨Z930,Z4446,Z930,Z930⟩,⟨Z1770,Z5865,Z1770,Z1770⟩,⟨(R u112 Z2431 112),(R Z6980 u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3460,Z7790,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z3759,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨(R u119 Z1193 119),Z4760,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u119 Z2006 119),(R Z6406 u89 89),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R Z2864 u55 55),Z7165,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z382,Z4030,Z382,Z382⟩,⟨(R u32 Z1430 32),Z5088,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2171 74),Z6573,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R Z3073 u52 52),(R Z7585 u89 89),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z4246,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨(R u96 Z1606 96),Z5505,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u77 Z2331 77),(R Z6838 u89 89),(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3260,(R Z7697 u89 89),Z3260,Z3260⟩⟩,⟨⟨Z997,Z4522,Z997,Z997⟩,⟨Z1846,(R Z5981 u85 85),Z1846,Z1846⟩,⟨(R u48 Z2467 48),Z7001,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3519,Z7831,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z282,Z3831,Z282,Z282⟩,⟨(R u96 Z1235 96),Z4809,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2038 48),Z6448,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2942 u89 89),(R Z7507 u85 85),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R u74 Z498 74),Z4078,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1475,Z5217,Z1475,Z1475⟩,⟨Z2217,Z6648,Z2217,Z2217⟩,⟨Z3121,Z7609,Z3121,Z3121⟩⟩,⟨⟨(R (R Z746 u11 11) u13 13),Z4314,(R (R Z746 u11 11) u13 13),(R (R Z746 u11 11) u13 13)⟩,⟨(R u96 Z1644 96),Z5674,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2352 48),(R Z6889 u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3335,(R Z7725 u89 89),Z3335,Z3335⟩⟩,⟨⟨(R u116 Z1030 116),Z4590,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6048,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2485 112),Z7030,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3665,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,Z4674,Z1108,Z1108⟩,⟨Z1953,Z6132,Z1953,Z1953⟩,⟨Z2749,(R Z7113 u85 85),Z2749,Z2749⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3875,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u74 Z1347 74),Z4916,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u9 Z2090 9),(R Z6494 u89 89),(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R Z2997 u114 114),Z7536,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4152,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1535 32),Z5441,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2255 48),(R Z6794 u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3180,(R Z7647 u85 85),Z3180,Z3180⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4390,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1723,Z5814,Z1723,Z1723⟩,⟨(R u48 Z2403 48),Z6962,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3432,Z7766,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z180,Z3713,Z180,Z180⟩,⟨Z1148,Z4726,Z1148,Z1148⟩,⟨Z1972,Z6374,Z1972,Z1972⟩,⟨(R u119 Z2821 119),Z7138,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z353,Z3986,Z353,Z353⟩,⟨Z1404,Z5001,Z1404,Z1404⟩,⟨Z2150,Z6534,Z2150,Z2150⟩,⟨Z3032,(R Z7568 u85 85),Z3032,Z3032⟩⟩,⟨⟨(R u77 Z647 77),Z4202,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u32 Z1576 32),Z5477,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2300,(R Z6822 u85 85),Z2300,Z2300⟩,⟨Z3210,(R Z7672 u85 85),Z3210,Z3210⟩⟩,⟨⟨Z936,Z4462,Z936,Z936⟩,⟨Z1796,Z5870,Z1796,Z1796⟩,⟨(R u112 Z2435 112),(R Z6984 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3465,Z7798,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z261,Z3763,Z261,Z261⟩,⟨(R u32 Z1203 32),Z4784,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u119 Z2015 119),Z6413,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 Z2869 119),(R Z7489 u85 85),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z391,Z4044,Z391,Z391⟩,⟨(R u96 Z1444 96),Z5148,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2178 74),Z6584,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R u116 Z3080 116),Z7589,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R Z697 u10 10),Z4262,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1629 32),Z5586,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2335,Z6849,Z2335,Z2335⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7703 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1016,Z4542,Z1016,Z1016⟩,⟨(R u116 Z1852 116),(R Z5987 u89 89),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2473 112),Z7007,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3525⟩⟩,⟨⟨⟨Z288,Z3852,Z288,Z288⟩,⟨(R u96 Z1242 96),Z4818,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2047 48),(R Z6453 u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2962,(R Z7512 u89 89),Z2962,Z2962⟩⟩,⟨⟨(R u74 Z502 74),Z4094,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1488,Z5314,Z1488,Z1488⟩,⟨(R u75 Z2225 75),Z6708,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3134,Z7616,Z3134,Z3134⟩⟩,⟨⟨(R u77 (R u75 Z762 75) 77),Z4326,(R u77 (R u75 Z762 75) 77),(R u77 (R u75 Z762 75) 77)⟩,⟨(R u96 Z1648 96),Z5700,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2362 48),Z6894,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3352,(R Z7732 u89 89),Z3352,Z3352⟩⟩,⟨⟨Z1036,Z4606,Z1036,Z1036⟩,⟨(R Z1918 u117 117),(R Z6060 u89 89),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u113 Z2520 113),(R Z7084 u89 89),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3674,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1134,Z4688,Z1134,Z1134⟩,⟨Z1957,Z6350,Z1957,Z1957⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7120 u89 89),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z330,Z3879,Z330,Z330⟩,⟨Z1351,Z4924,Z1351,Z1351⟩,⟨Z2112,(R Z6499 u89 89),Z2112,Z2112⟩,⟨Z3005,Z7541,Z3005,Z3005⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4162,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1549 96),Z5452,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2269 112),Z6799,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3189,(R Z7653 u85 85),Z3189,Z3189⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4410,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5837,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2407 48),Z6969,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3437,Z7774,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z187,Z3719,Z187,Z187⟩,⟨Z1162,Z4733,Z1162,Z1162⟩,⟨Z1976,Z6392,Z1976,Z1976⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),Z7144,(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨Z359,Z3998,Z359,Z359⟩,⟨Z1413,Z5056,Z1413,Z1413⟩,⟨(R Z2162 u10 10),Z6552,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3041,(R Z7573 u85 85),Z3041,Z3041⟩⟩,⟨⟨(R u77 Z654 77),Z4214,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u32 Z1582 32),Z5483,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2312,(R Z6828 u85 85),Z2312,Z2312⟩,⟨(R Z3235 u55 55),(R Z7686 u85 85),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4490,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5902,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2457 48),(R Z6990 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3491,Z7809,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3816,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1212 32),Z4800,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u119 Z2020 119),Z6418,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u116 Z2878 116),Z7493,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨Z400,Z4054,Z400,Z400⟩,⟨(R u96 Z1451 96),Z5176,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u74 Z2182 74),Z6612,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R u116 Z3092 116),Z7597,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R u77 Z705 77),Z4282,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u32 Z1633 32),Z5645,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u77 Z2339 77),Z6856,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7709 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1021,Z4556,Z1021,Z1021⟩,⟨(R u116 Z1860 116),Z6012,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u112 Z2477 112),Z7013,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3563⟩⟩,⟨⟨⟨Z294,Z3858,Z294,Z294⟩,⟨Z1255,Z4875,Z1255,Z1255⟩,⟨(R u112 Z2061 112),(R Z6460 u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7517 u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4110,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u77 Z1508 77),Z5418,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u75 Z2231 75),(R Z6719 u85 85),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3143,Z7632,Z3143,Z3143⟩⟩,⟨⟨(R u77 Z766 77),Z4338,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u96 Z1652 96),Z5720,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2376 112),(R Z6947 u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3372,Z7739,Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4620,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R Z1923 u117 117),Z6066,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7093,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3637⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37711 ok37711)
