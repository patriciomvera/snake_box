import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s11855 : Store4 := (node (node (node (node (node (lf 57349) (lf 121509793849541) (lf 8855274919476792344620) (lf 57349)) (node (lf 10256777044239291965446) (lf 14564368537) (lf 97866064740366) (lf 10256777044239291965446)) (node (lf 11879702697) (lf 15906726091) (lf 9224173760060007530518) (lf 11879702697)) (node (lf 12685058221) (lf 3211543) (lf 12685058221) (lf 12685058221))) (node (node (lf 11074117765) (lf 14027448525) (lf 1114120) (lf 11074117765)) (node (lf 14765490333) (lf 138003407855819) (lf 115458251046926) (lf 14765490333)) (node (lf 1089971177462849682) (lf 16443662547) (lf 7748542328248197529636) (lf 1089971177462849682)) (node (lf 1548473) (lf 3309867) (lf 1548473) (lf 1548473))) (node (node (lf 13624270987) (lf 1089988771796639890) (lf 9224254817156718952456) (lf 13624270987)) (node (lf 1491118) (lf 14967038159) (lf 134151425392676) (lf 1491118)) (node (lf 1499191) (lf 139654218825910) (lf 115460666966066) (lf 1499191)) (node (lf 14430101705) (lf 3162443) (lf 14430101705) (lf 14430101705))) (node (node (lf 927837190414786698) (lf 48934106587159) (lf 1146892) (lf 927837190414786698)) (node (lf 97318390243469) (lf 16242262244) (lf 134153975529546) (lf 97318390243469)) (node (lf 16711622809) (lf 210015244501054) (lf 134153975529546) (lf 16711622809)) (node (lf 181425459019851) (lf 3309933) (lf 181425459019851) (lf 181425459019851)))) (node (node (node (lf 1204363) (lf 8707854109071898132676) (lf 76974940848136) (lf 1204363)) (node (lf 963870386419859607) (lf 1794139) (lf 7231862345302922264590) (lf 963870386419859607)) (node (lf 11879686289) (lf 68726792233005) (lf 111060741341206) (lf 11879686289)) (node (lf 12819325111) (lf 3326235) (lf 12819325111) (lf 12819325111))) (node (node (lf 1543577607) (lf 14027432137) (lf 82472499068936) (lf 1543577607)) (node (lf 122058542669966) (lf 1126020867820241098) (lf 90170020102166) (lf 122058542669966)) (node (lf 31339638579237) (lf 1990835) (lf 115459727441956) (lf 31339638579237)) (node (lf 1613893) (lf 3227955) (lf 1613893) (lf 1613893))) (node (node (lf 7526974222789667537028) (lf 48933972369477) (lf 9002920909869565952008) (lf 7526974222789667537028)) (node (lf 12416524453) (lf 14966972575) (lf 129754318340146) (lf 12416524453)) (node (lf 1499315) (lf 1702428837122097210) (lf 137450899849266) (lf 1499315)) (node (lf 1646665) (lf 3293515) (lf 1646665) (lf 1646665))) (node (node (lf 79724190736521) (lf 14967038163) (lf 7231862344203410636812) (lf 79724190736521)) (node (lf 130304812884133) (lf 16443547845) (lf 1933420) (lf 130304812884133)) (node (lf 8254873651) (lf 3227907) (lf 137455329034356) (lf 8254873651)) (node (lf 1053962173398221003) (lf 3277173) (lf 1053962173398221003) (lf 1053962173398221003)))) (node (node (node (lf 2483101701) (lf 14027448523) (lf 76974940848136) (lf 2483101701)) (node (lf 118759605084296) (lf 67626072694859) (lf 7231925395697705566222) (lf 118759605084296)) (node (lf 1466419) (lf 9298240007368015970476) (lf 9224434968838395494422) (lf 1466419)) (node (lf 12819292319) (lf 3227941) (lf 12819292319) (lf 12819292319))) (node (node (lf 110512261177481) (lf 1728595) (lf 8707601867903835865096) (lf 110512261177481)) (node (lf 1315079681447600132) (lf 16980353243) (lf 1228822) (lf 1315079681447600132)) (node (lf 134702591025331) (lf 1675405039931916340) (lf 7453367409167124955186) (lf 134702591025331)) (node (lf 1459212463857246212) (lf 3424565) (lf 1459212463857246212) (lf 1459212463857246212))) (node (node (lf 9961593097067841052678) (lf 134704738771155) (lf 6051171644292049518604) (lf 9961593097067841052678)) (node (lf 828759099802157192) (lf 1827025) (lf 111063828348996) (lf 828759099802157192)) (node (lf 12416639157) (lf 140204578791611) (lf 115461874925636) (lf 12416639157)) (node (lf 13490495625) (lf 3227987) (lf 13490495625) (lf 13490495625))) (node (node (lf 936845489248256136) (lf 1827031) (lf 97865930522636) (lf 936845489248256136)) (node (lf 1062952877965025420) (lf 991345) (lf 137455329034356) (lf 1062952877965025420)) (node (lf 137451705696443) (lf 3318163) (lf 137451705696443) (lf 137451705696443)) (node (lf 1053962173398212746) (lf 3219847) (lf 1053962173398212746) (lf 1053962173398212746)))) (node (node (node (lf 4630814725) (lf 14966972559) (lf 97865662087176) (lf 4630814725)) (node (lf 155037179789340) (lf 121510733439179) (lf 107761669537806) (lf 155037179789340)) (node (lf 168229171806259) (lf 16174940336) (lf 9224173767756588924964) (lf 168229171806259)) (node (lf 1441185969646010416) (lf 3162411) (lf 1441185969646010416) (lf 1441185969646010416))) (node (node (lf 900812294115631236) (lf 185823505596499) (lf 8707664918298619166728) (lf 900812294115631236)) (node (lf 1026919682631049348) (lf 8523604055) (lf 111061680865316) (lf 1026919682631049348)) (node (lf 846777897163571364) (lf 9298262528114529304756) (lf 7748542335944778924082) (lf 846777897163571364)) (node (lf 954875284611965060) (lf 3227973) (lf 954875284611965060) (lf 954875284611965060))) (node (node (lf 113811198697611) (lf 990910679573217476) (lf 97865930522636) (lf 113811198697611)) (node (lf 1417261) (lf 122060556402896) (lf 137452107808836) (lf 1417261)) (node (lf 12416622761) (lf 9298289549712696230074) (lf 134153572876356) (lf 12416622761)) (node (lf 50033081294923) (lf 3318163) (lf 50033081294923) (lf 50033081294923))) (node (node (lf 14161436819) (lf 16711885015) (lf 115458116829196) (lf 14161436819)) (node (lf 12819226767) (lf 598057) (lf 7231925400095752077334) (lf 12819226767)) (node (lf 4094009373) (lf 3244303) (lf 4094009373) (lf 4094009373)) (node (lf 42336231399437) (lf 3359103) (lf 42336231399437) (lf 42336231399437))))) (node (node (node (node (lf 17314136068) (lf 130305886871749) (lf 9371783753541599313964) (lf 17314136068)) (node (lf 118209782161559) (lf 16711885001) (lf 1163278) (lf 118209782161559)) (node (lf 11879702673) (lf 16846250187) (lf 7453367393773962166294) (lf 11879702673)) (node (lf 16980091061) (lf 3424537) (lf 16980091061) (lf 16980091061))) (node (node (lf 13221601413) (lf 14027448521) (lf 134149546344456) (lf 13221601413)) (node (lf 2080563215) (lf 999920078253867210) (lf 129751902421006) (lf 2080563215)) (node (lf 1089973376486105234) (lf 16443662515) (lf 111061680865316) (lf 1089973376486105234)) (node (lf 1548465) (lf 3326251) (lf 1548465) (lf 1548465))) (node (node (lf 24740957921293) (lf 1089990970819895442) (lf 7748542312855034740744) (lf 24740957921293)) (node (lf 1384489) (lf 17114587351) (lf 137449960325156) (lf 1384489)) (node (lf 31339772796951) (lf 16712114393) (lf 9224317890641246437426) (lf 31339772796951)) (node (lf 1687752) (lf 3195211) (lf 1687752) (lf 1687752))) (node (node (lf 927837191354310794) (lf 14564384979) (lf 6567716507153875517452) (lf 927837191354310794)) (node (lf 130304007577765) (lf 16443613413) (lf 137452510462026) (lf 130304007577765)) (node (lf 1531963) (lf 140204511576254) (lf 129756465823826) (lf 1531963)) (node (lf 120410416455883) (lf 3342701) (lf 120410416455883) (lf 120410416455883)))) (node (node (node (lf 9799024772) (lf 8117504253868195217548) (lf 6051162634893771505672) (lf 9799024772)) (node (lf 963870386419851410) (lf 6241869907) (lf 8707601871202370748430) (lf 963870386419851410)) (node (lf 16174686381) (lf 1639371844329504812) (lf 115458787917846) (lf 16174686381)) (node (lf 12819325103) (lf 3391773) (lf 12819325103) (lf 12819325103))) (node (node (lf 1543626759) (lf 14027432081) (lf 6567779555349635563528) (lf 1543626759)) (node (lf 1315079681447624741) (lf 1126021967331868874) (lf 97866601611286) (lf 1315079681447624741)) (node (lf 33538661834789) (lf 16846315731) (lf 9224317882944665042980) (lf 33538661834789)) (node (lf 1459212463857270853) (lf 3277107) (lf 1459212463857270853) (lf 1459212463857270853))) (node (node (lf 7527046286980775231620) (lf 51132995625029) (lf 115457848393736) (lf 7527046286980775231620)) (node (lf 11342749833) (lf 1585318752055656528) (lf 1458226) (lf 11342749833)) (node (lf 1564855) (lf 1702429936633724986) (lf 7748542345840383574084) (lf 1564855)) (node (lf 4899512329) (lf 3342667) (lf 4899512329) (lf 4899512329))) (node (node (lf 97316510998665) (lf 14967038163) (lf 90169349013516) (lf 97316510998665)) (node (lf 130304812884109) (lf 16443547813) (lf 134156257230956) (lf 130304812884109)) (node (lf 1007675) (lf 3252619) (lf 1007675) (lf 1007675)) (node (lf 981897982156300426) (lf 3252619) (lf 981897982156300426) (lf 981897982156300426)))) (node (node (node (lf 4630585349) (lf 14027448463) (lf 6567680476157833232392) (lf 4630585349)) (node (lf 6107389983) (lf 6107586635) (lf 8707664921597154050062) (lf 6107389983)) (node (lf 32439284441139) (lf 9298226494919463764140) (lf 137449020801046) (lf 32439284441139)) (node (lf 17114325175) (lf 3260709) (lf 17114325175) (lf 17114325175))) (node (node (lf 110512261243017) (lf 1522266157846528083) (lf 90169080578056) (lf 110512261243017)) (node (lf 810742502202318980) (lf 14832804045) (lf 134150485868566) (lf 810742502202318980)) (node (lf 103915996995749) (lf 139104933028053) (lf 7748515314347014651954) (lf 103915996995749)) (node (lf 117111747322053) (lf 3350935) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 9961593105864873598982) (lf 121510330785989) (lf 8707502790911056789516) (lf 9961593105864873598982)) (node (lf 19998818348) (lf 1810649) (lf 115461874925636) (lf 19998818348)) (node (lf 12416639145) (lf 9372081034555501134010) (lf 9224317900536851087428) (lf 12416639145)) (node (lf 14564270217) (lf 3277139) (lf 14564270217) (lf 14564270217))) (node (node (lf 936845489248239752) (lf 1761431) (lf 7748515293456293724172) (lf 936845489248239752)) (node (lf 1062952877763625100) (lf 925769) (lf 6567779563046216957974) (lf 1062952877763625100)) (node (lf 137451571470514) (lf 3326211) (lf 137451571470514) (lf 137451571470514)) (node (lf 1679437) (lf 3244411) (lf 1679437) (lf 1679437)))) (node (node (node (lf 9463472261) (lf 999913480378728590) (lf 107761266884616) (lf 9463472261)) (node (lf 155037179789342) (lf 138003542139091) (lf 9224254820455253835790) (lf 155037179789342)) (node (lf 100617462112403) (lf 132506990543024) (lf 7453367401470543560740) (lf 100617462112403)) (node (lf 1564861) (lf 3195179) (lf 1564861) (lf 1564861))) (node (node (lf 900812294652502148) (lf 120410953375891) (lf 97865662087176) (lf 900812294652502148)) (node (lf 12282355881) (lf 14967070935) (lf 115459727441956) (lf 12282355881)) (node (lf 1098981675520925874) (lf 139654621708502) (lf 8707773027779420438578) (lf 1098981675520925874)) (node (lf 1026932878649892996) (lf 3260741) (lf 1026932878649892996) (lf 1026932878649892996))) (node (node (lf 113811198828687) (lf 1098999269854716114) (lf 107761535320076) (lf 113811198828687)) (node (lf 3020201997) (lf 1925349) (lf 115462277578826) (lf 3020201997)) (node (lf 16711622837) (lf 139105067049149) (lf 137452107808836) (lf 16711622837)) (node (lf 1486237360290627659) (lf 3408225) (lf 1486237360290627659) (lf 1486237360290627659))) (node (node (lf 115460667523219) (lf 14564384921) (lf 129751768203276) (lf 115460667523219)) (node (lf 104465417232526) (lf 7583899689) (lf 7453286328980669349910) (lf 104465417232526)) (node (lf 12685107381) (lf 3293455) (lf 12685107381) (lf 12685107381)) (node (lf 59928551710733) (lf 3383707) (lf 59928551710733) (lf 59928551710733))))) (node (node (node (node (lf 1138821) (lf 112713566560397) (lf 8855419052257054507084) (lf 1138821)) (node (lf 963857191877664914) (lf 14564270233) (lf 6567716508253387145230) (lf 963857191877664914)) (node (lf 16174686383) (lf 137454793089226) (lf 7748515298953851863062) (lf 16174686383)) (node (lf 9298010295745849426076) (lf 3244315) (lf 9298010295745849426076) (lf 9298010295745849426076))) (node (node (lf 13221798021) (lf 16174948559) (lf 6051207670890045292552) (lf 13221798021)) (node (lf 122056462221454) (lf 1126021967399051474) (lf 9224434964440348983310) (lf 122056462221454)) (node (lf 1089973376620322962) (lf 2056435) (lf 9002920925262728740900) (lf 1089973376620322962)) (node (lf 1515697) (lf 3162419) (lf 1515697) (lf 1515697))) (node (node (lf 42334217707533) (lf 1089990970954113170) (lf 8707773004689676255240) (lf 42334217707533)) (node (lf 2751766537) (lf 14967038111) (lf 107764085456946) (lf 2751766537)) (node (lf 12416639155) (lf 16712114361) (lf 129754318340146) (lf 12416639155)) (node (lf 1753288) (lf 3244363) (lf 1753288) (lf 1753288))) (node (node (lf 1187857) (lf 14564384979) (lf 82472767504396) (lf 1187857)) (node (lf 130304007577741) (lf 15906676933) (lf 1720402) (lf 130304007577741)) (node (lf 483379) (lf 3162371) (lf 134154512400466) (lf 483379)) (node (lf 113813212455051) (lf 3285391) (lf 113813212455051) (lf 113813212455051)))) (node (node (node (lf 1089541) (lf 8707854109071898132620) (lf 6567671468958578475016) (lf 1089541)) (node (lf 1261056277933662216) (lf 6241869899) (lf 90169483231246) (lf 1261056277933662216)) (node (lf 11879653521) (lf 9298240007368016167116) (lf 9224317875248083648534) (lf 11879653521)) (node (lf 17114325179) (lf 3440925) (lf 17114325179) (lf 17114325179))) (node (node (lf 1122313) (lf 16174948553) (lf 7231862342004387381256) (lf 1122313)) (node (lf 1315075283132653572) (lf 14832853205) (lf 111060741341206) (lf 1315075283132653572)) (node (lf 64324987412517) (lf 16846315699) (lf 129753378816036) (lf 64324987412517)) (node (lf 1459208065542299652) (lf 3309875) (lf 1459208065542299652) (lf 1459208065542299652))) (node (node (lf 1171471) (lf 64327135158341) (lf 129751499767816) (lf 1171471)) (node (lf 11879653513) (lf 1827037) (lf 134152364916786) (lf 11879653513)) (node (lf 1499287) (lf 139105067163867) (lf 111063828348996) (lf 1499287)) (node (lf 14027399365) (lf 3162451) (lf 14027399365) (lf 14027399365))) (node (node (lf 936828446616682632) (lf 1761491) (lf 7231925394598193938444) (lf 936828446616682632)) (node (lf 1062952877965025444) (lf 15369543845) (lf 1998964) (lf 1062952877965025444)) (node (lf 138001394393267) (lf 3260675) (lf 138001394393267) (lf 138001394393267)) (node (lf 1053955576194228362) (lf 3449251) (lf 1053955576194228362) (lf 1053955576194228362)))) (node (node (node (lf 2483134469) (lf 14966972619) (lf 7453124191697502322696) (lf 2483134469)) (node (lf 155035032076316) (lf 8255135827) (lf 97866064740366) (lf 155035032076316)) (node (lf 168228903354419) (lf 9298240007367613317292) (lf 7231925407792333471780) (lf 168228903354419)) (node (lf 12819226783) (lf 3309861) (lf 12819226783) (lf 12819226783))) (node (node (lf 756688309946753156) (lf 185823237144659) (lf 7231925392399170682888) (lf 756688309946753156)) (node (lf 1026915284316102788) (lf 16980353237) (lf 97867541135396) (lf 1026915284316102788)) (node (lf 134702859460787) (lf 136905641074869) (lf 107764085456946) (lf 134702859460787)) (node (lf 125908377215173) (lf 3375425) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 96216999387275) (lf 134705007206611) (lf 9224011624975863758860) (lf 96216999387275)) (node (lf 19998916652) (lf 1810641) (lf 129755526299716) (lf 19998916652)) (node (lf 12416639129) (lf 9372081034555501002938) (lf 129755526299716) (lf 12416639129)) (node (lf 972891882211803272) (lf 3293523) (lf 972891882211803272) (lf 972891882211803272))) (node (node (lf 12013723795) (lf 14564384981) (lf 107761535320076) (lf 12013723795)) (node (lf 1433647) (lf 925737) (lf 7748371183765775745046) (lf 1433647)) (node (lf 137451705688242) (lf 3350935) (lf 137451705688242) (lf 137451705688242)) (node (lf 44535388921925) (lf 3277179) (lf 44535388921925) (lf 44535388921925)))) (node (node (node (lf 11074084997) (lf 5436465169) (lf 111059801817096) (lf 11074084997)) (node (lf 1286173) (lf 122610245066955) (lf 8707773007988211138574) (lf 1286173)) (node (lf 102816619585683) (lf 2007283) (lf 107763145932836) (lf 102816619585683)) (node (lf 1564857) (lf 3244331) (lf 1564857) (lf 1564857))) (node (node (lf 9597722763) (lf 1089990970954121427) (lf 7453367386077380771848) (lf 9597722763)) (node (lf 1425576) (lf 14967070927) (lf 129753378816036) (lf 1425576)) (node (lf 1098979476296319140) (lf 139654621708470) (lf 111062620389426) (lf 1098979476296319140)) (node (lf 1026937276696404100) (lf 3293509) (lf 1026937276696404100) (lf 1026937276696404100))) (node (node (lf 783713206245908618) (lf 1098999269854716100) (lf 111060070252556) (lf 783713206245908618)) (node (lf 7315234853) (lf 1990885) (lf 129755928952906) (lf 7315234853)) (node (lf 12416524441) (lf 139104664527037) (lf 115462277578826) (lf 12416524441)) (node (lf 181424653697099) (lf 3195245) (lf 181424653697099) (lf 181424653697099))) (node (node (lf 1237015) (lf 14564368585) (lf 134149814779916) (lf 1237015)) (node (lf 3288719377) (lf 8120770601) (lf 8707664925995200561174) (lf 3288719377)) (node (lf 12685107373) (lf 3408145) (lf 12685107373) (lf 12685107373)) (node (lf 59928551661581) (lf 7379472335485979164702) (lf 59928551661581) (lf 59928551661581))))) (node (node (node (node (lf 1204357) (lf 130305886871693) (lf 9150566957436944203852) (lf 1204357)) (node (lf 963870386017198226) (lf 16711884953) (lf 6567779558648170446862) (lf 963870386017198226)) (node (lf 11879686313) (lf 1941613) (lf 107762206408726) (lf 11879686313)) (node (lf 8523341879) (lf 3277083) (lf 8523341879) (lf 8523341879))) (node (node (lf 1006706695) (lf 14027448465) (lf 6567716504954852261896) (lf 1006706695)) (node (lf 122058542669974) (lf 1126021967399051466) (lf 134149948997646) (lf 122058542669974)) (node (lf 1482805) (lf 1990867) (lf 9224281854147646013476) (lf 1482805)) (node (lf 104466222612656) (lf 3195187) (lf 104466222612656) (lf 104466222612656))) (node (node (lf 6346382602072256233604) (lf 1744981) (lf 111059801817096) (lf 6346382602072256233604)) (node (lf 11879653541) (lf 17114587343) (lf 111062620389426) (lf 11879653541)) (node (lf 1515703) (lf 136905573990584) (lf 134152364916786) (lf 1515703)) (node (lf 1753294) (lf 3260747) (lf 1753294) (lf 1753294))) (node (node (lf 10035389090457605734408) (lf 1777879) (lf 9224047653772882788364) (lf 10035389090457605734408)) (node (lf 103915460010125) (lf 15906676901) (lf 134154512400466) (lf 103915460010125)) (node (lf 8254873651) (lf 3195139) (lf 137454792163436) (lf 8254873651)) (node (lf 129207314800843) (lf 3178869) (lf 129207314800843) (lf 129207314800843)))) (node (node (node (lf 872488965) (lf 1695823) (lf 7231754255613330292744) (lf 872488965)) (node (lf 118759605084310) (lf 6376087635) (lf 9224110705267177717774) (lf 118759605084310)) (node (lf 16174686377) (lf 8855504637150434525356) (lf 129752439291926) (lf 16174686377)) (node (lf 12819292335) (lf 3178789) (lf 12819292335) (lf 12819292335))) (node (node (lf 110510650499205) (lf 14027399313) (lf 7453223270889304653832) (lf 110510650499205)) (node (lf 1315079681179164676) (lf 14832853197) (lf 115458787917846) (lf 1315079681179164676)) (node (lf 11363716799950966136868) (lf 16309182643) (lf 9224434976534976888868) (lf 11363716799950966136868)) (node (lf 1459212463588810756) (lf 3326259) (lf 1459212463588810756) (lf 1459212463588810756))) (node (node (lf 9961448981879765196806) (lf 119311307530437) (lf 134149546344456) (lf 9961448981879765196806)) (node (lf 12416524425) (lf 1827033) (lf 137450899849266) (lf 12416524425)) (node (lf 3825655861) (lf 140204578791643) (lf 9224281871739832057924) (lf 3825655861)) (node (lf 14564270277) (lf 3195219) (lf 14564270277) (lf 14564270277))) (node (node (lf 936845489248256140) (lf 14430134423) (lf 8707664920497642422284) (lf 936845489248256140)) (node (lf 1062946280693858444) (lf 1099008066820014244) (lf 2048122) (lf 1062946280693858444)) (node (lf 104466222637234) (lf 3293443) (lf 104466222637234) (lf 104466222637234)) (node (lf 1053962173263995018) (lf 3187075) (lf 1053962173263995018) (lf 1053962173263995018)))) (node (node (node (lf 4630618117) (lf 13893197967) (lf 90169080578056) (lf 4630618117)) (node (lf 155037179559964) (lf 8255135819) (lf 8707745986390446866446) (lf 155037179559964)) (node (lf 168229171789875) (lf 7584194609) (lf 97867541135396) (lf 168229171789875)) (node (lf 17114325167) (lf 3326245) (lf 17114325167) (lf 17114325167))) (node (node (lf 900803498022609028) (lf 185823505580115) (lf 7453286321284087955464) (lf 900803498022609028)) (node (lf 1026919682362613892) (lf 14832803997) (lf 107763145932836) (lf 1026919682362613892)) (node (lf 134702322573477) (lf 9298276040563618513108) (lf 9224254840246463135794) (lf 134702322573477)) (node (lf 1026937276964864197) (lf 3178821) (lf 1026937276964864197) (lf 1026937276964864197))) (node (node (lf 113809185431691) (lf 134704470319301) (lf 90169349013516) (lf 113809185431691)) (node (lf 19998916654) (lf 1777873) (lf 1605700) (lf 19998916654)) (node (lf 16711622839) (lf 9372081034554964132026) (lf 9224434994127162933316) (lf 16711622839)) (node (lf 1663051) (lf 3342675) (lf 1663051) (lf 1663051))) (node (node (lf 14161207443) (lf 14564384969) (lf 111060070252556) (lf 14161207443)) (node (lf 11879702671) (lf 991305) (lf 90170020102166) (lf 11879702671)) (node (lf 4094074909) (lf 3211535) (lf 4094074909) (lf 4094074909)) (node (lf 59928551710789) (lf 3416479) (lf 59928551710789) (lf 59928551710789)))) (node (node (node (lf 13221568645) (lf 5436448841) (lf 129751499767816) (lf 13221568645)) (node (lf 1279072875734867980) (lf 138003676356819) (lf 111060204470286) (lf 1279072875734867980)) (node (lf 1089973376620331187) (lf 16846332147) (lf 9224254832549881741348) (lf 1089973376620331187)) (node (lf 1564849) (lf 3260715) (lf 1564849) (lf 1564849))) (node (node (lf 13624254603) (lf 981902380739747986) (lf 107761266884616) (lf 13624254603)) (node (lf 1491112) (lf 14967070879) (lf 1343524) (lf 1491112)) (node (lf 1098981675319574692) (lf 136355683942582) (lf 9224281861844227407922) (lf 1098981675319574692)) (node (lf 1026937276964839556) (lf 3342661) (lf 1026937276964839556) (lf 1026937276964839556))) (node (node (lf 927828394321764490) (lf 1761367) (lf 115458116829196) (lf 927828394321764490)) (node (lf 7315234829) (lf 1990891) (lf 1654858) (lf 7315234829)) (node (lf 16711622825) (lf 2089087) (lf 129755928952906) (lf 16711622825)) (node (lf 181425459003467) (lf 3244397) (lf 181425459003467) (lf 181425459003467))) (node (node (lf 10256632915856673923078) (lf 16711885013) (lf 90169483231246) (lf 10256632915856673923078)) (node (lf 11879702701) (lf 16846266603) (lf 97866601611286) (lf 11879702701)) (node (lf 12685107357) (lf 3440913) (lf 12685107357) (lf 12685107357)) (node (lf 114912724082885) (lf 8043618172535514284062) (lf 114912724082885) (lf 114912724082885))))))
set_option maxRecDepth 524288 in
private def p11855 : Prog := (q (q (ReplayFast.packedGroup 6 0x3be07781a301e5197e0d281a102a202dc05982e701e109de01d803504ee08bc16c461384fa09d40e240e985520a9c15e8269038d039e16682d50435038e07480e3034d038607080e7034d164611a8591035d00f601e80f900ba0644060438d8082085c0f64319845a184c18c431b871a184c18d42258386071c13b81d4820b0414112822d0385197618185ae8cb70bb405b465982aa02fa32bc1d5038919562ed815107e50e0e141827f0705194e0e181c70b8f0aec2e3422d845a0c62328c01d01961932327c2b305b1193605a8181016d192e13980868bb700742ed4649867a0d0413c83468c8f0b1c1b145c784ee171a1c5c201071519160a98107820e05f40d34225844a041418c4643858a0292320c2c105b10c5600c831482af055c1a3463182be0d1a312c2030c49174e1918135023d0a1e143808e82eb09cc0e34173850e0d1a084c2af0566090a038c04b00920424038405380560ddc1c080530ba6020209fc173033605d209ec13f034204f2202c0dd0809169e1d7811687f700641fd81ae87e7032c05f411d823a169a1ecc0f507b10d260f0820f0c62071a184c3f30ada035418483488c7f05ac06b4405802216ea178c2f1080918f614982368c770e740f04639803206b231bc24d035d16de14a85b68c6b0f7c185437b86f6014a319c03f040a07b21bfc01d06fd18c612f82388b6700642d9462f85c60b822f1c31103e615f21b8c37101ad0eee2f183ba84670f541de824d035e1824119462d85ce0b82315c0cb017918a6180803f040e07b2313c1670b95189618081ec80db0014037806d021a00ea311c0fb020202fa310c1950151187e019815d0121187608180728c37046c05941b183ee06c40ef82470512090a30cc141017d183605f83ab81ea05041d54145848e08f2064c0c9028a02fa0c1c1830275018e0538062879b060407f81a683bb18341dc839d03ba083c1e681c68c2f0a0404746158282047a309c2250385184609b81208c1f0a2411b4021804215ba306c1ab039207141e6c25f0799182e11a86098392097c0e243d987b20302303c079024918160b283aa8c07004c01483688b9b0da42f4839d0b99180608c858506d917fe0b281188bfb0e442b680d48bf703541cf81168bf307440e245f78bbe06c22fac1ad0b9b17340ee429b85360a7c16c45f385d206ea2f8c2570bdf09042f6c007037d17ae1db81ac879b08d41e883cd073a0edc0ee85cd035517a62ef81ac86f70dec1d045e7838e071410781c90afb15f40ee45e5803e07440de4357839a070a1aac35705be0d522e7c0110b9d178e2c7823887330e6406945778aee07722f0c12d0229177e1db80028bbb050406180be8bb7032c05945d9804e0dba2ebc0dd018a004405645d583c2174e12f85d1841e071a2cdc29303860714107825f03c2166c0c345cf80520dba2ddc0c1017e03d406185ba8b1b0a4c0c3816507a216342b681410b46035a2e6c1c9041e070a2ddc36b01a5162608a8589016116e60b285ca87df034c1f5c0c301ea02f21f4c31f0b710f9e0b2811701aa049c06c80b885f70a4c0b281e102320ebc1e5419985f60c2a0c3c293047105de0c38198825f05dc09743b3803e16ea1b9c3b306e50ebe1d983ae87130ecc1c443e587ca0fa21c3c3e5070d0f7e1f583de86cb0fbc1f3400386ca000a1b9c37300050d9e1b38002870700941c143db82fa0f6a2e5c119073e03521d5c11901ae0e7e1cf83aa87b3050408c436d86da000a1bdc3d906f50fd61f283f48b030a5c0f04379814600ac02980030b020de22e4c10900dd171e11482af05b11716117806e8107020c0aa827a8b870b940dd417985ca06fa04fc1790086027a2c5c0030b1602522e0c03f03d509ee13d808e841b06e40de82e504190c5618a81ae8b7f007c0e881ba8b7b0c7417045bb83a200ea2dcc2e905c116de0b4858c87db074401b438385da06f21bfc0cb01690236046806707060fb41bf45b58082002a19bc2df066d0fee1fd80ae8b6706b418ac3fb01590c4618a82db062116c600d800a8a4f00fc00543fb872a0ef61ec83bc87f308e41e9c00307a60f941b643f7858e0b62165c2cb013d02860bf80a087e30c7c17043db81fe03c21dac2bd076a0ab415781be876b088c1c5c1cf05b10d860b3811885970b2c1c583f707b506660a7819906c20ed41fd83f887030fc41c043b18a560a4c293438587d60e121c6c22d063504be04f812f071a0fb41d845af864a0b822d6c1890b57062c06045a985fe0b822d3c18902dd16960a085a2873f0f941cf45a381ea03022bdc1dd0af603522d0c2e505c1167e19682e08b3b077c2cdc39d07a116661f583788b2f0fdc1c543f387d60fca2cac32905c1160e2c181e086d30da4001458b8b020e121d1c03d0b150dd61ba83a286e30e841b7c00306e20dba1e2c1e10af6035a1bbc3f106ed0e761f583c486d70e74056836b07210e5e1ba83968b27008c10281be87330e3c1cc4591876e0f321eac3d907a9163e1f283d28b1b08e408c83d507b20eb22c5c023001516261d2838f87de0e3a2c3c12d022d16161f283aa8b07000c1e2858187d60da22bfc019015915f62bb81ac8af70e841e4c3d9079115e60fb81de8aef0f041dbc3ef076d15d601e806900c115ce057857180060e3c1f783648adf00f4005456d87d60e722b5c26f0489) (q (ReplayFast.packedGroup 6 0x72c06b81ed05d60594276824d030606ae16d800907ae0efc11b81ab046907b613884be81af00e406b41e185d612cc03b84e681a7034c33d41cb8396006400984b902ca183420e41cb807212ec0b2866909c209340a1818386ea0ebc1ec413b82ca0f6206bc4e500ee12c2044c14d04e6022433c40d3829a09cc33c82150c42022605f8285011102ce1d3811880930eb42ff403d802604ea01cc03d097e01240f7807905ba0b9c01c84c902ca183420f826d0c06004c2ef839d048e02ca01cc03900920e140b280538c1a108201cc049070a07dc17581ef00f201f416e82db0832032c31580bf01ea05040e5801708b200e424080a300a60e6c1e180d701a618fc0f0816301b2133c1ac85db0caa060a0e5c04903de09b42f3413b839600a42f440b383c208f201cc0cb007202fa024c0490d35013603c8007019618ac05f818f01f6068c0d280ff027602ca024c39103de01240f6820f00f2132c01580a302ca0dec30680f50842030400981410c010126173802b009a0124003800909ba136c05181650c1a10740e5801304da17a4345858b030207cc22e809d00e10e4601e84be870b004c014839083df012427241ed85b600240f6403d809200f403c84e480d30374069403d899600f4096801900d1074e1b7811480d305941d4403d870a0f3c2664039800e01a401e81ef017600e401a81d301d507be034800903dd0f3e17a83cf070a14f21e7c3cf070a175c24a43cf870a1334026869f070b09c410c433185b20a6c12a823c858b15dc31c4271803219a210cc37709d1084e10c821305b103ce1388219038d0196162805e8093012403282e7097d01261c28331003201242c8820f01e50e16032837785c613b20f7c05d0d1e15d2079c2930c7618f204bc29307ae0f2c1a4404980920b9c032c1ef09d1012630780190a46175c24185d7002e00640f781a9097a115c07982e30cde000400380090ce618a41038289041e08dc1e783d106ee0e14028809700ca0274024460f8c1e1a6e26f85d709050a2e126828a8c1f183c198c1ef0d460b8c27442f785ee0cc2307c695028507be0f7860f09be07760fb81dc8c1f1a6c17586a283df175c0f784828baf0b6c004853283df1a6c175802b00fa1a8c118807b0c1e004c2eb41ab84be0a240e281ef039207cc0d545d78bae1082351c24d09d9183e16d80090d2a183c2fb469b8d3612fa350c1f70bd51a6e34d81f7003217aa34fc69709291a7603480488d3712fc26f82db001214cc34b848285eb07dc17a46998062070a17ac0dd05e9182e1c3809a8bd718642cd83c1039217aa1d3c053074d1056306841485170dcc0a1c3d7077e182a097c0a3005605941b783690b160e841d683850b66046408b809b01be050c145812e8d2f037400c802b00060da41c7856d0cfd199e16d80090ccd1a5601583728c8f0cfc0c9c1930c8d199e33186708ca7099c3334533871a085c32945058a6601e428244db898e01e426d4579852615e2299c4f900ee14ca266c4c905c613322cec1f70b39161e06e839f82ca16cc1cf858689d713ac17382e30981138627082eb0971053e0a7812e8d27059c06b44bb89b601dc25644a9895201dc25d44eb897a0bac275459d8526167431ec24d0c791a4600b845689cf139c17584ba8d1f0b2405344b7802a12da346c1650c191a2e0fe85e88d130934275460f83e60f5c30781ee8d0f01f403d44d389a601e4262460d8c56032c3064685803212d2282c0750a091a0e008857087b30f6406b468181ba0e541d0867f87de15fa2d3c1650b4d19f60b285368baf05241f945b382ca03521d5c0bf075602f217ac67d0b6618e417a85d68cfb0be4179857f047708ec1854635829a02fa1e9c29307a50b5e16b80388baf18d41dc4571805215c42eb466d82920cfa2efc67d0052177a0cac195014d0ea62c383a507520e3c2b680af07d6035a305c60b035d0f7e13781c4872307dc2e6415b82b60d1a17ec01905f908ae115820884770f7c1c841e1851208ec2e881e08cd3059406e85bb0282172a320c2dd0c81199e0e981c48c83098c309824083e307c43338640859b0b34167825c81d7055404740e581d603940d3436580f219a217ec38f076e0d9405781af05fa0cc230cc29303bd04561ca83ad015e030c30c81148cd305240904663855a0acc0f7465f855a0b621afc38f074a161a1a5c119069605041af83408b8f171c0f841ed83da194e32981f087a70f4c11b4633807e18ca1c5c1cd07150aae11082aa8c630054336415382a6197a2e4c2030b9117c617485f08c3f0c043344159808205622b5c0770ad5181e01f866282e70a0c318416182c205ca143c161050d0a16142861e865f0cbc303467d8026072c0d742d782ba023a155c2d505ae088c0dd81b905d2096a154c2ab059a0aa233dc14d018119e613981c48cef0cac1704675864e09b41224673860200fc10381ee8c670814011863303de0ed40dd46718c260b622c8c1c3038e072412f85908cdf19bc260463b8c760f42337c24d096d19b606d80ac8caf060432b466b85020242334c20303dd06060e28223038d04e60c08138863b0c74317437b86f6035a333c1ef044207c2332c01f0371198e10281ea8cc309b40e345c98c4a0af40f74159842e017a0a8c15902a202fa23fc295047108be01a803b045e1722079c0a308fd) (ReplayFast.packedGroup 6 0x7440e142bf857a086a0f5c253048607040f54243837206dc00382dd048507ae11e823f05ba17b20dfc1e903d60b6c00281be845b043c116427f84fe0ccc1a340a9857e02a218fc2db066d0c4e2d58106861b1894172861f076a0b2a140c593043e181a0c8c013002e102a048c1910151022e042808b05020242067c0cd019e069a12dc419025a108a0dac1b504b607120ddc2c10376088410e42b586d6035213bc21304ee1a6402f42b186060a120bcc125024216b40bd81a682ab071c15e81810482190432f410b842a0b6415a810a8253080c1728179036e00140e781cd0252187c16c82b102170c34189810b045902460aa8090863707441ef430f803e16d2184c32b04790c1e14b818285f7036c2fe863085e3036c1cf42d58b4a0d82168c2ff0b410b2e10185c2849709b42e8418d87aa0f241a44173865204820adc38302e6056c1254171831a05c2161c3230c210aee0ae827a85730524152c0bf0202030213ac0cd01ee02f211bc329067a08dc13c815a84b709d415a82d88323064404380a484b309642f9825a851f0c9c11e426784ce0a4c14a854e84cf154c14b854a84c30ec414b82950a41092e012865a8493001c05c41f18cc607c20f1c2af03c60a9a11bc32902920d02053c075014d017602e868f00c107c613a81f0843f0ab413a82bb05b1077e0fc81de843b06f40dd82750c9d06a610281ba830f0cac1984177857205da063c223018d050e00b84b6825f0c9c1b2412986021722089c01f07d902ce19085f0808705d4021800d002e004c0b28117022604a423b856f082a028c22380cb0c5602fc07a8141016504a60898117008600642914113808600340ba800b0026005c01f81130d1a1042089c043001a05d4005803f011b00643484043808601fe08b84de809f0c7c17f862e808b05f40b74043808a061c34a8043028609340278303060204bc2b3404f809e010c02286950286093418e85bd05d604bc25e404f808a1a540a1824d030e013c1818568809f010c0228695028609342608187025e1a2427883250c5901160ba81a9046201f403f8482808706a4118817500fa01fc0218303060202340c386690acd010e09480450056000c1c783690b32092412580a3043e050406080bf01ea030c1bc804f0afe02bc10e812b0226060c2c5828f00860b2a10fc02b02b30db42c285fe825307bc0d4823102ea01f403f84a7063a023633484a280ff16d41428041042e06ac07980f90606070c13380a7018e07540178158808b00ac1b3838100060e3c1b485990d2a0efc1eb80a30bbe17dc0f98237046a06bc1448261043e07a4107837900a203d407e80bd0182030c0a0857f015e01fc022812901190a8e07a81410c090a16020853284fb0f5409d427186de1a0207cc14b01f203020bac23103b605d401c8595007a13a418084de82eb076c01c809706ea09c4170832d02e909c604b837504e20bfc0bac4ef0c7e03d40ba80c084e300f4274423b8b4618fa119c02b06dd081e103830e83df006412681ee845308540e3409b8146026a09dc3ad074204ea10cc24d028507b61b983f9079617520f0c3250b51077608881db811201ea0e5c23b015906b6161836282eb05340a4807a81af0efc1e580d6829f05140d7403d829e00f403c84ca816b049c2b9403d89ca02d40a7803d003203742dd868107aa137c0d68697029205d424a41ad829e016a0d5c217038d064e06e85b8830f0a540b481838056028c305836c816b0a4c05a414f84e200f205ac1f7007a006405a820f03b60f041e383b70b1e06b43048238816b070c0e381c904be0eec31c40718c8e0cea02dc4b100ea132a01ec03d097d013615b8070807b013405a803900b6053c03a8007007203fc21084b109de180c0c1803c80b708c43438007007203fc0d4818700b6063e009842080b7001c07f848300b613fc214802701a5061e00482170a66070c1128303018f0b541688229054a07aa05ac04d097e137c149857903ee0f1c2c78007007203fc1188307035202d4063831b0b36061c12f81810cae0b4c167828304120a8c1788406830705ac14a830881a70db41b780d282eb002410b81c3038e097c0ba847f060615220bac2170b8e0e320a7c3030b3d03fe328862b01960dfc05f80b701fe063c078c151034d035e0fb85f481a716141d083e680a70cfc19d8193038d0136272803900f2034c25f8099099613bc0b4804d0026014a069c4bf00ee0c1c01c80070962137c0fb803d0842032c05ac0b7016a193405f80bd02a203fc078818f01c1016e02d80d302e90226044867b00b605d41648620809b00e403b800703520c9c13682e1038a071c0c081c9042a085c0f3823d048e09f40d7865705b20ee41df82550ada0ebc026869507ce13da026c04d0919026618186768073026401c80750961026604c84ca80b705d4044805b0cf502660c18099029e006409680d7052608cc08a414f8306026406b859d05ba0b6c274862d097d02660c180990032035c3508218822f0594149858d04be071c10782fb0b4a0f1204cc183007213ac0fb81ab03ba17ac30c824b002e0f1c1c385850b1e061c12f81c7041e0a4c0b282fb0132053c08b41ab83c212a20c1c0d703da09340e581ab02ca060a0e5c0d703da09340e582dd05b6137431684b9003207be09685a7028507b61bb84e90397))) (q (q (ReplayFast.packedGroup 6 0x412121c2b501ba02be06d80ae8153036c0544241805613fa11fc23f082600ac213423f804e00a424242398896065423c422b8032134210fc545009e151a054c12d043d022e00c801508e50216195856b04de0a7c1208085011619ac0ce80a884530c9416842278086143a030c00100c106a60d48456844304b40b2821f86be02c210ec26b059a08f2108c2a10ce9024e059809304da19840c0815701ce0fda106c0010b61035609780d480d30e541d080ad07d601a2102c07501e1080601481ec83ff0cac09341f182ea03c20efc18b0796077a0e9c12d0022074a08ac12d0466045201cc32705a60b3c153803883d70c9c01c8343045506ce059826d064e024c0e28181038e055c14d81b303d604920ddc03d01dd053e00c83730b060efc144814e82a3007c2fc81d10376070a059c26d0165049e137856b00ee0d22055c127015503560a4832901aa02fc15c81890b2a03440d0815102be05c408f41e781aa1652078c329029203c20e7c2490d0105c619e835102e102ce0f380b3012608740e340e98642013c074823c839b0d3c19d40ef864e0d62066c0ef030900de16b803680d70884327403580d6033401a41bd81b6189a0dbc2c70435024606e80db08dd0216048808482af0cec0ab83408363007c2df832303a217e4000821101060af2092c22307ed01ce03981248047008c01f830c82070c9c0814073849e073c0398641036d04960e68133037a049410a81b0839b048c16d82df0bde093c12981c5039a08a416c41b3864e088433a823d000206cc03041e985360c220f3c257064208f20e0c245047e0c8416641bf803e002a091c1bf04d2098c0f382110382048c0928242837f0d5c134826303ce048c09281be837b04cc09281e8809b013401185268373089c1914109803e07440cf85e500e606e410682dd0211067e0e6866504420d5a039c007000206f2031c05f00e618740cf806283cf08040ff41cb860204a41018133043e187c0f4800503820b2a0d8c1eb05b106a600a800f082d049614e812482d705ac33e40c5818a096a0c6c18d002a003c216418d88d2004420740ab81ba0e64055418b81b60e5c1ba867e8157037405540af815e035423840af815e062c23d82dd05b618b400c846a815f02bc0c5c47b05ca11d2057c0af08f60b8c23e4103865a0cea057c103025a02bc2f083a505fa09340aa8478815f17740c58247015d062e0c581a9015f040c0c6812d015e0e4c1f282f68353093422f418d825a02bc1ca83bd0c6e0fec23c82470317000416e826d0481040e16e82db08f618b4235405580020074005403b800a00ec01a8055020617120aac00104da05520bcc01b0a4d04861b48373073a0efc0d840f181e204820b7c18b033605ba02ec19f00b903560a482a500020b740bc8151024101360008007001208142c981a901aa17042df8613039a085c10a804d05b10356000863303ce0a0201cc25104ca08f2000c03905da000425f4093839e098c0e24081852206341d083ad05aa1a4a02dc1170a4500061a9807909ca00e41b584210bf207440e182c1065e03741a98079000e0aac03a82e90b36000402d84df00720b9417680070bae199c34d80a50372028c10280ef07f90006174832f00720dac21081d10bf2097c02d835300f20b6c003800905e60be400081f30372184c12c82ad03e2137a000c0dd05ba0c2c0e583dd07c20f8c000838107aa0e5c1ba823901560354049812702c61854040436b85d2016c0088571065d0d9e2e7839507420fbc056405d821a0172164c011002a1032052c643014a0b240e3415d82ba19621b0c2950a860a5c29c429585260a5429f435385d2132a0e9c02703a50d360ce80d085d30cbc01c82e90b0e13b2197c03905ca13a214cc1c305820aac10d40e181ba038201cc03909ad019600481c700ca017a092c29905b103c6078812481c703dc09a80e28313007c2fc81d1055606240e142ab85560d5a18fc32d0681068e14181a2846f052411b419180320642094c30102510b0e00c81ae8353008c0d440ff803a03fa157c32706c10876157821c820b041405e42bd8b6a002c01b803f00d9078e15e81e281bf037c06d80dd08a50a8e24e849703f2114a0bdc19703160d4a097c12f029205ea09ac14b028e069a098c131026a069a0cac01b0add037e22880df0915018600381890389017e02f819500c1092600885d884570d3418f41ff83fe0b620d6c1e9043e071a0bdc0f1065d04ce108835681e305ec2d682a501e1048e134825305b1011e0048007008e08ac025411b817e0a8c05e40e381f20a940d340e182ce17ea00bc0e1002e004c20440e18836003c22d40bb81c2065c19480c901760d8c0d682cf029219b41a382eb026e092416140bb8176065c15c836a8177065c064832901c202ec09981a701c6052409240e382360a9205dc11f024602ec1b340e1832e032407180e107b60f341948149023d0dae0b680c9034d0d9e003861a8503071c1ab828086cb00140dc81e503850d86003835984da09141a4c241067f071c0c082bd055a19c2083c18b020d087615e822105b10626160821c816f062405c8645016d0cde18183e8858b07e41624331825a005406d858882c30c0c1f8408784e605340438161067d055616e815504890cb60e3818107ed068e13c81c48337066c0d180fa8647) (ReplayFast.packedGroup 6 0x712028c05300ba014403580ff05d60b9c049405180a6014402e806b02ea0654149851703be11c2035c05300cd017629a8053822e014c03580510036077401681650236030c00d852905f608e2029c68d00ba006c29482f50ac50146028806b00e2014c028807701fe0bac049c5450b3a151a03bc0530a6901c6029806680d70b9c07f40538d1a0146029801b00a20d840358067011201c424384f300561a140f64071811200640f682410929019e00d854080a3014c03581170036128400d82a900a2098429581690112029427a80a3027e0ffa028c0510112006400d806702d20c1c2574067803614340b2818280a3006c14b80890a1a006401583690b320db41c382330742028c146802d0b9a07e40fa81d906f2014407e806706fa05942d98597013e0252035c01b00a6099c02e85350112025c1c484990ab605a404d850680a701c4029808900d6145c02184f680e3014c03580190112045c24a84ff00561a541e980d7049a087a035c053022e14d2029c01b0a52006c2a080890036017400c805301ae128434a850a80a7006c00c808900a6013c250850b022a159202ec01b0aa1014e11385628037006c13681c50cc203cc193805d00d601c414180530166195a035c32702aa0b8413681c50366195c3098283039a08f2029c15700a60d1a02ec01b0cc2194c109832702aa0b84077807900120abc13681ab038a060407980f904ea03fc116805d034201ac0388305068e0d7412a828f0672078c09c831080d70c9c17f81e9030e0d6c15b806b027a055c34e83510199017609a80cf017d00f607b805d017900e61808284803700e401e80770035014e0ce836280370c9c136801b038a0554029818101fe068c0ea40778072026401c8001042100e6049803880e70dc41d682d48073028401c801b803600f4049801a807b048c03981c5038e08541c5401b825e0abc00d403581b616ec0a086268037006c26b80ef000200f419382e1060213a200dc0350a46037c03b80b70002006c01a826d064e014c33081c503020b8411682870346039c0e482bf060a06dc32b8157041608f419982470622036411780c3062a134200dc0df006a08c425d80b7027e037c03b8001006a09b40e281c703020724073821b057e0b3c193805302060c7c170823d0cae0a1c19a83450666052c18282470036069c0728185013a148c115849f0056028c34a858b077e0b0c0b540df84da070205bc0a106060cac0aa82e0814303bc000832b006a0b8417f808d8a9a00f42af406f854a02fc1a68622808f057413d4045831e135a01ac12f006a0114023806f0366005a037c04704da01141958035001a075c329815500de07140c081c7053607a40738125011a040412e831f066a0ccc05b8354808f075c02280470366075c136866103020642009c51d002610ca023c26d0656194c2fc80ef038a06040e381e1053607a407381250202097418f833306aa04740bf817d008d021620c80110969003e230800f084101be0428035001a075c0e88109049e00dc0dc808500de069408686170765011601a81d704da024c022815501de071c10780ff064e08c405084d302b61362050c0190d0a056c261404583ae024c193826d006a0284022824b02b502860c784d881270c9c049408d8286023422d404b80960064009842a809714540088434808b063c2624035825e075c074832b04da03bc15781b30cc205540c0800903c20b8407580e7057e00d40db831f041204041848657028e052c13f80ff06aa058c050816f008a012c05e80c30242037c09381bb056a1222093c1d70366198410780ef03c20a8c2bd412182aa075c13681810cc20cac17081b7057e06cc075803501ce0c7c0a38101061209fc1aa80ef00120abc0a5804503c20824050804b02c6195c07f814103fe049c2a281bb024213e2093c1b303fe049c0dd8119075a08cc283412782aa09b40d9865701fe03bc0f085cb0a5a036c23d4121865600ac119812100d21452075c1c70302086c15f82cd061103a60eb826d064e19840e28181041e07240db83410676051c141834701660514075858102b60f0424883b7037606bc074849281d709b40e2832703ae19840c081b706760a0c1a08147068e02cc32b812701d6052c01c81c9041e123c24d82c503761154252801b01ca0c6409a835d0bc50516136832703ae19840c081b7067607141418341028e0d1c05980390392083c093814f03d614dc2808519005605120f5c1d701de0c9c13681c503921984107812704620a5c2c08583078200ac1db850509e606ec16184fd01d3091c07380e8829f09b419381d70cc206040db833b038a0a0c1a08147068e02cc107815b09b209b419381d70cc206040db833b038a0a0c1a08147068e052c01c81c9041e049c0dd857d03f207cc0a780e7045a03a4123827f035e0c441df80e50d2a119a0a7c5110a5e00ac0a7415b852e16040b483c70b0a0fd41a5403984da06040e2815501fe056c059803903a9056e1368181038a1984193826d00a6086c15f815b0205064632b82cf0435021603b831b010905161b98583077e0a240a282c280d30374034417185be05c2081c32704390406136810280bb040402e403584a207aa00dc01b006906360c8818c83c300040f0410b8446042a0e0c1c703020afc0e0821a824300f4090422d845a)) (q (ReplayFast.packedGroup 6 0x120c0068003000a08142854005800a0064001802b0652052415c80c1017e03ec06185ad00150036002817501e2000a002c00509ad002e05a811e800b0354001c4bf0996120c00180050016059c0068011004e0924039400d80a6001402884468017014c27140058006006c002801903ba13bc005817900d6006c0ee8179003200cc02180348017018c0a0816702320eb41248420800b006c277800b001a00142a8400d82ce01b4002800d0602015c2ac812d05e217ec23a80d9007e0834103400d82ce155406e80e10b9604ac0a080c1054a188c0cd85ad032e03b42008403062e05dc03b400b80c605040b381190b9606f41d680dd0492113421f802308210016329804d0bf209cc00540038006003428b4003801a1254001804f001a001400981d700a2012c044823f06de01a42644013809e15140098051086e14c4025802704e1004e0b08001005e00cc0bc803d09fe00ac009402f8096022411f801384e214d2002c01b00ba000c031804f001a053403285448007120c00680670006003402381d700a210ea001c00d00ce003424a800d000614f40068005064a078404385350032151c27f802b0515001617f813305ca01641018129000a170c30980608007003429e800d0cba0bbc192865d0002021c00d805d009a0b2411f809100060e3c018400d801a006c0ee400d8906007c024800d00a2004c017804f022e00dc013851b031e005201bc42d085e10c40c781f70b9a02240158424805f0034028802f004e045c28d818f06e6146c10c8524805f014408b842e802701240068051005e00dc0278012805f01440178037849204ea017c05300bd004e08b80390cd21112006c01b001a14a4006801b002605e4045855108f2036c1108565009e05842b1868103fa062c1de8639006e0f8c0cc40138036004c02785510896073c2b140138036112c0e98564801b0034009851d008600cc27b4013802610cc013801586de04ea006c05b02f20054020816102f200342ee8036802b016c0bc84ed03de11d400a8165005d016e03884208093007c00d805d0092016c037807184920eb403181410bfd01be02984468093006c02e804d066e018c0a0804903520044037404980c6050419b804d009210cc0138158809301bc124804880df113c198841080c701bc0604061821606b202fc01b087a110c0f7844880bb0184028403d80320054236403782ca090a006c165032602bc2e54009803e002400682ff03ce0024006804f056212fc01b803d00a6132a01ec53d03de158201bc009001a00dc11480530a6900de00482b1001a08a42a6400d803e00dc006803d02ea135201ec00d01e2132400482b1001a014c26e400d80120ac401b8089007a003404680010b5e0c9402f814900ba030405f811f01ea030c055405f82ea014408b804b09f215c421a400d801a002401e82f50562137a006c05f006e002415880f100a2003401e808900d2014c21a85cf09f1017e01b80090562153201ec03700be00f4296405f82ea147201ec03d00c607dc01b8009056203c4028800d0112173402f842b005213ca031c0370a3900f600482b10a4500de00f80d5006e014c2a2803700c600f406a8053011200040c4806588761a0c27f403780120354158853d0012018c01e82b10abe00040c48009056200dc223403d80c60e8c03280d501120024158805100e20b24048803d09fa0d9c21c403d80120ac4028803d081a1a0c23140718a7610dc34184fa80cb002403182b1022201440298089088e157c341850880c7017c06a851680bf0024158805a80bb052406080bf02da05c40af80e2807b00540fd80690792186201cc019002210f2018c0ad018a02c2017c559015211d2004c01f00ba00bc0048031007201d401e80f301f2079c0a4832906c60c1405f833d0682057c32480f9029202fc0af81a704f201d415d80c101e6029c1948001000e002409885d306ba01b4068810706220ce41598276807305d413380890072014402f84f90a62012c100843480bf04ec08b843d0b9e140a01cc1750a361454040851e806300bc0048217006201d40388064806300bc10b81c30356097c01c805d02ea017c0448065006201dc29a403182ea05ac29b8557006e0eac018844080bf05d428a80770a3d017606a81db005d010600c801508e900d623280350a2500be00f80f1097e00bc02880890082131c20c8085052a080425540418276045c20e85cf095900be2da8041042e070c063808901e6017c031802f00b901de23f85b707a205042b6823a80d700d423c4063842e0104035804d00c501c610b81c301aa052405f803100b90186099806b03a20c0c0c481c503860b74160806103ca0d940d881b5018205ec311406d820a043c18c406b82a20004187406183a201840df405d8386031c11240598396187c19f8128801b00342b7818c80af0c0418e4053822e007a023c02700220dcc04b403783260504202401f80361392005c01f00360624000800b03a207141558037008e01b2019c6790c6a0534019864a80a3014429e805903a2015c029805903a217e40e1825f00ba091c13e823480bb0b040cf821a80b30164028853c80b30144029854d00860224284405380a2006c2ae405180a2014c0e88057803606240e281c3000206fc02c80570182020c08940538036014400f81d10532) (ReplayFast.packedGroup 3 0xb0996006c0018111000a108406580090c560fcc000801d000e00ec0a9807d0ca6023a002c01b0006001401282ed005a007c04484b10052003400780d2801b013403f4005800a00340138482801b00b40228014800b00b40028029000f022425840058036000c003801700290006000800480170004078400780420006044801b00f601e400180010292002a000c0c9065205240b980bf023e001c00083130171002e09b823701760302004c05501fd00160bc80508007002400180d50006002c002812f0a51002e002800303e21472002c003025e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11855 : (runProg 5 (evenMask 217) (s11855,get4 s11855 0) p11855).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 54] [15] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 54] [63] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h9 h10 h50 h51 h55 h57 h67 h74 h77 h83 h85 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u16 := (R (R (R (R Z6217 u10 10) u55 55) u74 74) u119 119)
  have u80 := (R (R (R (R Z6218 u10 10) u55 55) u74 74) u119 119)
  have u64 := (R (R (R (R Z6219 u10 10) u55 55) u74 74) u119 119)
  have u128 := (R (R (R (R Z6220 u10 10) u55 55) u74 74) u119 119)
  have u13 := (R (R (R (R (R Z7198 u10 10) u55 55) u74 74) u77 77) u119 119)
  have u21 := (R (R (R (R (R Z7234 u10 10) u55 55) u74 74) u85 85) u119 119)
  have u52 := (R (R (R (R (R Z7279 u10 10) u55 55) u74 74) u116 116) u119 119)
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u59 := (R u52 (R u51 (R u49 Z2577 49) 51) 52)
  have u35 := (R u52 (R u51 (R u49 Z2578 49) 51) 52)
  have u99 := (R (R (R (R (R Z7261 u10 10) u35 35) u55 55) u74 74) u119 119)
  have u123 := (R (R (R (R (R Z7288 u10 10) u55 55) u59 59) u74 74) u119 119)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s11855 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1955,Z5460,(R u1 Z3 1)⟩,⟨(R Z538 u9 9),(R u112 Z2281 112),(R (R Z7042 u10 10) u74 74),(R Z538 u9 9)⟩,⟨(R u96 Z1232 96),(R u113 Z2713 113),Z7352,(R u96 Z1232 96)⟩,⟨(R u96 Z1556 96),Z3424,(R u96 Z1556 96),(R u96 Z1556 96)⟩⟩,⟨⟨(R u65 Z67 65),(R u112 Z2058 112),(R (R (R (R Z6760 u10 10) u55 55) u74 74) u119 119),(R u65 Z67 65)⟩,⟨(R (R (R Z720 u74 74) u77 77) u80 80),Z2338,(R (R Z7154 u55 55) u119 119),(R (R (R Z720 u74 74) u77 77) u80 80)⟩,⟨(R Z1304 u81 81),(R u113 Z2927 113),Z7539,(R Z1304 u81 81)⟩,⟨(R u96 Z1648 96),Z3524,(R u96 Z1648 96),(R u96 Z1648 96)⟩⟩,⟨⟨(R u65 Z233 65),(R Z2133 u97 97),Z6847,(R u65 Z233 65)⟩,⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R u112 Z2432 112),(R (R Z7212 u10 10) u74 74),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1360,(R u123 (R Z3051 u115 115) 123),(R (R Z7714 u55 55) u119 119),Z1360⟩,⟨(R u99 Z1796 99),Z3661,(R u99 Z1796 99),(R u99 Z1796 99)⟩⟩,⟨⟨(R Z349 u67 67),Z2193,(R (R (R (R Z6913 u10 10) u55 55) u74 74) u119 119),(R Z349 u67 67)⟩,⟨Z1133,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R Z7269 u10 10) u74 74),Z1133⟩,⟨(R u96 Z1458 96),(R (R (R Z3236 u55 55) u59 59) u64 64),(R (R Z7812 u55 55) u119 119),(R u96 Z1458 96)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z3816,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1971,(R (R Z6714 u10 10) u74 74),(R u65 Z28 65)⟩,⟨(R Z563 u67 67),Z2295,Z7085,(R Z563 u67 67)⟩,⟨(R u96 Z1241 96),Z2754,(R (R Z7373 u55 55) u119 119),(R u96 Z1241 96)⟩,⟨(R u96 Z1599 96),Z3449,(R u96 Z1599 96),(R u96 Z1599 96)⟩⟩,⟨⟨(R u1 Z90 1),(R u112 Z2067 112),(R (R Z6775 u55 55) u119 119),(R u1 Z90 1)⟩,⟨(R (R Z774 u77 77) u80 80),(R Z2346 u77 77),(R (R Z7174 u10 10) u74 74),(R (R Z774 u77 77) u80 80)⟩,⟨Z1309,(R u123 (R u113 Z2934 113) 123),(R (R Z7548 u55 55) u119 119),Z1309⟩,⟨Z1712,Z3557,Z1712,Z1712⟩⟩,⟨⟨Z295,Z2138,Z6860,Z295⟩,⟨(R u83 Z1017 83),(R u112 Z2436 112),(R (R Z7243 u10 10) u74 74),(R u83 Z1017 83)⟩,⟨(R u123 (R u83 Z1401 83) 123),(R (R Z3130 u53 53) u57 57),(R (R Z7729 u55 55) u119 119),(R u123 (R u83 Z1401 83) 123)⟩,⟨Z1818,Z3668,Z1818,Z1818⟩⟩,⟨⟨Z380,(R u99 Z2226 99),Z6949,Z380⟩,⟨Z1139,(R u113 Z2556 113),(R (R (R (R Z7283 u10 10) u55 55) u74 74) u119 119),Z1139⟩,⟨(R u13 Z1485 13),Z3321,(R (R Z7850 u55 55) u119 119),(R u13 Z1485 13)⟩,⟨(R Z1918 u97 97),Z3847,(R Z1918 u97 97),(R Z1918 u97 97)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u99 Z2004 99),(R (R Z6727 u55 55) u119 119),(R u1 Z38 1)⟩,⟨(R (R Z617 u74 74) u80 80),Z2312,Z7118,(R (R Z617 u74 74) u80 80)⟩,⟨Z1254,Z2784,Z7391,Z1254⟩,⟨(R u96 Z1604 96),Z3491,(R u96 Z1604 96),(R u96 Z1604 96)⟩⟩,⟨⟨Z186,Z2083,Z6801,Z186⟩,⟨(R (R Z908 u17 17) u50 50),(R u112 Z2377 112),(R (R (R (R Z7184 u10 10) u55 55) u74 74) u119 119),(R (R Z908 u17 17) u50 50)⟩,⟨Z1337,(R (R Z2970 u50 50) u57 57),Z7689,Z1337⟩,⟨(R (R Z1737 u33 33) u50 50),Z3566,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩⟩,⟨⟨(R Z322 u5 5),Z2165,Z6887,(R Z322 u5 5)⟩,⟨(R Z1041 u116 116),(R u112 Z2474 112),(R (R Z7249 u10 10) u74 74),(R Z1041 u116 116)⟩,⟨(R u96 Z1440 96),Z3146,(R (R Z7750 u55 55) u119 119),(R u96 Z1440 96)⟩,⟨(R u99 Z1848 99),Z3701,(R u99 Z1848 99),(R u99 Z1848 99)⟩⟩,⟨⟨(R Z404 u80 80),(R u123 (R u99 Z2232 99) 123),(R (R Z6988 u55 55) u119 119),(R Z404 u80 80)⟩,⟨(R Z1145 u85 85),(R u52 (R u51 Z2633 51) 52),(R (R Z7291 u10 10) u74 74),(R Z1145 u85 85)⟩,⟨(R (R Z1516 u77 77) u85 85),Z3326,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R Z1923 u97 97),Z3868,(R Z1923 u97 97),(R Z1923 u97 97)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u99 Z2021 99),(R (R Z6753 u10 10) u74 74),(R u1 Z45 1)⟩,⟨(R u13 (R (R Z643 u5 5) u9 9) 13),Z2326,(R (R Z7133 u55 55) u119 119),(R u13 (R (R Z643 u5 5) u9 9) 13)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z2891 u116 116) u119 119) u128 128),Z7521,(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),Z3517,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩⟩,⟨⟨(R Z190 u67 67),(R (R (R Z2109 u9 9) u33 33) u57 57),Z6834,(R Z190 u67 67)⟩,⟨(R Z934 u81 81),(R u48 Z2407 48),(R (R Z7207 u10 10) u74 74),(R Z934 u81 81)⟩,⟨(R Z1354 u74 74),Z2997,Z7705,(R Z1354 u74 74)⟩,⟨(R Z1760 u97 97),Z3635,(R Z1760 u97 97),(R Z1760 u97 97)⟩⟩,⟨⟨Z342,(R Z2184 u74 74),(R (R Z6906 u10 10) u74 74),Z342⟩,⟨Z1095,(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R Z7256 u10 10) u74 74),Z1095⟩,⟨(R u96 Z1450 96),Z3156,(R (R Z7763 u55 55) u119 119),(R u96 Z1450 96)⟩,⟨Z1873,Z3756,Z1873,Z1873⟩⟩,⟨⟨(R u65 Z452 65),(R u112 Z2274 112),(R (R Z7018 u55 55) u119 119),(R u65 Z452 65)⟩,⟨(R u83 Z1191 83),(R u52 (R u51 Z2638 51) 52),Z7343,(R u83 Z1191 83)⟩,⟨(R u32 Z1533 32),Z3385,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z1931,Z3880,Z1931,Z1931⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z1956,Z5463,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z548,(R u112 Z2285 112),(R (R (R (R Z7049 u10 10) u55 55) u74 74) u119 119),Z548⟩,⟨(R u96 Z1235 96),(R u113 Z2724 113),Z7354,(R u96 Z1235 96)⟩,⟨(R u96 Z1558 96),Z3434,(R u96 Z1558 96),(R u96 Z1558 96)⟩⟩,⟨⟨(R u65 Z68 65),(R u112 Z2061 112),(R (R Z6761 u10 10) u74 74),(R u65 Z68 65)⟩,⟨(R u13 Z735 13),(R Z2343 u77 77),(R (R Z7163 u55 55) u119 119),(R u13 Z735 13)⟩,⟨(R Z1305 u81 81),(R u113 Z2928 113),(R (R Z7542 u55 55) u119 119),(R Z1305 u81 81)⟩,⟨(R u96 Z1649 96),Z3525,(R u96 Z1649 96),(R u96 Z1649 96)⟩⟩,⟨⟨Z261,(R Z2134 u97 97),Z6856,Z261⟩,⟨Z989,(R u112 Z2433 112),(R (R Z7214 u10 10) u74 74),Z989⟩,⟨Z1363,(R u123 Z3081 123),Z7717,Z1363⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z3663,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩⟩,⟨⟨(R Z352 u67 67),(R u99 Z2217 99),Z6921,(R Z352 u67 67)⟩,⟨Z1134,(R u113 Z2553 113),(R (R Z7271 u10 10) u74 74),Z1134⟩,⟨Z1466,(R (R Z3261 u119 119) u128 128),(R (R Z7823 u55 55) u119 119),Z1466⟩,⟨Z1899,Z3817,Z1899,Z1899⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z1972,Z6717,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R Z564 u67 67),(R u13 Z2302 13),Z7090,(R Z564 u67 67)⟩,⟨(R u96 Z1242 96),(R (R Z2757 u50 50) u53 53),(R (R Z7379 u55 55) u119 119),(R u96 Z1242 96)⟩,⟨(R u96 Z1600 96),Z3452,(R u96 Z1600 96),(R u96 Z1600 96)⟩⟩,⟨⟨(R u1 Z99 1),(R u112 Z2071 112),Z6795,(R u1 Z99 1)⟩,⟨(R (R Z905 u17 17) u50 50),(R Z2347 u77 77),(R (R Z7177 u10 10) u74 74),(R (R Z905 u17 17) u50 50)⟩,⟨Z1312,(R u113 Z2936 113),Z7551,Z1312⟩,⟨(R (R Z1733 u33 33) u50 50),Z3559,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩⟩,⟨⟨Z298,Z2141,(R (R Z6865 u55 55) u119 119),Z298⟩,⟨(R u83 Z1018 83),(R (R u48 (R Z2471 u16 16) 48) u64 64),(R (R (R (R Z7244 u10 10) u55 55) u74 74) u119 119),(R u83 Z1018 83)⟩,⟨(R u123 (R u83 Z1404 83) 123),(R (R Z3131 u53 53) u57 57),Z7741,(R u123 (R u83 Z1404 83) 123)⟩,⟨(R u52 Z1834 52),Z3670,(R u52 Z1834 52),(R u52 Z1834 52)⟩⟩,⟨⟨Z391,(R u123 Z2227 123),(R (R Z6955 u55 55) u119 119),Z391⟩,⟨Z1141,(R u113 Z2557 113),(R (R Z7284 u10 10) u74 74),Z1141⟩,⟨(R u21 (R u13 Z1486 13) 21),Z3322,(R u21 (R u13 Z1486 13) 21),(R u21 (R u13 Z1486 13) 21)⟩,⟨(R Z1919 u97 97),Z3854,(R Z1919 u97 97),(R Z1919 u97 97)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u99 Z2010 99),Z6737,(R u1 Z39 1)⟩,⟨(R u13 Z634 13),(R u13 Z2313 13),Z7123,(R u13 Z634 13)⟩,⟨Z1255,Z2785,(R (R Z7394 u55 55) u119 119),Z1255⟩,⟨(R u96 Z1605 96),Z3493,(R u96 Z1605 96),(R u96 Z1605 96)⟩⟩,⟨⟨Z187,(R (R Z2105 u9 9) u33 33),(R (R Z6802 u55 55) u119 119),Z187⟩,⟨(R Z930 u81 81),(R u112 Z2385 112),(R (R Z7185 u10 10) u74 74),(R Z930 u81 81)⟩,⟨Z1338,Z2984,Z7690,Z1338⟩,⟨Z1749,Z3613,Z1749,Z1749⟩⟩,⟨⟨(R Z326 u5 5),Z2167,Z6896,(R Z326 u5 5)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R u112 Z2477 112),(R (R Z7250 u10 10) u74 74),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u96 Z1444 96),Z3153,Z7753,(R u96 Z1444 96)⟩,⟨(R u99 Z1853 99),Z3703,(R u99 Z1853 99),(R u99 Z1853 99)⟩⟩,⟨⟨(R Z405 u80 80),(R u123 (R u99 Z2235 99) 123),Z6994,(R Z405 u80 80)⟩,⟨(R Z1146 u85 85),(R u52 (R u51 Z2634 51) 52),Z7309,(R Z1146 u85 85)⟩,⟨(R (R Z1517 u77 77) u85 85),Z3327,(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,⟨Z1924,Z3869,Z1924,Z1924⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z2027 u119 119),(R (R Z6754 u10 10) u74 74),(R u65 Z62 65)⟩,⟨(R u13 (R (R Z644 u5 5) u9 9) 13),Z2327,Z7136,(R u13 (R (R Z644 u5 5) u9 9) 13)⟩,⟨Z1283,(R (R Z2892 u116 116) u128 128),Z7523,Z1283⟩,⟨(R u96 Z1643 96),Z3519,(R u96 Z1643 96),(R u96 Z1643 96)⟩⟩,⟨⟨(R Z191 u67 67),Z2122,(R (R Z6835 u55 55) u119 119),(R Z191 u67 67)⟩,⟨(R u83 Z967 83),(R u112 Z2428 112),(R (R Z7208 u10 10) u74 74),(R u83 Z967 83)⟩,⟨(R Z1356 u74 74),(R u123 (R Z3046 u115 115) 123),Z7707,(R Z1356 u74 74)⟩,⟨(R Z1761 u97 97),Z3637,(R Z1761 u97 97),(R Z1761 u97 97)⟩⟩,⟨⟨Z346,(R Z2185 u74 74),(R (R Z6907 u10 10) u74 74),Z346⟩,⟨(R u21 Z1101 21),(R u113 Z2507 113),(R (R Z7265 u10 10) u74 74),(R u21 Z1101 21)⟩,⟨(R u96 Z1452 96),Z3194,(R (R Z7765 u55 55) u119 119),(R u96 Z1452 96)⟩,⟨(R (R Z1892 u33 33) u53 53),Z3759,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R u112 Z2275 112),(R (R Z7027 u55 55) u119 119),(R (R Z455 u74 74) u77 77)⟩,⟨(R (R Z1198 u85 85) u119 119),(R u52 Z2647 52),Z7345,(R (R Z1198 u85 85) u119 119)⟩,⟨(R u96 Z1546 96),Z3388,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z1934,Z3881,Z1934,Z1934⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1957,Z5807,(R u65 Z20 65)⟩,⟨(R Z560 u67 67),(R u112 Z2286 112),Z7057,(R Z560 u67 67)⟩,⟨(R u96 Z1236 96),(R (R Z2731 u85 85) u119 119),Z7355,(R u96 Z1236 96)⟩,⟨Z1570,Z3445,Z1570,Z1570⟩⟩,⟨⟨(R u65 Z71 65),(R u112 Z2064 112),Z6765,(R u65 Z71 65)⟩,⟨(R (R Z772 u77 77) u80 80),(R Z2344 u77 77),Z7166,(R (R Z772 u77 77) u80 80)⟩,⟨(R Z1306 u81 81),(R u123 (R u113 Z2930 113) 123),Z7543,(R Z1306 u81 81)⟩,⟨(R u96 Z1652 96),Z3553,(R u96 Z1652 96),(R u96 Z1652 96)⟩⟩,⟨⟨Z263,(R Z2135 u97 97),Z6858,Z263⟩,⟨(R u52 Z1005 52),(R u112 Z2434 112),(R (R Z7238 u10 10) u74 74),(R u52 Z1005 52)⟩,⟨(R u83 Z1388 83),(R u123 Z3082 123),(R (R Z7723 u55 55) u119 119),(R u83 Z1388 83)⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z3665,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩⟩,⟨⟨Z353,(R u123 Z2218 123),(R (R Z6928 u55 55) u119 119),Z353⟩,⟨Z1137,(R u113 Z2554 113),(R (R (R (R Z7274 u10 10) u55 55) u74 74) u119 119),Z1137⟩,⟨(R u21 (R u13 Z1483 13) 21),Z3317,(R (R Z7827 u55 55) u119 119),(R u21 (R u13 Z1483 13) 21)⟩,⟨Z1901,Z3823,Z1901,Z1901⟩⟩⟩,⟨⟨⟨Z35,Z1974,Z6720,Z35⟩,⟨(R (R Z591 u10 10) u16 16),(R u13 Z2304 13),(R (R Z7091 u55 55) u119 119),(R (R Z591 u10 10) u16 16)⟩,⟨(R u96 Z1244 96),Z2781,Z7382,(R u96 Z1244 96)⟩,⟨(R u96 Z1602 96),Z3454,(R u96 Z1602 96),(R u96 Z1602 96)⟩⟩,⟨⟨Z141,(R u112 Z2073 112),Z6796,Z141⟩,⟨(R (R Z906 u17 17) u50 50),(R u112 Z2375 112),(R (R Z7180 u10 10) u74 74),(R (R Z906 u17 17) u50 50)⟩,⟨Z1316,(R u113 Z2937 113),(R (R Z7557 u55 55) u119 119),Z1316⟩,⟨(R (R Z1735 u33 33) u50 50),Z3560,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩⟩,⟨⟨Z300,Z2144,(R (R Z6874 u55 55) u119 119),Z300⟩,⟨(R u83 Z1021 83),(R u112 Z2472 112),(R (R Z7245 u10 10) u74 74),(R u83 Z1021 83)⟩,⟨(R u123 (R u83 Z1406 83) 123),Z3139,(R (R Z7744 u55 55) u119 119),(R u123 (R u83 Z1406 83) 123)⟩,⟨(R u99 Z1845 99),Z3697,(R u99 Z1845 99),(R u99 Z1845 99)⟩⟩,⟨⟨(R Z401 u80 80),(R u123 (R u99 Z2229 99) 123),Z6982,(R Z401 u80 80)⟩,⟨(R Z1143 u85 85),(R u113 Z2558 113),(R (R (R (R Z7287 u10 10) u55 55) u74 74) u119 119),(R Z1143 u85 85)⟩,⟨Z1499,Z3323,Z1499,Z1499⟩,⟨(R Z1920 u97 97),Z3861,(R Z1920 u97 97),(R Z1920 u97 97)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u99 Z2014 99),Z6740,(R u1 Z41 1)⟩,⟨(R u13 (R (R Z639 u5 5) u9 9) 13),(R u13 Z2314 13),(R (R Z7124 u55 55) u119 119),(R u13 (R (R Z639 u5 5) u9 9) 13)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z2786,Z7512,(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u96 Z1606 96),Z3495,(R u96 Z1606 96),(R u96 Z1606 96)⟩⟩,⟨⟨(R Z188 u67 67),(R (R (R Z2107 u9 9) u33 33) u57 57),Z6829,(R Z188 u67 67)⟩,⟨(R Z932 u81 81),(R u112 Z2386 112),(R (R Z7204 u10 10) u74 74),(R Z932 u81 81)⟩,⟨Z1340,Z2988,(R (R Z7693 u55 55) u119 119),Z1340⟩,⟨Z1752,Z3614,Z1752,Z1752⟩⟩,⟨⟨Z329,Z2168,Z6900,Z329⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R u112 Z2478 112),(R (R Z7252 u10 10) u74 74),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R u96 Z1445 96),Z3154,(R (R Z7759 u55 55) u119 119),(R u96 Z1445 96)⟩,⟨(R Z1870 u116 116),Z3704,(R Z1870 u116 116),(R Z1870 u116 116)⟩⟩,⟨⟨(R u65 Z446 65),(R u112 Z2269 112),(R (R Z6997 u55 55) u119 119),(R u65 Z446 65)⟩,⟨Z1148,(R u52 (R u51 Z2635 51) 52),Z7313,Z1148⟩,⟨(R (R Z1518 u77 77) u85 85),Z3328,(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,⟨Z1925,Z3870,Z1925,Z1925⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u48 Z2039 48),(R (R Z6756 u10 10) u74 74),(R u65 Z64 65)⟩,⟨Z671,Z2332,Z7147,Z671⟩,⟨Z1292,(R u123 (R u113 Z2921 113) 123),(R (R Z7527 u55 55) u119 119),Z1292⟩,⟨(R u96 Z1644 96),Z3521,(R u96 Z1644 96),(R u96 Z1644 96)⟩⟩,⟨⟨(R u65 Z221 65),(R Z2130 u97 97),Z6840,(R u65 Z221 65)⟩,⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R u112 Z2429 112),(R (R Z7210 u10 10) u74 74),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R Z1357 u74 74),(R u123 (R Z3047 u115 115) 123),(R (R Z7708 u55 55) u119 119),(R Z1357 u74 74)⟩,⟨(R Z1762 u97 97),Z3639,(R Z1762 u97 97),(R Z1762 u97 97)⟩⟩,⟨⟨(R Z347 u67 67),(R Z2188 u74 74),(R (R Z6909 u10 10) u74 74),(R Z347 u67 67)⟩,⟨(R u21 Z1102 21),(R u113 Z2508 113),(R (R Z7267 u10 10) u74 74),(R u21 Z1102 21)⟩,⟨(R u96 Z1456 96),Z3202,(R (R Z7799 u55 55) u119 119),(R u96 Z1456 96)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z3811,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩⟩,⟨⟨Z512,(R u112 Z2279 112),(R (R Z7031 u55 55) u119 119),Z512⟩,⟨(R u32 Z1209 32),(R u52 Z2648 52),Z7348,(R u32 Z1209 32)⟩,⟨(R u96 Z1547 96),Z3393,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z1943,Z5212,Z1943,Z1943⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1960,Z5808,(R u65 Z21 65)⟩,⟨(R Z562 u67 67),(R u112 Z2287 112),Z7084,(R Z562 u67 67)⟩,⟨(R u96 Z1238 96),Z2734,(R (R Z7358 u55 55) u119 119),(R u96 Z1238 96)⟩,⟨(R u32 Z1579 32),Z3446,(R u32 Z1579 32),(R u32 Z1579 32)⟩⟩,⟨⟨(R u1 Z89 1),(R u112 Z2065 112),Z6768,(R u1 Z89 1)⟩,⟨(R (R Z773 u77 77) u80 80),(R Z2345 u77 77),(R (R Z7167 u55 55) u119 119),(R (R Z773 u77 77) u80 80)⟩,⟨Z1307,(R u123 (R u113 Z2933 113) 123),Z7545,Z1307⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3555,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩⟩,⟨⟨Z294,Z2136,(R (R Z6859 u55 55) u119 119),Z294⟩,⟨(R u83 Z1016 83),(R u112 Z2435 112),(R (R Z7240 u10 10) u74 74),(R u83 Z1016 83)⟩,⟨(R u123 (R u83 Z1395 83) 123),(R (R Z3104 u116 116) u128 128),(R (R Z7727 u55 55) u119 119),(R u123 (R u83 Z1395 83) 123)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z3666,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩⟩,⟨⟨(R Z379 u16 16),(R u123 (R u99 Z2223 99) 123),Z6931,(R Z379 u16 16)⟩,⟨Z1138,(R u113 Z2555 113),(R (R Z7275 u10 10) u74 74),Z1138⟩,⟨(R u21 Z1484 21),Z3319,(R (R Z7845 u55 55) u119 119),(R u21 Z1484 21)⟩,⟨Z1911,Z3842,Z1911,Z1911⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1977,Z6721,(R u1 Z36 1)⟩,⟨(R (R Z614 u74 74) u80 80),(R u13 Z2308 13),Z7094,(R (R Z614 u74 74) u80 80)⟩,⟨(R u96 Z1245 96),Z2783,(R (R Z7388 u55 55) u119 119),(R u96 Z1245 96)⟩,⟨(R u96 Z1603 96),Z3488,(R u96 Z1603 96),(R u96 Z1603 96)⟩⟩,⟨⟨Z180,(R u112 Z2074 112),Z6798,Z180⟩,⟨(R (R Z907 u17 17) u50 50),(R u112 Z2376 112),(R (R Z7181 u10 10) u74 74),(R (R Z907 u17 17) u50 50)⟩,⟨(R Z1333 u10 10),(R u113 Z2939 113),Z7560,(R Z1333 u10 10)⟩,⟨(R (R Z1736 u33 33) u50 50),Z3561,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩⟩,⟨⟨(R Z321 u5 5),Z2164,(R (R Z6878 u55 55) u119 119),(R Z321 u5 5)⟩,⟨(R u83 Z1023 83),(R u112 Z2473 112),(R (R Z7247 u10 10) u74 74),(R u83 Z1023 83)⟩,⟨(R u32 Z1414 32),Z3145,Z7747,(R u32 Z1414 32)⟩,⟨(R u99 Z1846 99),Z3699,(R u99 Z1846 99),(R u99 Z1846 99)⟩⟩,⟨⟨(R Z403 u80 80),(R u99 Z2230 99),Z6987,(R Z403 u80 80)⟩,⟨(R Z1144 u85 85),(R Z2574 u116 116),(R (R (R (R Z7289 u10 10) u55 55) u74 74) u119 119),(R Z1144 u85 85)⟩,⟨(R (R Z1513 u77 77) u85 85),Z3325,(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,⟨(R Z1922 u97 97),Z3866,(R Z1922 u97 97),(R Z1922 u97 97)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u99 Z2016 99),(R (R Z6750 u10 10) u74 74),(R u1 Z42 1)⟩,⟨(R u13 (R (R Z640 u5 5) u9 9) 13),(R u13 Z2315 13),Z7132,(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R u52 Z2853 52),(R (R Z7518 u55 55) u119 119),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u96 Z1607 96),Z3496,(R u96 Z1607 96),(R u96 Z1607 96)⟩⟩,⟨⟨(R Z189 u67 67),(R (R (R Z2108 u9 9) u33 33) u57 57),Z6831,(R Z189 u67 67)⟩,⟨(R Z933 u81 81),(R u112 Z2387 112),(R (R Z7205 u10 10) u74 74),(R Z933 u81 81)⟩,⟨Z1342,Z2993,Z7696,Z1342⟩,⟨(R Z1759 u97 97),Z3632,(R Z1759 u97 97),(R Z1759 u97 97)⟩⟩,⟨⟨Z330,Z2170,(R (R Z6903 u10 10) u74 74),Z330⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R u112 Z2481 112),(R (R (R (R Z7253 u10 10) u55 55) u74 74) u119 119),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u96 Z1446 96),Z3155,Z7762,(R u96 Z1446 96)⟩,⟨Z1871,Z3706,Z1871,Z1871⟩⟩,⟨⟨(R u65 Z447 65),(R u112 Z2273 112),(R (R Z7012 u55 55) u119 119),(R u65 Z447 65)⟩,⟨(R u83 Z1180 83),(R u52 (R u51 Z2636 51) 52),(R (R Z7316 u55 55) u119 119),(R u83 Z1180 83)⟩,⟨(R u32 Z1531 32),Z3384,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z1930,Z3875,Z1930,Z1930⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u48 Z2041 48),(R (R Z6759 u10 10) u74 74),(R u65 Z65 65)⟩,⟨(R (R Z697 u10 10) u16 16),Z2333,(R (R Z7148 u55 55) u119 119),(R (R Z697 u10 10) u16 16)⟩,⟨(R Z1302 u81 81),(R u113 Z2924 113),Z7530,(R Z1302 u81 81)⟩,⟨(R u96 Z1645 96),Z3522,(R u96 Z1645 96),(R u96 Z1645 96)⟩⟩,⟨⟨(R u65 Z227 65),(R Z2131 u97 97),(R (R Z6844 u55 55) u119 119),(R u65 Z227 65)⟩,⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R u112 Z2431 112),(R (R (R (R Z7211 u10 10) u55 55) u74 74) u119 119),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R Z1358 u74 74),(R u123 (R Z3049 u115 115) 123),Z7711,(R Z1358 u74 74)⟩,⟨(R Z1763 u97 97),Z3641,(R Z1763 u97 97),(R Z1763 u97 97)⟩⟩,⟨⟨(R Z348 u67 67),Z2189,(R (R Z6910 u10 10) u74 74),(R Z348 u67 67)⟩,⟨(R u21 Z1105 21),(R u113 Z2515 113),(R (R (R (R Z7268 u10 10) u55 55) u74 74) u119 119),(R u21 Z1105 21)⟩,⟨(R u96 Z1457 96),Z3211,(R (R Z7808 u55 55) u119 119),(R u96 Z1457 96)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z3813,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩⟩,⟨⟨(R Z533 u9 9),(R u112 Z2280 112),(R (R Z7039 u10 10) u74 74),(R Z533 u9 9)⟩,⟨(R u96 Z1229 96),(R u113 Z2712 113),(R (R Z7349 u55 55) u119 119),(R u96 Z1229 96)⟩,⟨(R u96 Z1548 96),Z3394,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z1951,Z5263,Z1951,Z1951⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11855 ok11855)
