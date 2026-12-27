import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s40589 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3252619) (lf 8707908128071660404772) (lf 90117)) (node (lf 1319069) (lf 1144034160575987747) (lf 1319069) (lf 1319069)) (node (lf 12819292335) (lf 9371783754641110941742) (lf 12819292335) (lf 12819292335)) (node (lf 9224362949183415074970) (lf 1157559258746617938) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 95117487743115) (lf 3211559) (lf 9002902918560800620594) (lf 95117487743115)) (node (lf 11068532865974057410572) (lf 7379400274593406222360) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 15638077641) (lf 9371900864724097204300) (lf 15638077641) (lf 15638077641)) (node (lf 1712289) (lf 9076743914961557405704) (lf 1712289) (lf 1712289))) (node (node (lf 12013723795) (lf 3359063) (lf 12013723795) (lf 12013723795)) (node (lf 64325524299813) (lf 8043564128240474112028) (lf 64325524299813) (lf 64325524299813)) (node (lf 936862535504150670) (lf 1157552656979132428) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8523702351) (lf 6567779558648170446862) (lf 8523702351) (lf 8523702351))) (node (node (lf 87421711769739) (lf 3383707) (lf 87421711769739) (lf 87421711769739)) (node (lf 12416639145) (lf 9371783745845017919518) (lf 12416639145) (lf 12416639145)) (node (lf 119311441748119) (lf 1157536166049300518) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854497302812360920) (lf 7453376400973216923670) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 40134925950981) (lf 3260681) (lf 8560181054193896308774) (lf 40134925950981)) (node (lf 98967590600869) (lf 7822104113566684741648) (lf 98967590600869) (lf 98967590600869)) (node (lf 1564857) (lf 9372026949020989390894) (lf 1564857) (lf 1564857)) (node (lf 14832804045) (lf 1157562559697469558) (lf 14832804045) (lf 14832804045))) (node (node (lf 43432789811215) (lf 3277107) (lf 9002956972751445442630) (lf 43432789811215)) (node (lf 3288719375) (lf 9297870665461944008728) (lf 3288719375) (lf 3288719375)) (node (lf 99740291179273090748661770) (lf 9372081013107238862932) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129453998121) (lf 6125012663782550487052) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 116558702772370) (lf 3178857) (lf 116558702772370) (lf 116558702772370)) (node (lf 134702591025317) (lf 9371783744745506291740) (lf 134702591025317) (lf 134702591025317)) (node (lf 16174948559) (lf 945844441963970574) (lf 16174948559) (lf 16174948559)) (node (lf 1153054011597390000) (lf 137448483930126) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 8043618172539877081226) (lf 1143997876691820568) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 103916399648923) (lf 8855419026968287068190) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076798001593970114710) (lf 13556596769) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139654890217658) (lf 7305658335394219212826) (lf 139654890217658) (lf 139654890217658)))) (node (node (node (lf 109962438246537) (lf 3522833) (lf 137450899849266) (lf 109962438246537)) (node (lf 31338833174565) (lf 7895918111459421437968) (lf 31338833174565) (lf 31338833174565)) (node (lf 614467) (lf 9371864823832450269238) (lf 614467) (lf 614467)) (node (lf 14967070927) (lf 6125012661583527231496) (lf 14967070927) (lf 14967070927))) (node (node (lf 783713206245908618) (lf 3440961) (lf 9224416987425234813010) (lf 783713206245908618)) (node (lf 3288702993) (lf 9150548914451132366872) (lf 3288702993) (lf 3288702993)) (node (lf 12249124504285802504204) (lf 1157502079175065608) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 893035) (lf 111060070252556) (lf 893035) (lf 893035))) (node (node (lf 118207768879251) (lf 3482023) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107957927) (lf 7895963155152276619294) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410953375891) (lf 1157552657650221078) (lf 120410953375891) (lf 120410953375891)) (node (lf 138555110105268) (lf 9002956941965119864846) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 34636696870935) (lf 1116985074618228776) (lf 34636696870935) (lf 34636696870935)) (node (lf 8389107771) (lf 8043618178033072422952) (lf 8389107771) (lf 8389107771)) (node (lf 14564368537) (lf 17248977012) (lf 14564368537) (lf 14564368537)) (node (lf 139105067180221) (lf 9224281848650087874586) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13624369291) (lf 3375389) (lf 134154512400466) (lf 13624369291)) (node (lf 128104984289445) (lf 8043618164838932889616) (lf 128104984289445) (lf 128104984289445)) (node (lf 13893181639) (lf 9298086856935755857978) (lf 13893181639) (lf 13893181639)) (node (lf 1056857) (lf 115457848393736) (lf 1056857) (lf 1056857))) (node (node (lf 79724190736521) (lf 3195211) (lf 79724190736521) (lf 79724190736521)) (node (lf 32439284441139) (lf 7895918118056491204636) (lf 32439284441139) (lf 32439284441139)) (node (lf 52232104534087) (lf 1157559253780561928) (lf 52232104534087) (lf 52232104534087)) (node (lf 13429788191944845393964) (lf 8560235083095773691916) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 14563877015) (lf 3473785) (lf 14563877015) (lf 14563877015)) (node (lf 9076653869361651925142) (lf 8043591150937750011934) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443416787) (lf 1107974029354909722) (lf 16443416787) (lf 16443416787)) (node (lf 16712130743) (lf 7305658333195195957270) (lf 16712130743) (lf 16712130743))) (node (node (lf 122606218076303) (lf 927851479636181027) (lf 122606218076303) (lf 122606218076303)) (node (lf 16980091037) (lf 8855364991469339918380) (lf 16980091037) (lf 16980091037)) (node (lf 121510733439179) (lf 909835987185123398) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153061709118423230) (lf 137449960325156) (lf 1153061709118423230) (lf 1153061709118423230))))) (node (node (node (node (lf 1161964990027087876) (lf 3318163) (lf 97867675353126) (lf 1161964990027087876)) (node (lf 319523) (lf 1144046255204073507) (lf 319523) (lf 319523)) (node (lf 17114325167) (lf 9371864819434403758126) (lf 17114325167) (lf 17114325167)) (node (lf 8389369947) (lf 1157554862176436328) (lf 8389369947) (lf 8389369947))) (node (node (lf 112711552835723) (lf 3326247) (lf 9002920932959310135346) (lf 112711552835723)) (node (lf 103915460010125) (lf 8043483061248158040088) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638012041) (lf 8855401038958056620110) (lf 15638012041) (lf 15638012041)) (node (lf 548899) (lf 6051171644292049518604) (lf 548899) (lf 548899))) (node (node (lf 14161436819) (lf 3408225) (lf 14161436819) (lf 14161436819)) (node (lf 11363716797751741530148) (lf 6863008536317934354460) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 5436465229) (lf 725162012908371982) (lf 5436465229) (lf 5436465229)) (node (lf 1648386740367212590) (lf 8707601871202370748430) (lf 1648386740367212590) (lf 1648386740367212590))) (node (node (lf 120407060603019) (lf 684626310546522128) (lf 120407060603019) (lf 120407060603019)) (node (lf 12416622745) (lf 7896125284738862252062) (lf 12416622745) (lf 12416622745)) (node (lf 122609976631495) (lf 1157559255793827878) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854496202495295672) (lf 7748542320551616135190) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 40134926082057) (lf 3244301) (lf 9224263840848648126502) (lf 40134926082057)) (node (lf 1368103) (lf 5829873768000938803216) (lf 1368103) (lf 1368103)) (node (lf 1548473) (lf 8043618184630142189620) (lf 1548473) (lf 1548473)) (node (lf 14832738461) (lf 7748263089678137262088) (lf 14832738461) (lf 14832738461))) (node (node (lf 43433863536651) (lf 3424565) (lf 9076897071433748742214) (lf 43433863536651)) (node (lf 97318524477583) (lf 7600842268271616311320) (lf 97318524477583) (lf 97318524477583)) (node (lf 113813212455051) (lf 9372081014206750490710) (lf 113813212455051) (lf 113813212455051)) (node (lf 1621357445551554600) (lf 9224065668171392303116) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 1237015) (lf 3178861) (lf 1237015) (lf 1237015)) (node (lf 16443154597) (lf 9371864809538799108124) (lf 16443154597) (lf 16443154597)) (node (lf 14027432081) (lf 1157554856136638478) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867093) (lf 9076599803072016171022) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10478164998020239958042) (lf 1080949679992365084) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 138001528610995) (lf 9372026940224896368670) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973401625) (lf 14093533217) (lf 5973401625) (lf 5973401625)) (node (lf 2072701) (lf 111061009776666) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1138699) (lf 3293463) (lf 129755660517446) (lf 1138699)) (node (lf 57727112224777) (lf 7600833256674315042832) (lf 57727112224777) (lf 57727112224777)) (node (lf 14228750536) (lf 8855401025763917086774) (lf 14228750536) (lf 14228750536)) (node (lf 17114587351) (lf 6567779555349635563528) (lf 17114587351) (lf 17114587351))) (node (node (lf 927837191354310794) (lf 3547567) (lf 9224480037820018114642) (lf 927837191354310794)) (node (lf 7583703057) (lf 9372062965723380514840) (lf 7583703057) (lf 7583703057)) (node (lf 15906480331) (lf 9127075848) (lf 15906480331) (lf 15906480331)) (node (lf 876619) (lf 134149814779916) (lf 876619) (lf 876619))) (node (node (lf 118209782210711) (lf 3277173) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669463) (lf 7895981169550786134046) (lf 135802102669463) (lf 135802102669463)) (node (lf 119860996235410) (lf 1157560354231730198) (lf 119860996235410) (lf 119860996235410)) (node (lf 2023543) (lf 9224480000436622770190) (lf 2023543) (lf 2023543))) (node (node (lf 52231030431771) (lf 1080959575597105187) (lf 52231030431771) (lf 52231030431771)) (node (lf 4094009373) (lf 9372026945722454507560) (lf 4094009373) (lf 4094009373)) (node (lf 1794139) (lf 16778215457) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345000124) (lf 7305658340891777351716) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 42332338626565) (lf 3490077) (lf 134155988795496) (lf 42332338626565)) (node (lf 128104984289417) (lf 7896125277042280857616) (lf 128104984289417) (lf 128104984289417)) (node (lf 1646665) (lf 9150566947541339553850) (lf 1646665) (lf 1646665)) (node (lf 1827033) (lf 135249057988616) (lf 1827033) (lf 1827033))) (node (node (lf 114908697043081) (lf 3342667) (lf 114908697043081) (lf 114908697043081)) (node (lf 102816619602099) (lf 9297870667660967264284) (lf 102816619602099) (lf 102816619602099)) (node (lf 5302214671) (lf 1157507577001721868) (lf 5302214671) (lf 5302214671)) (node (lf 139104127393965) (lf 5682272792713718054926) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1269787) (lf 3195259) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 8043600158137004769310) (lf 1515577) (lf 1515577)) (node (lf 16443482325) (lf 11007172644) (lf 16443482325) (lf 16443482325)) (node (lf 140204310192311) (lf 108861718052886) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 122608365592727) (lf 1144026463994478659) (lf 122608365592727) (lf 122608365592727)) (node (lf 4228341791) (lf 9372062976718496792620) (lf 4228341791) (lf 4228341791)) (node (lf 122610245066955) (lf 1062958374515998790) (lf 122610245066955) (lf 122610245066955)) (node (lf 1056893) (lf 8560090981101837107236) (lf 1056893) (lf 1056893))))) (node (node (node (node (lf 2483101701) (lf 3449251) (lf 127554489745446) (lf 2483101701)) (node (lf 24741763391493) (lf 1144052852273938499) (lf 24741763391493) (lf 24741763391493)) (node (lf 516145) (lf 9150512897748741242926) (lf 516145) (lf 516145)) (node (lf 6241820701) (lf 1126027460996972648) (lf 6241820701) (lf 6241820701))) (node (node (lf 112711552966797) (lf 3457321) (lf 9076843017243103920178) (lf 112711552966797)) (node (lf 1062952877965025444) (lf 6862900447727854010392) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 58829979623499) (lf 9150566958536455831630) (lf 58829979623499) (lf 58829979623499)) (node (lf 1908903) (lf 7305550241306580729868) (lf 1908903) (lf 1908903))) (node (node (lf 12147990675) (lf 3514795) (lf 12147990675) (lf 12147990675)) (node (lf 134702591025331) (lf 7379535384781250838556) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436448841) (lf 9529729038) (lf 5436448841) (lf 5436448841)) (node (lf 7584194665) (lf 97866064740366) (lf 7584194665) (lf 7584194665))) (node (node (lf 120409073901723) (lf 900799095143424016) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622809) (lf 8043708244528061857822) (lf 16711622809) (lf 16711622809)) (node (lf 122609976533143) (lf 1157562554328760358) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727731871803) (lf 9224281846451064619030) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 9740205152083657170948) (lf 3244303) (lf 9076743931454231822374) (lf 9740205152083657170948)) (node (lf 1324087980348203042) (lf 7600761199080276983824) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1515697) (lf 9372080995515052818484) (lf 1515697) (lf 1515697)) (node (lf 8523604059) (lf 7305550239107557474312) (lf 8523604059) (lf 8523604059))) (node (node (lf 9961593105863934074890) (lf 3473719) (lf 9002956974950468698186) (lf 9961593105863934074890)) (node (lf 96768768655502) (lf 9150404799263056248856) (lf 96768768655502) (lf 96768768655502)) (node (lf 981897982156300426) (lf 9372081028500401651824) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16175145129) (lf 7453223273088327909388) (lf 16175145129) (lf 16175145129))) (node (node (lf 47832447049751) (lf 3244399) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424767508503) (lf 8855419025868775440412) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728595) (lf 1157562552718147598) (lf 1728595) (lf 1728595)) (node (lf 1675407239156768820) (lf 8560181040999756775438) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 12684861595) (lf 1080950779504255006) (lf 12684861595) (lf 12684861595)) (node (lf 1126004373065261234) (lf 7600842277067709333544) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 5973286937) (lf 15570575464) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792889672658419804) (lf 134150754304026) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1812062219) (lf 3424537) (lf 115462277578826) (lf 1812062219)) (node (lf 97318121824421) (lf 7527055287578597376016) (lf 97318121824421) (lf 97318121824421)) (node (lf 1630279) (lf 9150666024534118629430) (lf 1630279) (lf 1630279)) (node (lf 17114587295) (lf 8560027915313891016712) (lf 17114587295) (lf 17114587295))) (node (node (lf 44531361898509) (lf 3260743) (lf 44531361898509) (lf 44531361898509)) (node (lf 16174686383) (lf 6420178592157042720796) (lf 16174686383) (lf 16174686383)) (node (lf 15906513101) (lf 891801246032773128) (lf 15906513101) (lf 15906513101)) (node (lf 62129722712109) (lf 7453286323483111211020) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 963870386419859607) (lf 3252619) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 100617327796375) (lf 7379481342685233922078) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544308438262711230546) (lf 17248239642) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 69826975031351) (lf 9076491721079005593622) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 52231030431759) (lf 1144009971319816227) (lf 52231030431759) (lf 52231030431759)) (node (lf 12685107373) (lf 9297942734051098345516) (lf 12685107373) (lf 12685107373)) (node (lf 67626341195859) (lf 891810593559330866) (lf 67626341195859) (lf 67626341195859)) (node (lf 8523833463) (lf 97867541135396) (lf 8523833463) (lf 8523833463)))) (node (node (node (lf 42333143932933) (lf 3490079) (lf 135255768875116) (lf 42333143932933)) (node (lf 8560118005452542083208) (lf 9150512881256066826256) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99135754527527676485877768) (lf 9372062984415078187066) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1810649) (lf 7748434226463977652232) (lf 1810649) (lf 1810649))) (node (node (lf 7674638256168252850316) (lf 3195219) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 102266796671155) (lf 6862963500321660567580) (lf 102266796671155) (lf 102266796671155)) (node (lf 114912858300559) (lf 9395511308) (lf 114912858300559) (lf 114912858300559)) (node (lf 138554371571884) (lf 7748308128972945932302) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 50031738724379) (lf 3375485) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120639543) (lf 7527109338470707314718) (lf 8120639543) (lf 8120639543)) (node (lf 48934106587207) (lf 11140382753) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528440393833) (lf 129752439291926) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8191210140627843104910) (lf 1080977167783411779) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341879) (lf 7600878309163263246382) (lf 8523341879) (lf 8523341879)) (node (lf 138003407855819) (lf 1157562556476244038) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105597) (lf 9076689887159191650340) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 22541129293829) (lf 3383707) (lf 137450094542886) (lf 22541129293829)) (node (lf 10773132748219717271556) (lf 6641512492847125954576) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 466993) (lf 9150548926545760272430) (lf 466993) (lf 466993)) (node (lf 14832853205) (lf 1126029660020228204) (lf 14832853205) (lf 14832853205))) (node (node (lf 918828892453732493) (lf 3506477) (lf 9076707920249398837318) (lf 918828892453732493)) (node (lf 8707709976289488437388) (lf 7895918115857467949080) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 58829174300683) (lf 9372026966613175435342) (lf 58829174300683) (lf 58829174300683)) (node (lf 135255501095078) (lf 9224011624975863758860) (lf 135255501095078) (lf 135255501095078))) (node (node (lf 14295474329) (lf 3228003) (lf 14295474329) (lf 14295474329)) (node (lf 12148170917) (lf 8043618171436002656284) (lf 12148170917) (lf 12148170917)) (node (lf 5436416017) (lf 891801246435426318) (lf 5436416017) (lf 5436416017)) (node (lf 132507057856721) (lf 127552879132686) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 8043492070650799079562) (lf 1134986279256350736) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 67624193450011) (lf 8043744273325080887326) (lf 67624193450011) (lf 67624193450011)) (node (lf 8191327264458147414166) (lf 17248436274) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13946297033705294348346) (lf 7748371185964799000602) (lf 13946297033705294348346) (lf 13946297033705294348346)))) (node (node (node (lf 110512261177481) (lf 3408145) (lf 127555295051826) (lf 110512261177481)) (node (lf 12282355879) (lf 6346391609265000529936) (lf 12282355879) (lf 12282355879)) (node (lf 2105521) (lf 7896107283534492270646) (lf 2105521) (lf 2105521)) (node (lf 6376054815) (lf 9224011622776840503304) (lf 6376054815) (lf 6376054815))) (node (node (lf 96217938927759) (lf 3473723) (lf 9003056054142271029322) (lf 96217938927759)) (node (lf 3288719405) (lf 9371864807339775852568) (lf 3288719405) (lf 3288719405)) (node (lf 1679437) (lf 141303619682337) (lf 1679437) (lf 1679437)) (node (lf 136905372803241) (lf 7305658327697637818380) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1252047979033067543) (lf 3375473) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 65424633258007) (lf 9372026939125384740892) (lf 65424633258007) (lf 65424633258007)) (node (lf 1522266157712302146) (lf 17248206870) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 139104933028021) (lf 9002920913168100835342) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14832345229) (lf 900812289283219496) (lf 14832345229) (lf 14832345229)) (node (lf 1126004372998078618) (lf 7896026211044618059816) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711885015) (lf 15838748780) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792886373586534460) (lf 7748524308352129875994) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 10403029131) (lf 3195163) (lf 135253487173706) (lf 10403029131)) (node (lf 97318121824393) (lf 8855220860888101011472) (lf 97318121824393) (lf 97318121824393)) (node (lf 1468216364308684866) (lf 8043681238323460374586) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 778321) (lf 7748380183268449107976) (lf 778321) (lf 778321))) (node (node (lf 44533509398537) (lf 3424585) (lf 44533509398537) (lf 44533509398537)) (node (lf 11879653521) (lf 7379409283991684235292) (lf 11879653521) (lf 11879653521)) (node (lf 15906480269) (lf 1044923633363648520) (lf 15906480269) (lf 15906480269)) (node (lf 68726792233005) (lf 8560199054298754662412) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 84628054252200188107210760) (lf 3375481) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 135802505322647) (lf 8043564129339985739806) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832804051) (lf 1157536165243994138) (lf 14832804051) (lf 14832804051)) (node (lf 17114800375) (lf 8560027923010472411158) (lf 17114800375) (lf 17114800375))) (node (node (lf 86441664369572614550765582) (lf 927841584031490102) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12685058205) (lf 8043618180232095678508) (lf 12685058205) (lf 12685058205)) (node (lf 67626072694811) (lf 1157552659529269298) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204578889919) (lf 127554355527716) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 81000834017446539126980612) (lf 3260709) (lf 137455463252086) (lf 81000834017446539126980612)) (node (lf 59926672416805) (lf 5829873772398985314328) (lf 59926672416805) (lf 59926672416805)) (node (lf 15638012103) (lf 9372026963314640552008) (lf 15638012103) (lf 15638012103)) (node (lf 1777873) (lf 7748542312855034740744) (lf 1777873) (lf 1777873))) (node (node (lf 1269907) (lf 3342675) (lf 1269907) (lf 1269907)) (node (lf 1482805) (lf 9371720694350722990108) (lf 1482805) (lf 1482805)) (node (lf 122609439694991) (lf 891801246301208588) (lf 122609439694991) (lf 122609439694991)) (node (lf 7584178223) (lf 6567734522651896659982) (lf 7584178223) (lf 7584178223))) (node (node (lf 50031738707979) (lf 3473789) (lf 50031738707979) (lf 50031738707979)) (node (lf 3825541145) (lf 8043618172535514284062) (lf 3825541145) (lf 3825541145)) (node (lf 65426781003799) (lf 1157522971909570598) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955257345633878072) (lf 7305712376390724501526) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 270365) (lf 1144027563506122787) (lf 270365) (lf 270365)) (node (lf 12819325111) (lf 7600896323561772761134) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029675210) (lf 1157552661139882058) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3187075) (lf 9076707901557701165092) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286725) (lf 3260675) (lf 9076843009546522525732) (lf 286725)) (node (lf 1319065) (lf 1117024657037197347) (lf 1319065) (lf 1319065)) (node (lf 12819292319) (lf 7600959373956556062766) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956382669815962) (lf 1108000967859552338) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 112709673787531) (lf 3227943) (lf 7748542335944778924082) (lf 112709673787531)) (node (lf 90673421238059478307602444) (lf 7526974227183351070744) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027399305) (lf 9372026965513663807564) (lf 14027399305) (lf 14027399305)) (node (lf 9445732885817342951584) (lf 9224317867551502254088) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 14161207443) (lf 3359067) (lf 14161207443) (lf 14161207443)) (node (lf 11363464596172608782372) (lf 9371729701549977747484) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 999913480378728590) (lf 1157554856002420748) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 8523702319) (lf 7305649321597894688782) (lf 8523702319) (lf 8523702319))) (node (node (lf 102815008792731) (lf 3441023) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416639129) (lf 7600959365160463040542) (lf 12416639129) (lf 12416639129)) (node (lf 135804250415303) (lf 945847192018108454) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812360888) (lf 7748524306153106620438) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 22541666230281) (lf 3293449) (lf 8707755006783841157158) (lf 22541666230281)) (node (lf 11544101029) (lf 7895891089861657165840) (lf 11544101029) (lf 11544101029)) (node (lf 1564849) (lf 9372062977818008420398) (lf 1564849) (lf 1564849)) (node (lf 16980353237) (lf 76974940848136) (lf 16980353237) (lf 16980353237))) (node (node (lf 43433863553039) (lf 3309875) (lf 9076743949046417866822) (lf 43433863553039)) (node (lf 34637770711055) (lf 9371657641756916432920) (lf 34637770711055) (lf 34637770711055)) (node (lf 99740291233316286277107722) (lf 9150666042126304673878) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 66527500509225) (lf 84671790792716) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 116560313385106) (lf 3211625) (lf 116560313385106) (lf 116560313385106)) (node (lf 16443187381) (lf 8043681221830785957916) (lf 16443187381) (lf 16443187381)) (node (lf 14027448465) (lf 1044923633766301710) (lf 14027448465) (lf 14027448465)) (node (lf 1153054011328954544) (lf 7305712371992677990414) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 1286173) (lf 711654507528044572) (lf 1286173) (lf 1286173)) (node (lf 138001394393267) (lf 9150566932148176764958) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973401685) (lf 13557309514) (lf 5973401685) (lf 5973401685)) (node (lf 1144052860663316666) (lf 9076545766473557393434) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 109962438312073) (lf 3211543) (lf 111063962566726) (lf 109962438312073)) (node (lf 22542605918217) (lf 8043492064049366286352) (lf 22542605918217) (lf 22542605918217)) (node (lf 680003) (lf 7896134305132256542774) (lf 680003) (lf 680003)) (node (lf 17114587355) (lf 84671522357256) (lf 17114587355) (lf 17114587355))) (node (node (lf 927828394321764490) (lf 3473729) (lf 9076861049233799479378) (lf 927828394321764490)) (node (lf 7583703085) (lf 9371909843336049639448) (lf 7583703085) (lf 7583703085)) (node (lf 14027432139) (lf 725157614459142152) (lf 14027432139) (lf 14027432139)) (node (lf 8255283307) (lf 115458116829196) (lf 8255283307) (lf 8255283307))) (node (node (lf 100615985504407) (lf 3506545) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107957911) (lf 8043537107742221467678) (lf 101717107957911) (lf 101717107957911)) (node (lf 119861130461395) (lf 1062938032812687382) (lf 119861130461395) (lf 119861130461395)) (node (lf 136355885252788) (lf 9076743918260092289038) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 52228882915351) (lf 1144008871808360492) (lf 52228882915351) (lf 52228882915351)) (node (lf 4094074925) (lf 9371846801737359360040) (lf 4094074925) (lf 4094074925)) (node (lf 16711885001) (lf 16509747233) (lf 16711885001) (lf 16711885001)) (node (lf 139104664527037) (lf 9076843004048964386842) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 909811796654784651) (lf 3391773) (lf 135254024044626) (lf 909811796654784651)) (node (lf 101716168319113) (lf 7600959357463881646096) (lf 101716168319113) (lf 101716168319113)) (node (lf 14430052551) (lf 9371873833230728282170) (lf 14430052551) (lf 14430052551)) (node (lf 1056849) (lf 127552476479496) (lf 1056849) (lf 1056849))) (node (node (lf 97316511015049) (lf 3244363) (lf 97316511015049) (lf 97316511015049)) (node (lf 1378131176279400482) (lf 8043492070646436053020) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 5302214727) (lf 1107974028146950152) (lf 5302214727) (lf 5302214727)) (node (lf 139104396091597) (lf 8707809035685718540300) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12416393353) (lf 3506553) (lf 12416393353) (lf 12416393353)) (node (lf 9076626847213796245654) (lf 6863008537417445982238) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16443449557) (lf 1157560354500165658) (lf 16443449557) (lf 16443449557)) (node (lf 136905775308983) (lf 7748380190965030502422) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 122608365592731) (lf 1080973869248479267) (lf 122608365592731) (lf 122608365592731)) (node (lf 9298010295745849426076) (lf 9371873825534146887724) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 138003542139091) (lf 1157536168196784198) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153061708849987774) (lf 7305712384087305895972) (lf 1153061708849987774) (lf 1153061708849987774))))) (node (node (node (node (lf 1204363) (lf 3326211) (lf 108862791794726) (lf 1204363)) (node (lf 417827) (lf 1144046255204073539) (lf 417827) (lf 417827)) (node (lf 17114325151) (lf 7896134300734210031662) (lf 17114325151) (lf 17114325151)) (node (lf 6241869853) (lf 1157559260223012968) (lf 6241869853) (lf 6241869853))) (node (node (lf 95118293082253) (lf 3375401) (lf 9076707909254282559538) (lf 95118293082253)) (node (lf 130304812884133) (lf 9297861658262689251352) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560262142083443769480) (lf 9150548944137946316878) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 194620672196642) (lf 6124958620587021942796) (lf 194620672196642) (lf 194620672196642))) (node (node (lf 10537345171) (lf 3440993) (lf 10537345171) (lf 10537345171)) (node (lf 11363716799950966136868) (lf 7896026204447548293148) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5436465225) (lf 1157507577135939598) (lf 5436465225) (lf 5436465225)) (node (lf 1648379043382935598) (lf 9076536752677232869390) (lf 1648379043382935598) (lf 1648379043382935598))) (node (node (lf 120407194820755) (lf 756683904920084496) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711622837) (lf 8043699237328807100446) (lf 16711622837) (lf 16711622837)) (node (lf 122609976631447) (lf 1107976778603741222) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056315) (lf 8560199059796312801302) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9740061028098951421956) (lf 3293453) (lf 7748542329347709157414) (lf 9740061028098951421956)) (node (lf 30239724216359) (lf 6420169578360718196752) (lf 30239724216359) (lf 30239724216359)) (node (lf 1548465) (lf 9371864822732938641460) (lf 1548465) (lf 1548465)) (node (lf 16980353181) (lf 5534662808028219293704) (lf 16980353181) (lf 16980353181))) (node (node (lf 43433863667727) (lf 3506485) (lf 9224471024023693590598) (lf 43433863667727)) (node (lf 105015105872015) (lf 7895990173451506008088) (lf 105015105872015) (lf 105015105872015)) (node (lf 120410282221707) (lf 9372026973210245202010) (lf 120410282221707) (lf 120410282221707)) (node (lf 1621361843598065704) (lf 90169349013516) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 30238650343447) (lf 3244397) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424759972) (lf 8043708243428550230044) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16174948553) (lf 1098966829294845966) (lf 16174948553) (lf 16174948553)) (node (lf 68727597867061) (lf 9224173755661961019406) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 85837127663781805736280076) (lf 819741997224189982) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138001528610971) (lf 9372062969021915398174) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901717) (lf 14094180434) (lf 8120901717) (lf 8120901717)) (node (lf 68727732084845) (lf 115459056353306) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1006739467) (lf 3326231) (lf 134153707094086) (lf 1006739467)) (node (lf 89462576903014139050622984) (lf 7895981161854204739600) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1671368) (lf 9150548930943806783542) (lf 1671368) (lf 1671368)) (node (lf 14967038111) (lf 7305649318299359805448) (lf 14967038111) (lf 14967038111))) (node (node (lf 1187857) (lf 3162439) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 9372080980121890029592) (lf 11879702701) (lf 11879702701)) (node (lf 13758980237) (lf 10805641224) (lf 13758980237) (lf 13758980237)) (node (lf 8255266891) (lf 135249326424076) (lf 8255266891) (lf 8255266891))) (node (node (lf 819742003801809042) (lf 3309941) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 105015642841255) (lf 8043555122140730982430) (lf 105015642841255) (lf 105015642841255)) (node (lf 119861130453138) (lf 1157562553255018518) (lf 119861130453138) (lf 119861130453138)) (node (lf 69827109511255) (lf 84672461881366) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 34636696838159) (lf 1080959575597277230) (lf 34636696838159) (lf 34636696838159)) (node (lf 8389107757) (lf 9372080988917983051816) (lf 8389107757) (lf 8389107757)) (node (lf 51133398278171) (lf 16778535034) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445872513899808129212) (lf 8560036937906308562980) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 24740957921293) (lf 3359007) (lf 135255500439656) (lf 24740957921293)) (node (lf 6789194545579406164104) (lf 9371864802941729341456) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 48933166964745) (lf 9298140900131284402234) (lf 48933166964745) (lf 48933166964745)) (node (lf 1827025) (lf 137448081276936) (lf 1827025) (lf 1827025))) (node (node (lf 114910844559497) (lf 3391821) (lf 114910844559497) (lf 114910844559497)) (node (lf 100617462112403) (lf 9371657643955939688476) (lf 100617462112403) (lf 100617462112403)) (node (lf 5302181903) (lf 1157509776025010188) (lf 5302181903) (lf 5302181903)) (node (lf 138554573168844) (lf 82472901722126) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 32437673631771) (lf 3219847) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825655861) (lf 8855256897381701435422) (lf 3825655861) (lf 3825655861)) (node (lf 1810645) (lf 11006910500) (lf 1810645) (lf 1810645)) (node (lf 16577650871) (lf 111060741341206) (lf 16577650871) (lf 16577650871))) (node (node (lf 7010483411371519295630) (lf 963883575726948419) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341883) (lf 9372080991117006307372) (lf 8523341883) (lf 8523341883)) (node (lf 138003676356819) (lf 1157559257941311558) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056889) (lf 9076599815166644076580) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 2483134469) (lf 3482023) (lf 129753513033766) (lf 2483134469)) (node (lf 29139809902597) (lf 5756068777307456864272) (lf 29139809902597) (lf 29139809902597)) (node (lf 499769) (lf 9298086850338686091310) (lf 499769) (lf 499769)) (node (lf 8389369933) (lf 1157562558757945448) (lf 8389369933) (lf 8389369933))) (node (node (lf 774704907479523466) (lf 3522857) (lf 9224434984231558283314) (lf 774704907479523466)) (node (lf 1062946280693858444) (lf 7379409281792660979736) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 58829040082955) (lf 9298140911126400680014) (lf 58829040082955) (lf 58829040082955)) (node (lf 2023623) (lf 7453124193896525578252) (lf 2023623) (lf 2023623))) (node (node (lf 14295474323) (lf 3539297) (lf 14295474323) (lf 14295474323)) (node (lf 103915996995749) (lf 7527109337371195686940) (lf 103915996995749) (lf 103915996995749)) (node (lf 7583965261) (lf 10805690382) (lf 7583965261) (lf 7583965261)) (node (lf 7584161841) (lf 108861181181966) (lf 7584161841) (lf 7584161841))) (node (node (lf 120409073868947) (lf 927820693310300176) (lf 120409073868947) (lf 120409073868947)) (node (lf 1531963) (lf 8855364983772758523934) (lf 1531963) (lf 1531963)) (node (lf 135804653068439) (lf 11945787425) (lf 135804653068439) (lf 135804653068439)) (node (lf 69827243630651) (lf 9224434968838395494422) (lf 69827243630651) (lf 69827243630651)))) (node (node (node (lf 9740205152083657228297) (lf 3260687) (lf 108863597101106) (lf 9740205152083657228297)) (node (lf 100617059377319) (lf 7895909104260166680592) (lf 100617059377319) (lf 100617059377319)) (node (lf 1515681) (lf 8043618185729653817398) (lf 1515681) (lf 1515681)) (node (lf 6376087583) (lf 7453124191697502322696) (lf 6376087583) (lf 6376087583))) (node (node (lf 9961593105864873598986) (lf 3522871) (lf 9076743951245441122378) (lf 9961593105864873598986)) (node (lf 104465417232526) (lf 9371765728147973521432) (lf 104465417232526) (lf 104465417232526)) (node (lf 113263389532298) (lf 9372081032898448162936) (lf 113263389532298) (lf 113263389532298)) (node (lf 16712016073) (lf 7748371178268217606156) (lf 16712016073) (lf 16712016073))) (node (node (lf 1252030385236410391) (lf 3285391) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 34638307680295) (lf 9150566931048665137180) (lf 34638307680295) (lf 34638307680295)) (node (lf 50033618231379) (lf 1157516373765963798) (lf 50033618231379) (lf 50033618231379)) (node (lf 1675405039931916340) (lf 9076689875064563744782) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 14832345243) (lf 1116979577059827742) (lf 14832345243) (lf 14832345243)) (node (lf 9224227824150620029082) (lf 8855220874082240544808) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120901657) (lf 17248878696) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672658419772) (lf 135250265948186) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 5033287691) (lf 3473689) (lf 127556905664586) (lf 5033287691)) (node (lf 101716168335525) (lf 7600842263873569800208) (lf 101716168335525) (lf 101716168335525)) (node (lf 47834058006599) (lf 9372026953419035902006) (lf 47834058006599) (lf 47834058006599)) (node (lf 9371950412022486253726) (lf 91268592222216) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 26939175854089) (lf 3293511) (lf 26939175854089) (lf 26939175854089)) (node (lf 11879686313) (lf 6641539521041959993372) (lf 11879686313) (lf 11879686313)) (node (lf 14027432077) (lf 909815644542287880) (lf 14027432077) (lf 14027432077)) (node (lf 68727060930637) (lf 7748524300655548481548) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 963870386419851410) (lf 3277175) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 135801968418983) (lf 7527055295275178770462) (lf 135801968418983) (lf 135801968418983)) (node (lf 1531287651155116117) (lf 1157522971104264218) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 1684415537923154006) (lf 90170020102166) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 86441664234464075638292494) (lf 1144009971319988270) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12685107357) (lf 9371729710346070769708) (lf 12685107357) (lf 12685107357)) (node (lf 67626341195803) (lf 909824992068845618) (lf 67626341195803) (lf 67626341195803)) (node (lf 8523800671) (lf 108862657576996) (lf 8523800671) (lf 8523800671)))) (node (node (node (lf 42334217805837) (lf 3178789) (lf 137454792163436) (lf 42334217805837)) (node (lf 8560118009301034123400) (lf 9372026932528314974224) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12101532535098593320968) (lf 9371864833728054919240) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1810641) (lf 9076599799773481287688) (lf 1810641) (lf 1810641))) (node (node (lf 7674638256168252850312) (lf 3227987) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 100067639189650) (lf 7600833263271384809500) (lf 100067639189650) (lf 100067639189650)) (node (lf 114912858267791) (lf 10805673996) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135039063399170220) (lf 8559964868217642598414) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 32437673615371) (lf 3391869) (lf 32437673615371) (lf 32437673615371)) (node (lf 3825639465) (lf 7600896314765679738910) (lf 3825639465) (lf 3825639465)) (node (lf 52232641470535) (lf 11141390374) (lf 52232641470535) (lf 52232641470535)) (node (lf 66528440393817) (lf 134150485868566) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 8191210140627843072142) (lf 1117005965339246627) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228243487) (lf 7896026214343152943150) (lf 4228243487) (lf 4228243487)) (node (lf 120410684874907) (lf 945866983227408458) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105593) (lf 7748542328248197529636) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 40133315338245) (lf 3178761) (lf 7748434242956652068902) (lf 40133315338245)) (node (lf 10773132750418740527108) (lf 6715299469142098378768) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1056825) (lf 9371909855430677545006) (lf 1056825) (lf 1056825)) (node (lf 14832853197) (lf 1157560360539963508) (lf 14832853197) (lf 14832853197))) (node (node (lf 1171471) (lf 3162419) (lf 9224281872839343685702) (lf 1171471)) (node (lf 1433647) (lf 8043492068447412797464) (lf 1433647) (lf 1433647)) (node (lf 58829979607051) (lf 9372062995410194464846) (lf 58829979607051) (lf 58829979607051)) (node (lf 1908841) (lf 82472767504396) (lf 1908841) (lf 1908841))) (node (node (lf 14295670937) (lf 3260771) (lf 14295670937) (lf 14295670937)) (node (lf 134702322573477) (lf 8855274910680699322396) (lf 134702322573477) (lf 134702322573477)) (node (lf 7583965201) (lf 1157533965415399438) (lf 7583965201) (lf 7583965201)) (node (lf 132507057856689) (lf 129751902421006) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 8043618172539944263826) (lf 1143993478645571600) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 67623924949019) (lf 8855401012569777553438) (lf 67623924949019) (lf 67623924949019)) (node (lf 9076798002144061571222) (lf 13288128545) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13946306040904549089338) (lf 8560027925209495666714) (lf 13946306040904549089338) (lf 13946306040904549089338)))) (node (node (node (lf 110512261243017) (lf 3440913) (lf 129754318340146) (lf 110512261243017)) (node (lf 100067236446375) (lf 6862900443329807499280) (lf 100067236446375) (lf 100067236446375)) (node (lf 2105505) (lf 8855337975369133785142) (lf 2105505) (lf 2105505)) (node (lf 6375989279) (lf 6124994647185017716744) (lf 6375989279) (lf 6375989279))) (node (node (lf 113810124972175) (lf 3350935) (lf 9224434997425697816650) (lf 113810124972175)) (node (lf 3288719377) (lf 7896134288639582126104) (lf 3288719377) (lf 3288719377)) (node (lf 59928551710733) (lf 134151224172660) (lf 59928551710733) (lf 59928551710733)) (node (lf 132506789159081) (lf 7748380185467472363532) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1252047979033116695) (lf 3408241) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 65424633159703) (lf 9372062967922403770396) (lf 65424633159703) (lf 65424633159703)) (node (lf 1522266157846519874) (lf 1157522970835828758) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 136905641074869) (lf 9224281842053018107918) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 8117414157133615939724) (lf 927833887449874467) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4094124085) (lf 8855256902879259574312) (lf 4094124085) (lf 4094124085)) (node (lf 14564384921) (lf 17248911468) (lf 14564384921) (lf 14564384921)) (node (lf 139105067245805) (lf 9076689881661633511450) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13624254603) (lf 3244315) (lf 137452510462026) (lf 13624254603)) (node (lf 101716168335497) (lf 7600878292670588829712) (lf 101716168335497) (lf 101716168335497)) (node (lf 1468220762355195970) (lf 8043699252721969889338) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 761945) (lf 97865662087176) (lf 761945) (lf 761945))) (node (node (lf 82209907429036952849072140) (lf 3457353) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16174686377) (lf 7526983236581629083676) (lf 16174686377) (lf 16174686377)) (node (lf 8707854109071898132620) (lf 1157552656710696968) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13429788193594314408012) (lf 8707773006888699510796) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 10330573028833030774792) (lf 3408249) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 135801968320663) (lf 8855220868584682405918) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832804051) (lf 1157552657918656538) (lf 14832804051) (lf 14832804051)) (node (lf 140204444672215) (lf 8707601875600417259542) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 87421577519247) (lf 1080963973643681827) (lf 87421577519247) (lf 87421577519247)) (node (lf 16980091061) (lf 8855337969871575646252) (lf 16980091061) (lf 16980091061)) (node (lf 67626072629275) (lf 1107983375673507890) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204578693311) (lf 129753378816036) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 81000834017453136196747268) (lf 3309861) (lf 7453376416366379712562) (lf 81000834017453136196747268)) (node (lf 59927477723173) (lf 6346382606463792283672) (lf 59927477723173) (lf 59927477723173)) (node (lf 13490512009) (lf 9372081006510169096264) (lf 13490512009) (lf 13490512009)) (node (lf 2105561) (lf 8560199052099731406856) (lf 2105561) (lf 2105561))) (node (node (lf 1466515) (lf 3391829) (lf 1466515) (lf 1466515)) (node (lf 31339638579237) (lf 6862972507520915324956) (lf 31339638579237) (lf 31339638579237)) (node (lf 122609439662223) (lf 909815644810723340) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523751503) (lf 7305604285601620901902) (lf 8523751503) (lf 8523751503))) (node (node (lf 10404224882845128286218) (lf 3506557) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 8120639529) (lf 8855274911780210950174) (lf 8120639529) (lf 8120639529)) (node (lf 65427317907479) (lf 891803996489564198) (lf 65427317907479) (lf 65427317907479)) (node (lf 136905775554793) (lf 7453286328980669349910) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 270361) (lf 1144027563506122819) (lf 270361) (lf 270361)) (node (lf 12819325103) (lf 8043618181331607306286) (lf 12819325103) (lf 12819325103)) (node (lf 8191345281055680184474) (lf 1157559258209747018) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3195139) (lf 9224281854147646013476) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 286731) (lf 3285391) (lf 9224416962136467374116) (lf 286731)) (node (lf 1319057) (lf 1117024657037197379) (lf 1319057) (lf 1319057)) (node (lf 17114325175) (lf 7896107279136445759534) (lf 17114325175) (lf 17114325175)) (node (lf 6241869909) (lf 1157560358258262098) (lf 6241869909) (lf 6241869909))) (node (node (lf 95118293049483) (lf 3260711) (lf 8560199075189475590194) (lf 95118293049483)) (node (lf 97318390243469) (lf 7600761203478323494936) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638143177) (lf 9372062994310682837068) (lf 15638143177) (lf 15638143177)) (node (lf 876611) (lf 9224479997138087886856) (lf 876611) (lf 876611))) (node (node (lf 12013756563) (lf 3318163) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025198314593337380) (lf 6862999529118679597084) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 999913480378695822) (lf 1157559254048997388) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 8523472943) (lf 7748371179367729233934) (lf 8523472943) (lf 8523472943))) (node (node (lf 102814874558611) (lf 3506559) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622839) (lf 8043681222930297585694) (lf 16711622839) (lf 16711622839)) (node (lf 119311441649815) (lf 1157540564095877158) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854497302812229816) (lf 8560181045397803286550) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 40133852274697) (lf 3178765) (lf 9002902911963730853926) (lf 40133852274697)) (node (lf 12080971941) (lf 8043465042451602014224) (lf 12080971941) (lf 12080971941)) (node (lf 1564833) (lf 9372080992216517935150) (lf 1564833) (lf 1564833)) (node (lf 14832803997) (lf 6567671468958578475016) (lf 14832803997) (lf 14832803997))) (node (node (lf 25840603750411) (lf 3326259) (lf 9224317901636362715206) (lf 25840603750411)) (node (lf 3154436111) (lf 6715371531134182948888) (lf 3154436111) (lf 3154436111)) (node (lf 99740291233317385788735498) (lf 9372026971011221946454) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1621361844068098120) (lf 7305604284502109274124) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 116560313417874) (lf 3309929) (lf 116560313417874) (lf 116560313417874)) (node (lf 12685058213) (lf 7600977378459460927516) (lf 12685058213) (lf 12685058213)) (node (lf 14027432137) (lf 1157552657113350158) (lf 14027432137) (lf 14027432137)) (node (lf 9445818463007429755056) (lf 7453286324582622838798) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 33537051025421) (lf 837755297094647836) (lf 33537051025421) (lf 33537051025421)) (node (lf 138001394393243) (lf 9298140884738121613342) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973401673) (lf 13557047370) (lf 5973401673) (lf 5973401673)) (node (lf 138555311210682) (lf 97866870046746) (lf 138555311210682) (lf 138555311210682)))) (node (node (node (lf 900812294652559497) (lf 3227927) (lf 115462009143366) (lf 900812294652559497)) (node (lf 57727112241189) (lf 6715371526736136437776) (lf 57727112241189) (lf 57727112241189)) (node (lf 14295867593) (lf 8855364996966898057270) (lf 14295867593) (lf 14295867593)) (node (lf 14967070879) (lf 9224065665972369047560) (lf 14967070879) (lf 14967070879))) (node (node (lf 927837190414786698) (lf 3506497) (lf 9224435001823744327762) (lf 927837190414786698)) (node (lf 3288670225) (lf 9150566928849641881624) (lf 3288670225) (lf 3288670225)) (node (lf 130306155323595) (lf 725162012505718792) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315742795) (lf 127552744914956) (lf 7315742795) (lf 7315742795))) (node (node (lf 118208171548823) (lf 3539313) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802102669491) (lf 6862963501421172195358) (lf 135802102669491) (lf 135802102669491)) (node (lf 981902380739747986) (lf 1098966829831716886) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 138554908508340) (lf 9224317870850037137422) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 34636696870927) (lf 927837185984806947) (lf 34636696870927) (lf 34636696870927)) (node (lf 4094074909) (lf 9371864816135868874792) (lf 4094074909) (lf 4094074909)) (node (lf 14564270233) (lf 16510099574) (lf 14564270233) (lf 14564270233)) (node (lf 9445872513900345131228) (lf 91270471270436) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1155085) (lf 3440925) (lf 137453047332946) (lf 1155085)) (node (lf 128105521160357) (lf 8043681215233716191248) (lf 128105521160357) (lf 128105521160357)) (node (lf 14430101703) (lf 8043735281518988918842) (lf 14430101703) (lf 14430101703)) (node (lf 106390194915959185433296928) (lf 129751499767816) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 114908697059465) (lf 3260747) (lf 114908697059465) (lf 114908697059465)) (node (lf 1378133375302656034) (lf 8855148809891132719132) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 43435743043599) (lf 1125988426656464904) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104396091565) (lf 9076743917160580661260) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14563877001) (lf 3539321) (lf 14563877001) (lf 14563877001)) (node (lf 9076653869361651826838) (lf 7600878300367170224158) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777877) (lf 1157562553523453978) (lf 1777877) (lf 1777877)) (node (lf 17114783959) (lf 9076545764274534137878) (lf 17114783959) (lf 17114783959))) (node (node (lf 105014031999119) (lf 1080973869248479299) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228341815) (lf 9150666019036560490540) (lf 4228341815) (lf 4228341815)) (node (lf 138003542139083) (lf 945864784204152902) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105473) (lf 7453286336677250744356) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1196170) (lf 3350935) (lf 111061815083046) (lf 1196170)) (node (lf 1351717) (lf 1135043453861691459) (lf 1351717) (lf 1351717)) (node (lf 9371806279240076607646) (lf 8043708253324154880046) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241820749) (lf 1108013062487457896) (lf 6241820749) (lf 6241820749))) (node (node (lf 112710479126669) (lf 3408169) (lf 8560235103986494619698) (lf 112710479126669)) (node (lf 130303739076749) (lf 6420178589958019465240) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 9371909873022863589454) (lf 1663051) (lf 1663051)) (node (lf 2023657) (lf 78074720927756) (lf 2023657) (lf 2023657))) (node (node (lf 12147957907) (lf 3473761) (lf 12147957907) (lf 12147957907)) (node (lf 101716973740197) (lf 8043600157037493141532) (lf 101716973740197) (lf 101716973740197)) (node (lf 7583965263) (lf 725164211931660302) (lf 7583965263) (lf 7583965263)) (node (lf 1648386739964330030) (lf 91268994875406) (lf 1648386739964330030) (lf 1648386739964330030))) (node (node (lf 102815008776331) (lf 756683906732064784) (lf 102815008776331) (lf 102815008776331)) (node (lf 12416524441) (lf 9371864810638310735902) (lf 12416524441) (lf 12416524441)) (node (lf 118211661586583) (lf 1157560355305472038) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827377979483) (lf 8707773012386257649686) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 9740205143287027277828) (lf 3162383) (lf 8707809049979369701414) (lf 9740205143287027277828)) (node (lf 1324083581899038754) (lf 6862891436130552741904) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1548449) (lf 9372026952319524274228) (lf 1548449) (lf 1548449)) (node (lf 6376087639) (lf 78074452492296) (lf 6376087639) (lf 6376087639))) (node (node (lf 9961448981879765196810) (lf 3359031) (lf 8560235117180634153034) (lf 9961448981879765196810)) (node (lf 855780697969049742) (lf 7896026202248525037592) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 120410416439435) (lf 9372063002007264231514) (lf 120410416439435) (lf 120410416439435)) (node (lf 16712081641) (lf 6567779557548658819084) (lf 16712081641) (lf 16712081641))) (node (node (lf 47830836387863) (lf 3342701) (lf 47830836387863) (lf 47830836387863)) (node (lf 1499191) (lf 8043735265026314502172) (lf 1499191) (lf 1499191)) (node (lf 14027399313) (lf 1157559254183215118) (lf 14027399313) (lf 14027399313)) (node (lf 66528305913909) (lf 7453376396575170412558) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10478164998020239958028) (lf 837756396606275614) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 138001260109979) (lf 9372080983420424912926) (lf 138001260109979) (lf 138001260109979)) (node (lf 5973385241) (lf 17248698450) (lf 5973385241) (lf 5973385241)) (node (lf 68727329366109) (lf 127553684439066) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1812045835) (lf 3375385) (lf 135253218738246) (lf 1812045835)) (node (lf 89464347826477860678582280) (lf 9371720687753653223440) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1736904) (lf 9371909859828724056118) (lf 1736904) (lf 1736904)) (node (lf 17114587343) (lf 7453223270889304653832) (lf 17114587343) (lf 17114587343))) (node (node (lf 9346855575561) (lf 3211591) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879702697) (lf 6198817663272125448220) (lf 11879702697) (lf 11879702697)) (node (lf 121509793849485) (lf 17248092168) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941613) (lf 137448349712396) (lf 1941613) (lf 1941613))) (node (node (lf 963857191877664914) (lf 3342709) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 105015642841239) (lf 6715398556030482104350) (lf 105015642841239) (lf 105015642841239)) (node (lf 1744981) (lf 10335035418) (lf 1744981) (lf 1744981)) (node (lf 69827109511223) (lf 7305604289999667413014) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 52228882882575) (lf 1116988373152940067) (lf 52228882882575) (lf 52228882882575)) (node (lf 8389107741) (lf 7527055302971760164908) (lf 8389107741) (lf 8389107741)) (node (lf 51133398212635) (lf 16778272890) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445872510601273245884) (lf 8707610890496253411364) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 42333143965709) (lf 3408159) (lf 137454523727976) (lf 42333143965709)) (node (lf 8560118009301034123428) (lf 8043708236831480463376) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729259986953) (lf 9371927876426256826426) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105567) (lf 7305712368694143107080) (lf 2105567) (lf 2105567))) (node (node (lf 6493974569610265067656) (lf 3457357) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 102816485367955) (lf 6862945485923151052828) (lf 102816485367955) (lf 102816485367955)) (node (lf 6375989263) (lf 738678858970333196) (lf 6375989263) (lf 6375989263)) (node (lf 138554573168812) (lf 7305586271203111387150) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 50029859676187) (lf 3244411) (lf 50029859676187) (lf 50029859676187)) (node (lf 3825655849) (lf 9371765731446508404766) (lf 3825655849) (lf 3825655849)) (node (lf 2007253) (lf 17248321572) (lf 2007253) (lf 2007253)) (node (lf 1144050661371592886) (lf 115458787917846) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 8191075032088930599054) (lf 981897974504865859) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228309039) (lf 7600869301964008489006) (lf 4228309039) (lf 4228309039)) (node (lf 138003676356811) (lf 1107994370789785670) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056881) (lf 7748524313849688014884) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 1122313) (lf 3514795) (lf 134151559610406) (lf 1122313)) (node (lf 10773132750418941878306) (lf 5829855753602429288464) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 499761) (lf 9371873826633658515502) (lf 499761) (lf 499761)) (node (lf 6241755165) (lf 1157559260491448428) (lf 6241755165) (lf 6241755165))) (node (node (lf 918820095555379338) (lf 3391789) (lf 7748542346939895201862) (lf 918820095555379338)) (node (lf 1062952877965025420) (lf 7600770210677578252312) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 58829979639883) (lf 9371927887421373104206) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023591) (lf 8559928838321111941132) (lf 2023591) (lf 2023591))) (node (node (lf 14295670931) (lf 3162467) (lf 14295670931) (lf 14295670931)) (node (lf 12685058227) (lf 7822257242551085383708) (lf 12685058227) (lf 12685058227)) (node (lf 5436448785) (lf 17248141326) (lf 5436448785) (lf 5436448785)) (node (lf 62129722695729) (lf 111060204470286) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 120409073868939) (lf 1080943082922598416) (lf 120409073868939) (lf 120409073868939)) (node (lf 33539064487963) (lf 9150512888952648220702) (lf 33539064487963) (lf 33539064487963)) (node (lf 135804116066455) (lf 11946696754) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827243499579) (lf 90170288537626) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 92919001391241) (lf 3293455) (lf 111062620389426) (lf 92919001391241)) (node (lf 11745435815) (lf 8043483056850111528976) (lf 11745435815) (lf 11745435815)) (node (lf 2105529) (lf 8855274924974350483510) (lf 2105529) (lf 2105529)) (node (lf 6376054863) (lf 7748272096877392019464) (lf 6376054863) (lf 6376054863))) (node (node (lf 87420906365067) (lf 3359035) (lf 9224317903835385970762) (lf 87420906365067)) (node (lf 855780697969049742) (lf 8043618169236979400728) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 119860459298954) (lf 88520082333708) (lf 119860459298954) (lf 119860459298954)) (node (lf 15638012073) (lf 8560027917512914272268) (lf 15638012073) (lf 15638012073))) (node (node (lf 1252047977422454807) (lf 3309935) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 30239992635415) (lf 9298140883638609985564) (lf 30239992635415) (lf 30239992635415)) (node (lf 12470404365078758056002) (lf 10066599958) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 1675407238955171892) (lf 7748542316153569624078) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 121506572230797) (lf 1144001175226703902) (lf 121506572230797) (lf 121506572230797)) (node (lf 1126004373065261210) (lf 6863008542915004121128) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384981) (lf 15838576673) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672658288700) (lf 137449289236506) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 5033385995) (lf 3490073) (lf 129755928952906) (lf 5033385995)) (node (lf 92919941079177) (lf 7895990169053459496976) (lf 92919941079177) (lf 92919941079177)) (node (lf 12027664488512367419458) (lf 9372062982216054931510) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 778333) (lf 6567788562548890320904) (lf 778333) (lf 778333))) (node (node (lf 44531361898505) (lf 3342663) (lf 44531361898505) (lf 44531361898505)) (node (lf 11879686289) (lf 6715326497336932417564) (lf 11879686289) (lf 11879686289)) (node (lf 15906611405) (lf 945844441561317384) (lf 15906611405) (lf 15906611405)) (node (lf 68727060930605) (lf 9076689873965052117004) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1253401) (lf 3309943) (lf 1253401) (lf 1253401)) (node (lf 135801968418967) (lf 7600842271570151194654) (lf 135801968418967) (lf 135801968418967)) (node (lf 14564368595) (lf 891801247240732698) (lf 14564368595) (lf 14564368595)) (node (lf 1684412239320891446) (lf 6567779563046216957974) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 86441664369572614550798358) (lf 963869282075574307) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16980091067) (lf 7896026213243641315372) (lf 16980091067) (lf 16980091067)) (node (lf 67626072694859) (lf 945853789087875122) (lf 67626072694859) (lf 67626072694859)) (node (lf 115457138711704186634616894) (lf 111061680865316) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 80999653353768227677749252) (lf 3195173) (lf 135256305746036) (lf 80999653353768227677749252)) (node (lf 8560118009301034107016) (lf 9372062961325334003728) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14027399367) (lf 7896134315027861192776) (lf 14027399367) (lf 14027399367)) (node (lf 2105565) (lf 7748524298456525225992) (lf 2105565) (lf 2105565))) (node (node (lf 7674638256168252833928) (lf 3277139) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 102266662445202) (lf 8043555121041219354652) (lf 102266662445202) (lf 102266662445202)) (node (lf 122609439695047) (lf 17248124940) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523751531) (lf 6125012664882062114830) (lf 8523751531) (lf 8523751531))) (node (node (lf 50029859659787) (lf 3416479) (lf 50029859659787) (lf 50029859659787)) (node (lf 3825639449) (lf 7822257243650597011486) (lf 3825639449) (lf 3825639449)) (node (lf 65426781003847) (lf 11141128230) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445950812216) (lf 135249997512726) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1318945) (lf 1117005965339246659) (lf 1318945) (lf 1318945)) (node (lf 8523341871) (lf 9150404811357684154414) (lf 8523341871) (lf 8523341871)) (node (lf 138003407855771) (lf 1157540566511796298) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105585) (lf 8560199067492894195748) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 22541666164741) (lf 3211529) (lf 7453376409769309945894) (lf 22541666164741)) (node (lf 99517413531813) (lf 7526956208386795044880) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788214909369626001440) (lf 9371927869829187059758) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353243) (lf 1157562559563251828) (lf 16980353243) (lf 16980353243))) (node (node (lf 43431850270731) (lf 3195187) (lf 8560235114981610897478) (lf 43431850270731)) (node (lf 26941189316623) (lf 8855148807692109463576) (lf 26941189316623) (lf 26941189316623)) (node (lf 99740291233317385855918146) (lf 9372081009808703979598) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 66528037642313) (lf 7453160222693544607756) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14295670941) (lf 3309923) (lf 14295670941) (lf 14295670941)) (node (lf 16443154611) (lf 9150422815860589019164) (lf 16443154611) (lf 16443154611)) (node (lf 14027448525) (lf 909815644944941070) (lf 14027448525) (lf 14027448525)) (node (lf 1153054011597586640) (lf 134149948997646) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 8043618172539944263818) (lf 783709902542848024) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11584834534455804051482) (lf 9150548917749667250206) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9076770979996205891734) (lf 13288874054) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139105067032763) (lf 9224110711864247484442) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 92369178460297) (lf 3457297) (lf 134152364916786) (lf 92369178460297)) (node (lf 1384489) (lf 7379409277394614468624) (lf 1384489) (lf 1384489)) (node (lf 9445588753034933305504) (lf 9150485880549023481910) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523603999) (lf 82472499068936) (lf 8523603999) (lf 8523603999))) (node (node (lf 96217938911371) (lf 3375425) (lf 9076897073632771997770) (lf 96217938911371)) (node (lf 7583703087) (lf 7896161310237346398232) (lf 7583703087) (lf 7583703087)) (node (lf 12249124504285802504266) (lf 137449759055994) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 136904835670185) (lf 97865930522636) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 87421443301523) (lf 3441009) (lf 87421443301523) (lf 87421443301523)) (node (lf 93694038668630720082395158) (lf 9372080982320913285148) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 120410953392339) (lf 909815645481811990) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664330421) (lf 8560235084195285319694) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1302559) (lf 1080956277062393896) (lf 1302559) (lf 1302559)) (node (lf 4094124077) (lf 9150404808059149271080) (lf 4094124077) (lf 4094124077)) (node (lf 14564368585) (lf 16375513121) (lf 14564368585) (lf 14564368585)) (node (lf 139105067245757) (lf 9224263834251578359834) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 10403045515) (lf 3277083) (lf 127557442535506) (lf 10403045515)) (node (lf 128104447402121) (lf 7896026197850478526480) (lf 128104447402121) (lf 128104447402121)) (node (lf 1468220762757849154) (lf 8043708259921224646714) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 761937) (lf 108860778528776) (lf 761937) (lf 761937))) (node (node (lf 82209907429036952849072136) (lf 3490121) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16174686353) (lf 7600770212876601507868) (lf 16174686353) (lf 16174686353)) (node (lf 1695823) (lf 1157554855733985288) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314407980) (lf 9076707888363561631756) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10268893321) (lf 3424633) (lf 10268893321) (lf 10268893321)) (node (lf 7010591510958326464662) (lf 6862999530218191224862) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443416787) (lf 1062938033081122842) (lf 16443416787) (lf 16443416787)) (node (lf 140204444672183) (lf 9076536757075279380502) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 105014032031895) (lf 1116992771199516707) (lf 105014032031895) (lf 105014032031895)) (node (lf 12684992669) (lf 7600977387255553949740) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608357357961290) (lf 1157560356110778418) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153061709118619870) (lf 134151425392676) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 81000834017453136398098436) (lf 3326245) (lf 7748524321546269409330) (lf 81000834017453136398098436)) (node (lf 59926403915789) (lf 6715317487938654404632) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614601) (lf 8855365009061525962828) (lf 114912455614601) (lf 114912455614601)) (node (lf 1777825) (lf 8560235080896750436360) (lf 1777825) (lf 1777825))) (node (node (lf 1728659) (lf 3424597) (lf 1728659) (lf 1728659)) (node (lf 33538661834789) (lf 7527055294175667142684) (lf 33538661834789) (lf 33538661834789)) (node (lf 999913480378728646) (lf 945844441829752844) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 8523751471) (lf 9076491716680959082510) (lf 8523751471) (lf 8523751471))) (node (node (lf 10404368998033204142090) (lf 3539325) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 8120639513) (lf 9150422816960100646942) (lf 8120639513) (lf 8120639513)) (node (lf 65426780905495) (lf 1157533967026012198) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775554777) (lf 7748434234160559046678) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 270353) (lf 1117010363385823267) (lf 270353) (lf 270353)) (node (lf 12819325087) (lf 8855274920576303972398) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029675162) (lf 1107996569813041226) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3219847) (lf 8560235096289913225252) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 548875) (lf 3293443) (lf 9224434976534976888868) (lf 548875)) (node (lf 303139) (lf 1135039055815114819) (lf 303139) (lf 303139)) (node (lf 12819226783) (lf 8855355985369596788782) (lf 12819226783) (lf 12819226783)) (node (lf 6241869901) (lf 1126015366369067090) (lf 6241869901) (lf 6241869901))) (node (node (lf 112710479093899) (lf 3309863) (lf 8707773027779420438578) (lf 112710479093899)) (node (lf 130304007577765) (lf 7895909108658213191704) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564270217) (lf 9372081008709192351820) (lf 14564270217) (lf 14564270217)) (node (lf 876579) (lf 5534662810227242549260) (lf 876579) (lf 876579))) (node (node (lf 14161240211) (lf 3375457) (lf 14161240211) (lf 14161240211)) (node (lf 11363716799950966136882) (lf 8043591149838238384156) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 999912930287337614) (lf 1107974028415385612) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1648386740367212622) (lf 8560027918612425900046) (lf 1648386740367212622) (lf 1648386740367212622))) (node (node (lf 102814874558603) (lf 3539327) (lf 102814874558603) (lf 102814874558603)) (node (lf 12416622761) (lf 7600977379558972555294) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415255) (lf 1157552658723962918) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445854497302006923448) (lf 8707754997987748134934) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 40134926016521) (lf 3195149) (lf 9076689888258703278118) (lf 40134926016521)) (node (lf 12081004709) (lf 9150269686876188377104) (lf 12081004709) (lf 12081004709)) (node (lf 2105535) (lf 9371765743541136310324) (lf 2105535) (lf 2105535)) (node (lf 16980353229) (lf 7305541231908302716936) (lf 16980353229) (lf 16980353229))) (node (node (lf 43432789794827) (lf 3391797) (lf 9076861042636729712710) (lf 43432789794827)) (node (lf 4228243471) (lf 7527046284777389129752) (lf 4228243471) (lf 4228243471)) (node (lf 120410416455883) (lf 9372062999808240975958) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621361844068098088) (lf 7748326142271943819276) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 116560313417880) (lf 3342697) (lf 116560313417880) (lf 116560313417880)) (node (lf 16443220149) (lf 8043699236229295472668) (lf 16443220149) (lf 16443220149)) (node (lf 16174948557) (lf 1062938032275816462) (lf 16174948557) (lf 16174948557)) (node (lf 2007157) (lf 7748434229762512535566) (lf 2007157) (lf 2007157))) (node (node (lf 51129237069837) (lf 981870486714081308) (lf 51129237069837) (lf 51129237069837)) (node (lf 105015911276699) (lf 9371927861033094037534) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120901719) (lf 17248632906) (lf 8120901719) (lf 8120901719)) (node (lf 139654822838458) (lf 108861986488346) (lf 139654822838458) (lf 139654822838458)))) (node (node (node (lf 900812294652559497) (lf 3277079) (lf 127556637229126) (lf 900812294652559497)) (node (lf 57727112241161) (lf 6420241635954756255760) (lf 57727112241161) (lf 57727112241161)) (node (lf 14228750536) (lf 9371900852629469298742) (lf 14228750536) (lf 14228750536)) (node (lf 14967038159) (lf 90169080578056) (lf 14967038159) (lf 14967038159))) (node (node (lf 927837191354318991) (lf 3522881) (lf 9224471030620763357266) (lf 927837191354318991)) (node (lf 7583703081) (lf 9372026936926361485336) (lf 7583703081) (lf 7583703081)) (node (lf 14832738507) (lf 738678858701897736) (lf 14832738507) (lf 14832738507)) (node (lf 1007723) (lf 129751768203276) (lf 1007723) (lf 1007723))) (node (node (lf 118209782161559) (lf 3178869) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107859607) (lf 7527046288075924013086) (lf 101717107859607) (lf 101717107859607)) (node (lf 117661972979858) (lf 1157559254720086038) (lf 117661972979858) (lf 117661972979858)) (node (lf 1135043461982617780) (lf 8707908115977032499214) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 52228882915343) (lf 927837185984978990) (lf 52228882915343) (lf 52228882915343)) (node (lf 8389107765) (lf 9371909852132142661672) (lf 8389107765) (lf 8389107765)) (node (lf 16711884953) (lf 17248993398) (lf 16711884953) (lf 16711884953)) (node (lf 9445872513900345131196) (lf 6567788577942053109796) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 15944059559941) (lf 3473693) (lf 129757942218856) (lf 15944059559941)) (node (lf 128104447385737) (lf 7600977371862391160848) (lf 128104447385737) (lf 128104447385737)) (node (lf 117661570236615) (lf 8855419042361449857082) (lf 117661570236615) (lf 117661570236615)) (node (lf 1827037) (lf 134149546344456) (lf 1827037) (lf 1827037))) (node (node (lf 97316510998665) (lf 3293515) (lf 97316510998665) (lf 97316510998665)) (node (lf 1378133375436873762) (lf 9150296715071022415900) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 52232104534031) (lf 1157503178955145228) (lf 52232104534031) (lf 52232104534031)) (node (lf 132507057627309) (lf 9224317869750525509644) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7969822190145161576584) (lf 3187075) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 9076653868811560468630) (lf 7896026205547059920926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443449557) (lf 11006148641) (lf 16443449557) (lf 16443449557)) (node (lf 17114783927) (lf 97866601611286) (lf 17114783927) (lf 17114783927))) (node (node (lf 122606218043535) (lf 1117002666804314179) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341807) (lf 9372026947921477763116) (lf 4228341807) (lf 4228341807)) (node (lf 138003542139035) (lf 1157552660871446598) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056895) (lf 7748434241857140441124) (lf 1056895) (lf 1056895))))) (node (node (node (node (lf 872488965) (lf 3416479) (lf 115459861659686) (lf 872488965)) (node (lf 29140078370853) (lf 1144050653250650147) (lf 29140078370853) (lf 29140078370853)) (node (lf 516153) (lf 8855364992568851546158) (lf 516153) (lf 516153)) (node (lf 8389369941) (lf 1157560359734657128) (lf 8389369941) (lf 8389369941))) (node (node (lf 112711552868493) (lf 3424553) (lf 8707809056576439468082) (lf 112711552868493)) (node (lf 846773498580074636) (lf 6641539518842936737816) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 50033081294923) (lf 8855419053356566134862) (lf 50033081294923) (lf 50033081294923)) (node (lf 1908935) (lf 6567680478356856487948) (lf 1908935) (lf 1908935))) (node (node (lf 14295441555) (lf 3490145) (lf 14295441555) (lf 14295441555)) (node (lf 12416622771) (lf 9371765730346996776988) (lf 12416622771) (lf 12416622771)) (node (lf 5436465169) (lf 1157516373229092878) (lf 5436465169) (lf 5436465169)) (node (lf 1974385) (lf 7748380186566983991310) (lf 1974385) (lf 1974385))) (node (node (lf 120407194820747) (lf 783705504496336912) (lf 120407194820747) (lf 120407194820747)) (node (lf 16711622825) (lf 7896134291938117009438) (lf 16711622825) (lf 16711622825)) (node (lf 135804653068487) (lf 1125991177113255974) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827377979451) (lf 9076707893861119770646) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 9740205152083120300036) (lf 3211535) (lf 9002956955159259398182) (lf 9740205152083120300036)) (node (lf 1324087979945549858) (lf 7379400270195359711248) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 2105533) (lf 9372062981116543303732) (lf 2105533) (lf 2105533)) (node (lf 6376087631) (lf 6567680476157833232392) (lf 6376087631) (lf 6376087631))) (node (node (lf 9961593097067841052682) (lf 3408183) (lf 8707809069770579001418) (lf 9961593097067841052682)) (node (lf 104465417232550) (lf 8855256894083166552088) (lf 104465417232550) (lf 104465417232550)) (node (lf 119860593524939) (lf 9372063014101892137072) (lf 119860593524939) (lf 119860593524939)) (node (lf 16175145161) (lf 7305649320498383061004) (lf 16175145161) (lf 16175145161))) (node (node (lf 47832447000599) (lf 3211631) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772796967) (lf 8043744272225569259548) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948497) (lf 1107974028549603342) (lf 16174948497) (lf 16174948497)) (node (lf 68727329169461) (lf 7748524301755060109326) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10537361549) (lf 1080950779503992862) (lf 10537361549) (lf 10537361549)) (node (lf 855787295844221082) (lf 8855211866882985787432) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8120901705) (lf 15570108449) (lf 8120901705) (lf 8120901705)) (node (lf 68727329366077) (lf 129752707727386) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 5033271307) (lf 3408153) (lf 137452242026566) (lf 5033271307)) (node (lf 89464347826477860678565896) (lf 7379481334988652527632) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1736908) (lf 9371927874227233570870) (lf 1736908) (lf 1736908)) (node (lf 14966972575) (lf 7748371176069194350600) (lf 14966972575) (lf 14966972575))) (node (node (lf 26939175854093) (lf 3227975) (lf 26939175854093) (lf 26939175854093)) (node (lf 11879702673) (lf 6346391615862070296604) (lf 11879702673) (lf 11879702673)) (node (lf 130305886871693) (lf 801729253485199368) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930667) (lf 7305712370893166362636) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 963870386017198226) (lf 3211639) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 135802505322675) (lf 6862972508620426952734) (lf 135802505322675) (lf 135802505322675)) (node (lf 1531274456747122770) (lf 10805788698) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 66528440148023) (lf 7453178242589612261398) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 52231030431767) (lf 1116988373153112110) (lf 52231030431767) (lf 52231030431767)) (node (lf 12685107381) (lf 8855220876281263800364) (lf 12685107381) (lf 12685107381)) (node (lf 67626206978075) (lf 17249026170) (lf 67626206978075) (lf 67626206978075)) (node (lf 2089087) (lf 9076545771971115532324) (lf 2089087) (lf 2089087)))) (node (node (node (lf 42334217707533) (lf 3440927) (lf 134156257230956) (lf 42334217707533)) (node (lf 8560081976655523119240) (lf 8855364976076177129488) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12101532535098593321030) (lf 9372026955618059157562) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1826977) (lf 7453286321284087955464) (lf 1826977) (lf 1826977))) (node (node (lf 7674566190327676371080) (lf 3490125) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 837769598330101906) (lf 8043537106642709839900) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 114912858300615) (lf 747686058225090572) (lf 114912858300615) (lf 114912858300615)) (node (lf 131957301805228) (lf 7453160223793056235534) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 50029725442059) (lf 3277179) (lf 50029725442059) (lf 50029725442059)) (node (lf 3825655833) (lf 7379535385880762466334) (lf 3825655833) (lf 3825655833)) (node (lf 1761367) (lf 1157552658589745188) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 127553416003606) (lf 2039929) (lf 2039929))) (node (node (lf 8191210140627843104918) (lf 1080977167783411747) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228309023) (lf 6863008546213539004462) (lf 4228309023) (lf 4228309023)) (node (lf 138003676356763) (lf 1126008769299300422) (lf 138003676356763) (lf 138003676356763)) (node (lf 2105599) (lf 8560181053094384680996) (lf 2105599) (lf 2105599))))) (node (node (node (node (lf 13745036271621) (lf 3547567) (lf 135251071254566) (lf 13745036271621)) (node (lf 10773096719422698307588) (lf 6346364587667236257808) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 499745) (lf 8855401021365870575662) (lf 499745) (lf 499745)) (node (lf 8389369885) (lf 1108015261510713452) (lf 8389369885) (lf 8389369885))) (node (node (lf 918828892453707914) (lf 3457325) (lf 8560199086184591867974) (lf 918828892453707914)) (node (lf 1062952877763625100) (lf 7822131139562495524888) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 50033081278475) (lf 9298239990318203011150) (lf 50033081278475) (lf 50033081278475)) (node (lf 1630375) (lf 9076437672385918910476) (lf 1630375) (lf 1630375))) (node (node (lf 12147990681) (lf 3195235) (lf 12147990681) (lf 12147990681)) (node (lf 134702859460787) (lf 7896044218846057807900) (lf 134702859460787) (lf 134702859460787)) (node (lf 7583965257) (lf 801729253887852558) (lf 7583965257) (lf 7583965257)) (node (lf 111225898279994892218925104) (lf 115458251046926) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 6862900449933387776138) (lf 1080943082922860560) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 67624059232283) (lf 8043735266125826129950) (lf 67624059232283) (lf 67624059232283)) (node (lf 9076798002144061571270) (lf 11946434610) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13946306041455445885018) (lf 7453223280784909303834) (lf 13946306041455445885018) (lf 13946306041455445885018)))) (node (node (node (lf 110511187435657) (lf 3375377) (lf 115460666966066) (lf 110511187435657)) (node (lf 12282306727) (lf 9371648630159615164432) (lf 12282306727) (lf 12282306727)) (node (lf 1450145) (lf 9150422830154240180278) (lf 1450145) (lf 1450145)) (node (lf 8523604055) (lf 8559928836122088685576) (lf 8523604055) (lf 8523604055))) (node (node (lf 96216999387275) (lf 3391803) (lf 8707908148962381332554) (lf 96216999387275)) (node (lf 104465350049934) (lf 7896125281440327368728) (lf 104465350049934) (lf 104465350049934)) (node (lf 119860593516682) (lf 141302814277665) (lf 119860593516682) (lf 119860593516682)) (node (lf 136905372803273) (lf 91268860657676) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10256777044239291973655) (lf 3342703) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 65424633258023) (lf 9371927859933582409756) (lf 65424633258023) (lf 65424633258023)) (node (lf 1522263958689046594) (lf 10805755926) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 139104933028053) (lf 8560199055398266290190) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12684861581) (lf 783718698635870248) (lf 12684861581) (lf 12684861581)) (node (lf 1126003273486450842) (lf 7379517376979811090472) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14564384969) (lf 15839010924) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672121417788) (lf 7453376403172240179226) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 9597722763) (lf 3522841) (lf 134153975529546) (lf 9597722763)) (node (lf 128104447402149) (lf 8043564121643404345360) (lf 128104447402149) (lf 128104447402149)) (node (lf 12027664488512367419458) (lf 9372080996614564446262) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 778329) (lf 7305658325498614562824) (lf 778329) (lf 778329))) (node (node (lf 44531361882121) (lf 3408201) (lf 44531361882121) (lf 44531361882121)) (node (lf 16174686381) (lf 6862900449926877265948) (lf 16174686381) (lf 16174686381)) (node (lf 14832738445) (lf 1157540562082611208) (lf 14832738445) (lf 14832738445)) (node (lf 62129722466349) (lf 7748542315054057996300) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10330573028833030774806) (lf 3342711) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 105015642742935) (lf 7895990176750040891422) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564368595) (lf 909815645750247450) (lf 14564368595) (lf 14564368595)) (node (lf 1684415537855774774) (lf 7305649325995941199894) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 86441664369572614550798350) (lf 1116991671687872547) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12685058221) (lf 9371765739143089799212) (lf 12685058221) (lf 12685058221)) (node (lf 50033349713947) (lf 1044932980890206258) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204578889951) (lf 115459727441956) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 81000833945388945089052676) (lf 3227941) (lf 137455329034356) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 9372080975723843518480) (lf 1417261) (lf 1417261)) (node (lf 14564270279) (lf 9371873840927309676616) (lf 14564270279) (lf 14564270279)) (node (lf 1810593) (lf 9002902895471056437256) (lf 1810593) (lf 1810593))) (node (node (lf 1237139) (lf 3293523) (lf 1237139) (lf 1237139)) (node (lf 102266796662930) (lf 9297933718055750565916) (lf 102266796662930) (lf 102266796662930)) (node (lf 113813078204559) (lf 801729253753634828) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584178255) (lf 84671925010446) (lf 7584178255) (lf 7584178255))) (node (node (lf 50031738740763) (lf 3441021) (lf 50031738740763) (lf 50031738740763)) (node (lf 8120639541) (lf 7896044219945569435678) (lf 8120639541) (lf 8120639541)) (node (lf 47834326425623) (lf 17248337958) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445145505848) (lf 137449020801046) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 270367) (lf 1135020364117164099) (lf 270367) (lf 270367)) (node (lf 8523341855) (lf 9371765740242601426990) (lf 8523341855) (lf 8523341855)) (node (lf 138003407790235) (lf 1044946175029739594) (lf 138003407790235) (lf 138003407790235)) (node (lf 3162371) (lf 8707773020082839044132) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 40133852209157) (lf 3227913) (lf 7748524314949199642662) (lf 40133852209157)) (node (lf 98967590600869) (lf 7600743184681767469072) (lf 98967590600869) (lf 98967590600869)) (node (lf 1564861) (lf 9298239972726016966702) (lf 1564861) (lf 1564861)) (node (lf 14832853149) (lf 1126035157578367094) (lf 14832853149) (lf 14832853149))) (node (node (lf 25840603766799) (lf 3227955) (lf 8707809067571555745862) (lf 25840603766799)) (node (lf 3288719399) (lf 9150296712871999160344) (lf 3288719399) (lf 3288719399)) (node (lf 99739700883462732043010058) (lf 9372026969911710318676) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642281) (lf 9076473701182937939980) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 98966516727954) (lf 3342691) (lf 98966516727954) (lf 98966516727954)) (node (lf 12416622757) (lf 9297996768450533867548) (lf 12416622757) (lf 12416622757)) (node (lf 14027448521) (lf 1157536164438687758) (lf 14027448521) (lf 14027448521)) (node (lf 1153054011597586608) (lf 135249460641806) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 8043618171440365453450) (lf 1116976278524944408) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11585104751533025091610) (lf 9371909846634584522782) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9076798002144061472918) (lf 17248600134) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139654890217690) (lf 91269800181786) (lf 139654890217690) (lf 139654890217690)))) (node (node (node (lf 109961364504713) (lf 3490065) (lf 135251876560946) (lf 109961364504713)) (node (lf 26940786663461) (lf 7526983229984559317008) (lf 26940786663461) (lf 26940786663461)) (node (lf 581699) (lf 9371846809433940754486) (lf 581699) (lf 581699)) (node (lf 14967070935) (lf 7453160220494521352200) (lf 14967070935) (lf 14967070935))) (node (node (lf 113810124955787) (lf 3408193) (lf 9076843034835289964626) (lf 113810124955787)) (node (lf 3288703017) (lf 8855401009271242670104) (lf 3288703017) (lf 3288703017)) (node (lf 100344827939109294114947084) (lf 725156514947497992) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117024664621220008) (lf 108861046964236) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 100615582834835) (lf 3457393) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730989123407757334) (lf 6862945487022662680606) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 118211795902611) (lf 1044923634303172630) (lf 118211795902611) (lf 118211795902611)) (node (lf 138555110105300) (lf 8707809036785230168078) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 17044242358287) (lf 1116985074618007587) (lf 17044242358287) (lf 17044242358287)) (node (lf 4094124061) (lf 9371765736944066543656) (lf 4094124061) (lf 4094124061)) (node (lf 16711885013) (lf 16375881844) (lf 16711885013) (lf 16711885013)) (node (lf 139105067180253) (lf 8707773014585280905242) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 13624270987) (lf 3293467) (lf 129756465823826) (lf 13624270987)) (node (lf 97318121808009) (lf 9371765723749927010320) (lf 97318121808009) (lf 97318121808009)) (node (lf 118211393167559) (lf 8855364999165921312826) (lf 118211393167559) (lf 118211393167559)) (node (lf 729169) (lf 111059801817096) (lf 729169) (lf 729169))) (node (node (lf 82209907429036952849055752) (lf 3539273) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1466419) (lf 7822131141761518780444) (lf 1466419) (lf 1466419)) (node (lf 44535523139655) (lf 1098966828892192776) (lf 44535523139655) (lf 44535523139655)) (node (lf 13429734148749316948012) (lf 9224281840953506480140) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 12416393367) (lf 3449251) (lf 12416393367) (lf 12416393367)) (node (lf 9076653869361651925158) (lf 7896017198347805163550) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1745107) (lf 1157559254988521498) (lf 1745107) (lf 1745107)) (node (lf 16712130775) (lf 91269531746326) (lf 16712130775) (lf 16712130775))) (node (node (lf 122606218076311) (lf 1144014369366392867) (lf 122606218076311) (lf 122606218076311)) (node (lf 16980091053) (lf 9371864818334892130348) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608357357895706) (lf 1157562555134066738) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445881521099733975230) (lf 135250937036836) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 86321394720907) (lf 3162407) (lf 8707755013380910923826) (lf 86321394720907)) (node (lf 11068316686594672459788) (lf 6862891440528599253016) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 119310502125705) (lf 9298086866831360507980) (lf 119310502125705) (lf 119310502125705)) (node (lf 2105553) (lf 8707809033486695284744) (lf 2105553) (lf 2105553))) (node (node (lf 10403111059) (lf 3539285) (lf 10403111059) (lf 10403111059)) (node (lf 64324987412517) (lf 7600842270470639566876) (lf 64324987412517) (lf 64324987412517)) (node (lf 8191291231262545068174) (lf 1157540562351046668) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7583948847) (lf 90169483231246) (lf 7583948847) (lf 7583948847))) (node (node (lf 10404369013426501148682) (lf 3359103) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12416639157) (lf 9297996769550045495326) (lf 12416639157) (lf 12416639157)) (node (lf 103367511432038939215052822) (lf 909818394999078950) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905641238745) (lf 9076599807470062682134) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1319071) (lf 1080983764853276739) (lf 1319071) (lf 1319071)) (node (lf 17114325179) (lf 9297996778346138517550) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029609626) (lf 1157552661676752978) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227907) (lf 9224317882944665042980) (lf 3227907) (lf 3227907)))))))
set_option maxRecDepth 524288 in
private def p40589 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x215a90dd2150fde1fd462987f318aa1a7461f869f177e1b343f88c570fca10d437686eb232a309c39583c7088a311c2d5860f0f7248664bb9217902223f42a952158fea1fc437587ef18a61fcc62a869d187e484e222873ea4231a746d94d6582e21e446b2520f8c2e06b2904c0fd01ee4822906c675087610bc07c81baa41703dc0f752099a8e38043f7867b0cda37ac2cc85771899481e217842710020eca902c3ad020a0bda500c6c908821f44500868aa407110402984a0a40301740d051ff8fea1fc437551fd8a7623d600488f51266200a8fdc3ad032d47e601791f790fe206e4b3881aa2671fc43f7879f0bea2002444c8892266116a8fac10723e7017400651f18fde193434151ef8c3e06240dd51ed87fa06340f851eb8d721e2257bd1eb07820ef457b51eb95e20f2c58f51e9a37e23028f3d1bd0359061e213866d03e106160c381850019479602d800ca3c719943ea897f120d478640791df914e0c2a8eec401059a476e11982aca3b30f7411351d784020f4c1fc843ca3ab0b2c14a419d80b200320cdc19d0016066a601c51f0c8247346018683094e474e2de844e8e4b1fd42958724a3a303e400651cf8fea1c928e6c6190c36113a8e5c8bf0839471e388870a9807147c8e38682970701842814b519706028c0508b5097072e0c04f8c02a393087413a51c788ee13fa8e2c0f9023d470e1b0869506b9470602c8092a217205c4894843a216210a8dfc81112b946f6332886312ea24228dbc605236d09fe20e827f117e46ee4ba8894a36f18b48db430387ca0c0a8dcc2010c5202440dd51b78b4614cc332854f121246d64ba88fa921f2054487866491df2444477497f930225fa8d9c13310b321648d8c96b108546b635a82749fff3ffc2eb8ffa86070eec1b582e1083a46b418151af92ea229a8d6c8a712ea22fa8d5c5c30f0d46a60bf88f310b7254442d51a78b56154a8d2c56d0655468e0d1811ea3430ea41a582f6a33f1af43c4519d95421cac54f519b85a60f5c10e828ea333080c8bb867b0879465e0d6830b10ca257c4545195843a0f5c195519384ea1a44135519187ae0b4c21e518f863e089a0f5c1ff03d546361c68224a317189c3e651899b32365421e51879ae635dc21e518587f20eba8c1c31f2303094c1125123a246210a8bfc5c122ed45f618c811ea2f71a5c8245179840617140b351778406059a8bac1ff07fa07aa8b9d123110145c688188f2a2df02cc8b6d165119d45ae86b88e0a2d302cc8b3c88322cb254441851638abe411245ac9811169456607e9158a2c31a4c821515f8fd2185c20e81ad117e25d4431515d883a24fc4a088c2a2b70a3411351598abe15228abc97512754556479915392a225b2494c96712511fe63fc89290db545461948226a29f445c1164917922e1a2a8a6c885108f24cc423514b8fea1fc43f78c9d0dfa325a8a4c2a51a29062e33a866d0876109c0c585fd020607ba8a3c6750cda042408285fca28b19fc21d8439011e03c28a1d12d08b1234e48288d2a1e343c425247ff8ffe00228a0c87310fd44fe33d866d0abe151c090815d0b3d44f63fa87f1094a127c36284b90dd636ea89dc3190abe049289cc0fb0019202600488079012201a89bd0ef08b120364068888a26b222422e9133901a2352898c7fd087e233422e512f888644a2417c96b105d444621f84e5222144b64698905110d31463fa87f30d421a8c628512b888615d4894c45d0a76449e466912392d623c2888c6c517a1440e4a888e290031fc43f788010f3d1fde3fb800892370824881487d901a21f2400c801123636b2868c4cb089d246e88886750cda200448d85fa8a73110c29c491b88861724104912321a21a2c48d880511ea14e42a680fb089e4496255800ca2471fd43f89112a2231fc43f79110a1cf0024873821a988b1c1437e8c4484630824118512188861cac39482e5221a14e247bc90511ed446e88d868aa23f110c397911d8d1614e488dc91b223324cc47a51178d1622044b58916a22b03dc006511389921baa888c42f084e0ebc3d0510f888614ec173910d91ee24144514231854a08c2400c7f10fde17c440087a0a21725ac44e5109848a08ba87bc68b21ee0b9a883d0d711390b8e171889d0ffa22041175105866a3522881c33705cd440648d868a90e7259c43950ffa1fa43dc34550fd85fe0b92412c967104943ee22086c521e943e63f987f10ac21cfa87bc91b114324cc45050f3894643c600488e321c725443ff50e18abe113a400c42f084e0ebc2e487f50fe2438437588010d92369a400c4b90b922002611c7511845200687888011232438c6d350f191c635446d3844100aa128a870c10921a2438448c880111c635446d38dbb0882015425184a5097613a487950e1a1c211046d350e1a1a243825e8d0f109492f3e3fa87f117a22f3a473c90511cd43d687884a2a1e733d48728d14a1e3436c47150efa1ba238260fc4410d152f463fa87f10dae1b6460f4bcf97a21b4c5e750ed82020032875c31d0e8143a600490e790e6259c3fb50e580ae0032871c44121c3082434550df922e43764b588cca1b7200486cc9190d152fb63f987f117da30443958c12a1af25ac44050d5887e11046f150d3841235da868c6c11b75433e1048230a19b1fcc3f887ef0eda0ba43a050cb84160b8a29ac4430a69) (ReplayFast.packedGroup 6 0x230c48681cf02b1224e4b487ef0fe631543f88c5723be1cac613895d15660df43fa8c53188e30fc34e85af0a2e0a7c21c842f0532083410e8473177e237c163824f102e224a8efc7ef0fe631544ae8ab306fa48243fa8c53188e30fc34e85af0a2e0a7c3f88c570fca38543bc86d312c2310440988db08e625a63f7895d1566311c61f8015004a25a452f495d989e1fbc3fa8c530fe631546238c3f0d3a16bc14f87f118ae1f9421c842f242a484c08d8119184e2c3c1e383770ef225744ad8299101e08348ef5213989e1fbc3f98c550fe2484c62b5215a412313c3f787f518a61fcc62a829f0fe2315c5eb86d51c2a484e395921292bb01943f787f518a61fcc62a8c47187e1a742d787f118ae1f94402895d0da6297c0478c40a427046c61352098ada313e2268c47988e113c33f8c4f002a19ec909848b0d361fbc3fa8c53188e310428987f118ae1b4c30987f318aa1f9421d84392412019426088eb11da203c409893b12f21c5c20a82c90f72297c39580f3184e04548725213853e1fbc3fa8c530fe2315c6238c410da6313c00a87f318aa10e421a84791c121a7c66e8bbea4131fbc6238c41189e005433f843b087203d490a8a5e988f11143f787f518a61fcc62a9209177e1a7c1bd87f118ae1f9462387290b56183c9155209a4120a7c91492131c2948b63f987f10e7d48a63f787f318aa1fc462b8729088a311a4aec7f10fde315c1e686170fea314c28d82c903fa1fcc62a87e508761de44ad895d101e2044431883b121606ac06d866502d2071c04d818716d948263f787f118ae48a43f98c550fca111462387290b56183c904869b24571de44ad880f11f6154a904cc4f002a19fc33d8439086a386e2458cdd8d2e09ca627c29f0fde1fcc62a87f518a61fc462b8439086a313c34d869f177e386c66e82750daa1b4c5eb8c41043a111461387470e56338270dc7ef0fea314c3f98c55189e1a7c5df87f118ae386c01d80391566297c0fd851b2412310430986d3242a019406f8839101e23ac26052158fde1fd462987f118ae1b4c14f8439085e340c037829517ad48263f787f518a61fcc62a8c4f0d3e2efc01c8a5f00762acc90a8e1b053e19fc33a843b085e48ac26d8445245a48245eb806b161e4834918c1bb245f018400652098fde1fd462987f318aa1a7c5df829f0fe210e42178299241208743a3522d8fe21fbc62b87f318aa311c394829f0fea314c21c842f1a06341436a874717ae087414c522b8fde1fd4629851b0fe631542d981fb00ca488e06f8df590762044428815a839f04a43f887ef18ae1f94336843b084e185c1e68665035610740e7816903de2db2627cc4f245237d491152298fde1fd462987f118ae1b4c62086d517ae0a7c3f98c550cf610e421a842f06f60df41bb9215177e2acc613821d22ee0a6407b922781120032911c7ef0fe6315462387f118ae1ca4911873f19c1488e3f787f318aa311c2d587f118ae1ca43f2877912c2204c448895d102220ec3fa8c53189e1b4c62086d517ae0a7c21c842f1c36235c14c8489041a382c1278747043a2efa46bc065011e297c0fe88d6989f0a7c627521586f60df45df803b1565386e16382c9177e00e452f4df5853e1fbc3fa8c530fe2315c2228c410da6313e66e84891c11235e28d80de88df1e2c1da429f8fde1fcc62a87f50fe21bac14f85ab0b5e386c623430585921c5a14fc29f0fea1fc437583050d9a1fbc3f98c5518ae1f9433a866d242a1ca43958c47184e046c08e84c9088a2acc5878c3f03f6185c1e6846f101e218c4b981a90f6e05a42fd8c4f0bb2176c6fa446f8fde1fd462985170fe631541be81fb0fca19ec336884f11ae256c0ab846f0eee04a42be87490b36313290ac3050d9a1fbc3f98c550fea314c3f88c570fca19fc21d8439242a2c3c0fc8617079a20143dc841906f60df44b9897b177e2acc4078815127621a438b81ad0a2e146c0328c3f14be00ec07a52158fea1fc437586ed060a1b343f787f318aa314c3f292150ef2256c4ae8963101e204440a8973127a21549118ab303f6056c00a896914be4896164851b0e2d488e3f887ef18ae1f9408c8117188e309c3079221878e1ee290ac37d06ee2acc08b8c26900b0f3430b87790f72256c3fec97512e50a7e3f787f318aa0a7c5df837b0a621fc41828c570fca1ff440249698cfe10ec21c89689c37111461f4969811e03d23fec7290b56183c3bc8551236a256a14fd0f90fde1fcc62a92150fea08f43f886ed060a277c62b8435053e309c8ca810905ee0e4c3fe8729100b157c62347fd9c161a443468d891c3644cc70e822f0d8e220444287fd100a25a44a9879b0eae487e2e4856f0a950a7e3f787f318aa30fc2d787f518a6145c3f883050d9a315c3f28439084e1cac1bb8e0b0ef21a444ae8d89102224f438b829f055e2fda90ac6b50fde1fd43f886ed0dd6484c18287f318aa315c21a8e0b0e56309c8ca81092429484e3f987f12425486e90986eaa42b1fd43f886ed0dd60034044919a860b1fbc3fa8c530fe6315434e8c3f0d3e2efc34d86cd0fe2315c3f28439086a485490d82df0dda1bac26c8445188e1ca4307920904ea083410e8c27078e0ddc18287b9115248764af8976a4131fc43f78c570fe6315462387290fea314c34e8c3f0d3e2efc01d847b2412466c0914857902e)) (q (ReplayFast.packedGroup 6 0x183c3f2867f0cf619d4336843b087210bc0dd8b3b079a17442fd85ff0f1620043db8973101e24ec31d913f01ea122c53a869b060918ee3f987ef0cfe19b434a84fd1afa36042718c9a8ba313843f987ef0cf619b465685d10a9216622e8c7ef0fe61fd465787e50cfe19ec21d8439025205740a3814501ea122c0e78bab14ea1a6c1f7816d0a9f0b2438b81d5127214364c0886a89c319ec33680fd01ee166226fc7f30fde105c3fa8caf23fe132430787e50cfe19b426f84e10a9e199428684fd1935153e8ff84c9082e137c26c8675087610bc32c85d10376153a2e8c7f30fde19fc33680f90ba232b45f48bab0c76326c8f984fe97d303e4317c18f001917463f987ef0cfe19b4317863319362eac27f80bf0019153e30787f30fde1f9433a866d0ba232b42fd85ff0a621e2c2a787b7243a23f22e8c54d0fe61fbc3f2866d0876109c8db8633194e2eac0f7814501ee0482270c60f0fe61fbc3f2867b0cea19b4483890912162064407881110d6218c47d897310a2154c2a787b70e5e14c43c58c2f0bf232b43c885d90baa14cc2e88c71035235646538b3b0306166408b8bab02522b240ea840f02ad137e3f987ef085e0f341e083cb167631c45f481852371105e2a6844d08d247fc26c84c90972183c3f987f10fca1ca42d5855311f623f44078811121225dc3dc87b1082e1cfc86a87e51bd637ec682804f0d96137c89b84a089bf137c270866498e7056c49e81ac929f25ac4a74c55873643da629c2550449200e4018008989f0ce40e74c4780b2061a171c20905c52f5e0ae80f7029d2e363fa87f10fde2e345eb8cb098831fcc3f890ea987f03d45394c2b8d462f22613c6d31b752f0e34f8bc298131fcc3f88119022e1d1a5efc7f30fe21fbc659874f19512f5e36b8bea971b1fd43f78b8c978b1fd43f986bf0fde32bc5638bc918f21a8c0148cda977f37748828d8c971b1b4c36c8be696531fcc3f8811302221d1a55cc56d089d29ae3a78d4892bb10d421791a49083122422542c3902e2102141c43905061fbc8ff87f1190e1fd4641842f05320b0a49fc2431b0d224e0df8d2488ab0a0c22a91ff112522561be8df488ab47fc3f787f1190e1fd464182c397be1b546dd429f88aa437c345428385060ca416142838fe61fbc64287f519060a0c5e2869f1b661fbc3f98c850fe2321c6e0872919020b0c14f87f519060a0c5e282c706f601948ff8439086a109c348868d055e30246dd87af063204741af8b29039e07e41f6915e85870894141c29f00ca08343f787f3190a1fc464387f519061f9449f8c730b5e145c34e828317be0874615872b078e0ddc3bc91e112b50a0e16186d507960a0c38b9157112924fe14f8065041a1fbc3f88c870fea320c49f8015007229ac0fe82c90a36037c41c880f112a2574615821d17be1b541e5828292bb1fbc49f803b157200e453587f3190a1fc4643872b12b924fe14f87ef0fe632143f88c87127e1cac3948c2b1902087408e89698cfe10ec21c8099012e015c079493f853e019410687f30fde32143f88c870cfe10ec21c896914d603cc02b893f1652025c30b83cd043a30ac1bb8b0f83f2465a49fc29f23fe1fbc3f88c870fea320c045893e92d347fc3f787f1190e1fd46418969043a2f7c36a83291c2925a63fa87ef1906146c16481fd053e019410687f3190a1fc464387e518560f1c1bb895d15720c2c45388a9101e204441c88bf10ca036c20e8969241e2ca24b4c09b0fe61fc43f7843b035e04640c38747171a07146af495d8fe61fbc64285b306ee1fc464383c70fea320c28d82c903fa0a7c032820d0fca19b421d84270616229c4078839109e22fc06d8157083a026c09481cb03e62e3214fd1ff087210bc14a829f0fde1fd464191ff0fe2321c49fcbdf0daa454470a429f8fde1fcc64287f51906257434e8c730d3e2f144b48a6b23fe1fc4643872b0e5230ac640821d17be0a7c49f49698cfe10ec21c803901e925768ff87f30fde32143f88c870fea320c4ae8c2b161e2efc10e896917be2ca436a8e15023a1ca46404bbfa3fe10e4217829504452c3e3f7895d065230aa4b4c7ef12ba30ac4b491ff0fe2321c3fa8c830cfe10ec21c821d04ce2f7c07a829f14d525768ff87f30fde32143f88c8705f21cac4ae87411c2925763f787f1190e47fc3fa8c83087210bc4ae4a5f86be0cdc0e74969885e47fc21c87ef0fea320c3f88c871c12257636a829517bd245648a868a91af235c379493f823a2ca249ec86312ea213a46fc813127d235e21c842f051d224e21c842f05210a7e0d182770daa01ac04c8d02839f1fd43f987f10fde1f9462b8c5318aa311c61f85170b5e1a744ae8ab303f60df44498bd705861b5438b893d102221440ad81cf00ca1fbc4ae8ab3188e30fc33f843b0872005401280f514bd073e3f787f518a6311c61f85170fe6315434e87f118ae224c5eb86d50fca0b0c38b893f10262434461893d1022214449d880f10c6482414f8e150e56309c4ae8ab306fa07ec62785af023a055c0e78b0e91271fbc3fa8c530fe631546238c3f0d3a0a7c3f88c57087210bc8ef872b184e224c62086d31c120a443fa87f3043a1afa449c7ef0fe631544ae8ab306fa07ec6238c3f0b5e1fd4629851712d2224c0328091011e2c3c52f82c911ae20e441d883d101e2044409886310a2) (q (ReplayFast.packedGroup 6 0x31c20d5cc710d2231c40d5867f079619ec0e88697091520f64a0889083a306ac1e5813d08f600f40e880e112ba43e40d587ef0fea32e45d48c710fe632bc09e8ac70b6601943f88cb10fca19fc33a866d086a109c1118081011645140068b3908aa185c1e6869514d60d8428280ff096620f42fd8be919550ae60fd8c7283a31fbc3fa81ab179232e45d487f3195e04f456381d1057236221e5c13d00862f1215cc69518e109fe3f887ef0fea32c430b860f1672047464f41d18fde1fd465c8ba90fe632bc09e8ac706fa16cc0fd87f119621f942178427025203dc0ab800d10a2016440883af118231bc1e083e9083a0b1415f8a7301022f9a0d5c7ef0fea32e45d48c710fe632bc09e8ac706fa16cc0fd87f119621f9421a8d81232a2f9c1e581ab025203dc0ab814b10a208cc4088c2111820fcc15c841c83571fbc3fa84351b0246545f38c71085e0cac12a820d19722ea409e8ac70fe232c40e88c9f0c1e06ac13f8c8483a31fc43f787f519622f9c1e58cb9175204f456381fb00ca1fcc6578115023a003459c89690106185c0d6844514e6218c63c82c112ea07426c4c435084e0d840e7812b1a8e35043b88d489b030ca44aec7f30fe2257439f4a6b8fde1fd465c8ba9027a2b1c0e7812b18e21fcc65787f10cf619b434b86950e7e15742cb8ca502a229aa13fc7f10fde1fd465883cb19722ea463887f3195e04f4563837d03f601943f2823318420fcc15c827e9ac703fc0ce4d5992be214265ccc47001a03e465c4d319672185c49c893d02ad343e460841c988f10ec02b8c46997319b421d8427241532061d98c6e98e331c46409114995b1e2c2fe8caa99031fd43f887ef087610e4213805700b23204156818718422ea404f8a730106020422a86f319332e346dd4c718fde1fd409e8ac71a7231c4640800d0fea1fbc336843b086a109c07c80fb03de0d745d48c858256073a641c435085e03ec1954c818fe21fbc3fa8cb10cea19b4217842700ae016402d8d0f10020ed42ff8d3118de1e446554c719a721fbc3fa813d158e19b421d8435084e026c0f98ba9025606fc0e7835d01f6003402c8d50985747a420e48b383f6488a435c85112be20ea107cc9f023a30b20d5c7ef0fe61fd4657813d158e0df42d981fb00ca1fc46588d4702ae1ca4395884f193e30b4407811d10c624e459c413d80ca083c09e81290fea1fbc3f88cb10fe632bc21d800d00ae016402d8c2b030e2ce45d481f90c2e24e4432881111fa05040d58c71039e051c652856d0b4e154c64f41418fe21fbc3fa8cb10fe632bc394872b193e046c616413d82521fd43f78a090fe232c43f98caf0fca04f40858141027e040408180ff17522ce465281cf0eda169c3a7837107de358c7028ddd02da05ac8908c6f0eea481c40bc965067e205c45941ab8fe21fbc3fa8cb1079a185c0fc87e50cea19b41f78c81035621844348819102a21ac4bd81d50f6a18cc3c585ff195532061f787ef0fe61fd465783710fe232c41e686170fca19d4336842f084e05b40b58cab18de17fc1d7878b10020b7c3da833d12e222b64c088ac98e31fc43f787f519620f3430b843b030e2ea409487f3195e1f9433a866d085e109c6af8d2d02da05ac0e28cab18de17fc1d7878b10020b7c3da8d8912e20d4440c81cf115a0dc419e420f887210d42178427041e4662615c7f10fde1fd465887f3185632ba107c065041e003421d87f10fde1fd465887f3195e1f9433a866d084e03e407e810f021a042c0f78c9f185a1d1c59c8ba90c1e1ca41e38cb91272357c434816d102a32ac4bd8c2f8bfa1e2c3da420f88761fc43f787f519621fcc657866d084e015c0f98ba9041e2ce4615c1191812021c0428c9f08aa1bcc5f38729111b1b6470a420f83ee016402b801500ca1fc43f787f519621fcc65787e5087210bc2138617079a24e4431880f111a22fc6158be7185e2f241bd82bf083a0fcc1f783e91842073c63782ad230a08a4174824b041e30b2617c7ef0fe61fd4657803b006a31e453982c103a130ae3f887ef0fea32c430b81f700ca24e4431880f1072015c00a8439085e109c040808914e6115428a80df05760b146108bc9055a09548ff829083a31fd43f787f11962185c28c87e50b5e07e448486650c72329445f8839079a19ec21a80df01b6005401281d1158e10748bb8371028e073a5f4c1f902da18cc8de81aa97870df43ba8bab82b6258c42ac91110a92cee02f800c959303e48f94a75828e45da49cc3cd035920f63fa87ef0a26142464c481381fa151a32fc72b2441196640a81fb10aa056a31dc7f50fde18ec34e8c2a8c771fd43f78bc318f1174621c84352391153e3fa87f10dd9137e33a843b085e48c409044178cca0c16428895f1215075e409883c806f47fc2a687f30fde19fc21d843909b2113420b81d703f607f45648a75006e03d20ebc7f30fde105c2a6844d23fe1364264860f0cfe19ec336843b086a10bc26f86570cbe168c2d68ca71592138418281690a9e16648bb80370a92003453a8be923de065402e8bab167631c427f83e9079a06a464d88610142206443581d68a9f1fbc3f987f5195e1f9433f867b087610e4094815d028e051407a848b039e2eac53a869b07de153a182c7ef082e1fcc26f85a3194e13842d68ac90cbe195c3fa8caf0a9a11348ff84d90992) (ReplayFast.packedGroup 6 0x4ac65281cf0a7a1dac2cd41ab8fde1fd4213866d019e04a421d81ef175205ac63787f119620f3430b87f3195e1f9433d842f01f60ecc3c585f101aa327c08a810f185a2b1c39583770b6604b43da8ca512e6166c0a3c80f0e92256c3ba40d58fe21fbc3fa8cb1079a185c3f98caf0fca1ca42d592190f69034e1e686170fca19d4336872721f230ba067c7ef0fea04f421c842f01aa033c1478be6819f1fc43f787f51962185c0fc80cf101e218c06a87e50fe632bc4b980d30d9a197c61683cd0f721c9c49c8c83028e04f433f843b087209dc0358a7301e206ac00640d3819e203c43180d31b761fbc3fa813d085e10e406a829917ce09f46b6414781aa04f43fa87ef087210bc22a814705322f9c5c680731a05051e06a87f10fea04f446b40d58fe21fd406a86eb0fea1fbc3f88cb10fe632bc1e680cf101e25cc30b87e501aa1b343dc8729193e11140a340d5828e033c40788fb0fe21fbc3fa8cb10c2e1fcc6578283088a035464f42838fde1fd43f88cb1019e203c22a88630c2e07e409e8439085e24e4039829517cd051e067880f11f61fc43f787f51962185c3f98caf18f216bc0a38c9f0e52154a13fc6cd0cfe19d421c842f00c20a540e8c4db171a11520d5c7f10fea04f433f867500be1bb426d4147828e0834067880f114e218c3f887ef0fea32c41e6861703f204f43f98caf0cfe10ec21c842f084e24e40d4816903a630b40d58a7301e20c6408a800d016a0ebc0e88ba883571fd43f780cb00d606ac5f341d38e560ddc18541ab843a011e08d8046828f033c40788630fe21fbc3fa8cb10c2e07e409e87f3195e19fc21d843901ea29cc0a38c9f03561cac616893900d62f9c10e81d302362f120e9c13d0fde1fd433f8439087603d453987f11962185c0fc80cf101e218c49c806d0506051c2228c9e83571fd43f780cf101e051c64f897310c61fc465883cd0c2e1f943da878b0fde1fd43f88cb1079a185c0fc86750cda06a40b4856d0abe17f470085d91955051e3f787f511f61fc465886170fe632bc06ac729234d034e3f787f50fe232c41e6861701a307e40d640cf8fde1fd40fc87f3195e213c0678ac70b660df40ab40cf8fde1fd40678c2d0fe61fc4068814102361cfc6a340d1827a1fbc3fa867f087610e40688a7302ba03d2068c7ef0fe61fd46578147194a169c484886d0fe232c430b81f9027a1f94069840f06e2073c0a1815d175218e433281d901aa034466040d392b61fbc3fa80cf185a1fcc6578147194a169c0698909117e21b43f88cb1079a185c0fc813d0fca10bc213841d028205743ba874f039e050c5d4863907d2199463782e9075e05a41e581d301aa3302069c7f50fde106416282c117922f9c3f787f30fea32bc3f2814102ba034c3bc41478fde1fd40678c2d12b622fc3f88cb1079a07e409e87f3195e1f9433f843b087205140a38ba9039e0dc41f7841d0282057408d80f5193e29cc2d582c505821de45e48be701a71a6c2e840cf917e21b442787f10fde1fd465883cd03f204f43f98caf0fca19fc21d84390e560ddc0d58ac704fe195c2d385ab0b5e329464f8c79082205140a38ba9039e0fbc20e81d9013603c453980cf01a510462b68d46819f1fd43f7867b086a104416280cf1792076401d8ba9028a45da069c7ef0fea1fcc657827f0b5e31e42d38ca50cae213c0d58ac706ee22fc43687f119620f340fc813d0fca33a40a281471752073c1f7841d03b20b140698bc9007633021e5c90910da1fc43f787f51962185c0fc813d0fe632bc3f2867f087610e43a781cf02862ea431c866503a6026c06880f114e509fe3f787f30fea32bc1bb87f119621cac3f2895b0ef2213c0d58ac7121209fc3f887ef0fea32c43f98caf0e560be41e58d470ba715b43a343cb8d361fbc3f987f5195e0ddc3f88cb10e560be41e6861703f2068c09e87e50cfe19d4336843b087210d40ae80f701ea29cc0368283079631e431d851904ea19941068125061622a42af881110ca25dc0d487b502d2174c65643cb888a049213fc69b0fde1fcc3fa8caf06ee1fc4658872b079a185c09e8439086a33a4587815d041a330413a8249179106ae1bb81f90b66055a09ec7f10fde1fd465887f3195e019409e8ac703f616cc1be827f1a6209fc3f887ef0fea32c43f98caf035630b439583cb001a03dc5948d4684ff1fc43f787f519621fcc65781ab185a1cac65c8ba9027a2b1c1be85b300ca1f9421a8427025204ac0e7827f06c21d243ba895b101e218c4488b39035e2232448c1fb0c2e24e2446c7ef0fe61fd4657813d158e0df42d987e50fe232c40d58c2d0e5604a465c8ba90256073c21a842704fe0d843a4877512b6203c4b988a7078e10bc18383cb001a2ca40898d5f193e183c3da878b073632021e5c7f10fde1fd465887f3195e06ac616872b010a021c5f386f308aa2ae4446427f8fea1fbc09e8ac719722ea40968ca502521fc465887f3195e06ac616872b18e219ec33686950b36042400691a3167202140438be70de643e4446845483a305ac63741ab83a206ac3f787f30fea32bc09e8ac706fa16cc0fd80650fe232c407d831904fe003402b83cb02b6213c428880f1022218c41d89391672021403f808717ce29cc22a82c10a2a037a1e5c7f50fde19fc21d8439086a005413a80f31792008c53941d18d22)))) (q (q (ReplayFast.packedGroup 6 0x1fbc16382c9179600e453b425d8fe21fbc12e854f10c122a63f887ef0cfe19b427585051939224e33f866d0872109c454454f84ba055401f854f222909763f887ef18f6005421d866d084e07cc5d688931596097445f8d4084bb224c3fa87f30d7e0974460803f0a9e0032460c7f10fde19b4213843b03e6177c5d6454f8cfe10e421d80f10fe21fbc0418081190e153c64c48938fe21fbc3368427087607cc5d687f50fe6224c35f825d006a29dc68a87f10fde10e4213809f114d177e3f987ef086a109c07e80fb09c20d743b685de91271fc43f7866d084e10ec0f98bad0cfe34946f38d41037e356c07c800d00c2224a45fc1f70fe21fbc3f98cb30b5e00dc34e87e50cf619b41be812d1952167c3a48bab0eed22a628282b51121229e15a8c24912737e427f84e5193922463f887ef193a00dc37f8c24907f244441f488d8592146c06d486d8fe21fbc623805900ae2eb44498d5a90d337fc6a085771951218e9088c7a90c3057456548198ada113240ac5f90bfa12ac8e8410d821a0032408c1bd0bbe03dc0a6480f83de2eb434685de8c7702845d645df8fe21fbc3f98cb30cf619b421a84270b360d8465481cf0e9e04c46a4457b8c2e24e42bd87b88ba701648e845d18b1a05322d3c47b089515ee4bd8551922221a2237c47b0085045608a800c827b04f459b8b2102ee2baa09ec13d170205b46364411863a0bd21e5c4f7096d0a0e6a88dcf0736366213fc7f10fde1e8a107c7f10fde19d433687a10bfd074e33a842f087606ec01b87f10fde074c59e86d515f1074e21d867f087203c401b87f10fde074c36a8a77184a327403580a319cd074e01b87ef17c61bfc5e940d38fea1fc422a86f3171a034a0d5d15d0e2d051e23d8040827b05c40b58ba681af1fbc58187f10fde309460e8d651801034e3f78439085e340c14a80d3146e01cc52640d380da01bc57c40cf8ada48b201bc7f50fde19fc33a843b087210bc09e80cf167248340dd80d701a6302401b800d00ba03c40a0c47b007d00de217813d0cea10ec3f787f5019e2ce40698ab9037648343f88cb10cfe003413f806109b615b401b8c9e81a710bc09e867508761fbc3fa80cf1672034c0dd920d0fe232c4006818523de31bc65587910f46387206bc0d3027a050406b8d0482831fc43f985d30fde1fd40678b39023a48b206bc7ef0fea19fc21c843b027a03d453980d319c2033469687ef0fea10ec09e8675085e033c59c81bb00ba483400640d38fde1fd40678b390fe232c43f98caf0e521cac10740cf827a1fc43f787f519621fcc657867f087610e421a842f084e033c094814101ea46645398ac701a611540368cc100462f2455c8d050e5630b48cd86f3171a340a069c7ef0fe61fd46578439084e10bc21a80cf025205048cc8ac706fa16cc33f843b027a03d453987f119620f3430b80d30e52327c141844518f200940a340d381ae19fc09e80d30cea136c36687ef0fe61fd46578439084e10bc21a80cf025205048cc8ac706fa16cc21d80f514e6068c3f88cb10fca33844028d05004a008c34d806b18f22f245f384450ba2049a06bc67f027a034c33a84db0d9a1fbc3f987f5195e10e4213842f086a033c094814123322b1c1be85b3087603d453987f119620f3430b81f90fca19ec336872721f21ee44b9880f1212256c3ba87490b3632942bc857b19fe335c06b866482831fc43f787f519620f3430b87f3195e00540d58c9f0506050456385b30795074606a823a828f07e40a341418506034c3f887ef0fea32c41e6861703f204f43f98caf0fca19fc33a8439085e050408d8c2d035221944348811102a22a44bd81d30f720834366829903a10a0e06980cf02521fd43f786750cda10ec213816903de2ea40b68cab0abe17ea0d5c0d3019e04a43f887ef0fea32c41e686170fe632bc3f286750cda10ec21387290b560a0c0b481ef175205b465585ff0bf61e2c29887b512ee20440d542838fde1fcc3fa8caf0b560a0a1e5c1f906fa051e0ad893d0351034e06980f9028d0c2e0508d2885071fc465883cd0c2e07e439481a9242e21920a3d22f01a5035621a84272385034e24680cf025204f43fa87ef0cda10ec21381ef1752034c655816d0c6633ac06a8ac70fde1fcc3fa8caf06fa16cc3f88cb1079a185c0fc813d0fca19fc21d84390352218c407884f1212056c332801501ae30fa06ac7ef0fea109c33680cf025210ec0f78ba90c6605b43f88cb1079a185c0fc842f028206a46af88611032240c2ef878b0f2231bc62083b281a71fc43f787f519620f3430b81f901aa051c56381410352357c434881512f6034a0a3c0d50fde1fd4213866d019e04a421d81ef17521fc465887f3195e19d4096812b194a073c1418147193e14f43d085fc828f0df42d983cd0c2e07e43f987f10fca10d4213854d0e52357c0d48747063a218c0a383608507033c3f787f5084e19b4094843b03de2ea4095812d0fe632bc2d980d50b921fc465883cd0c2e07e450483930506327c3948d5f03521d1c18e88651aa6204488781ab91fa154206ac7ef0fea109c33680cf025210ec0f78ba9085e05ac63781ab193e11bc06a41ab8fde1fd4213866d019e04a421d81ef17520a0c56381bf028206ac02f84ab157234b20d5c1ab00190a0e3f787f5084e19b40678129087607bc5d4867b025a) (q (ReplayFast.packedGroup 6 0x1a5434991871b3e13ac0c340d39a2a10e421d867f01e210bc36682950fea034c4318d9f09d621445e786fd10c2452a431c7f5087210d421784270d1e1a5c2d38db3230e333413987112292091c5d944a980be19fc33684a90a0a1184225484d887210bc366829519ea19fc33a866d1b4e136c25d844b109a214423084fc90a311543fa87f110a231f2426c84d09c636cc3478d9e90a31bec5ee86d518fd203e33f866d087210d4217842700b6015c6d38d150a060acc27488511b76218c3888db30d221a344074863988e1fd43f88c0f1726325c04f8a6f0106020463e88618db22f82428c7f50fe21364375480fa30e203c6e3484d8fea1fc43758dbb08aa10e4213871109c61c146cf80cf180d20c63498dc690232d4453141878876061c2178427229220045aa8aff076a05ac5fc480f8fde19fc336805b00ae01646d385031a2a452440084e9182a1f446e747e5837e02cc00490e310611cb60fc837902b51bce01282c100d622ca31dc2d501e118e632187e28bbf2fd46118c1882c7058c09145af869a0bdc1fe814a8aff149430d86828a2f14b407845138e7a188c3e444df8fe20e2c39c878488e30b5414a43778212152a182c3cd0f6d0c06333866b09b50b1e2db86470a3e1a0a13fc18d0019083e374844e835b07f40368615035907360fc83c900d606b20e5c0fd02cf15842a4410f86fa16cc332830502ad033e34b82ae804f00dc3f787f10cfe10e4013810f019e017c347866d084e1a4415784fd184a1bfc64e410f821e0032089c889045d043e06787f10fde10ec336842701f603dc07e80f9101d033e013809b0fe21fbc3f98cb3006e19fc33d80cf022632842d5810f0d3a1a7c63d8bcb091600e401d8015058e29dc56581fd0a36225406e410f821e033c3f887ef1bce059c0064113819e044c0e5810f0019072e6f387f10fde059e07b80fd09c221a2089c0cf004e026c3f887ef0fe632cc01b867f0cf61a7434f8c7b1796122c2228039002a0b1c01d8c8714ee2b2c289810b83fa042a087c0cf004e026c3f887ef0fe632cc01b843b0cfe19ec33a842f00ae01740dd8b3d03f236cc34e869f18f62f2c2458039002a0b1c01d8a771596146c085c37d0b6637d406e40cf819e00dc3f887ef0fe6218c65940cf8fe21fbc3f98cb3006e10e421a847b1b661a7c66e8bca8113083c13f40279a2a042c34787f10fde1fcc6598037004e1a7c5e58089087210d4085869704d9009e04487f10fde10e421a8d6f004e336c13a8639127e2f2a013c4df021611443f887ef0fe632cc01b8c7b0a2e1a742d7802708e2236c4a08853022632dc0678acb06fa056a067c7ef0fe2033c61880370fe632cc63d869d004e044c65b8cdb0a2e16bc085845108e223644af890b0fca10ec336842702ba046c08b81f31a82328459e8bad039a184433240cf804e00dc3f887ef0fe632cc63d869d0226336c0448cb7019e382c6b785170b5e042c228847111b6250442988dd122223143f2843b0cfe19b421c842706ee1cb4180815b19422b2c087815d001a07cc6a0886d175a072c078841d059229da089c68f0215009e3f887ef18f60224085843b0cfe10e421a801501e629dc0138bcb0d1e09d2044c10b0d1e18e42bf87f10fde059c07b800d0bbe19fc21c843b022603cc53b87f3196600dc21a827317960894111869f0236349422780cd0112340231cc697021515fe3f887ef02162b2c34b87ef0fe219fc21c843b022603cc53b85df00462f2c0128c7b021610d423c827282cf177c3f787f10cfe10e421d811301e629dc0fe810b08a219ec3368435084e059c0f98acb175a00940118c7b179615fc22f8c9d11220284685812b23b6315a2bfc7f10fde1fcc65985b306fa033c21a8427195204b431c8d4702ae21344c089010afe1d243b88bdf1a82315c34883648bbf3334089c11309bf11ec085425d86f6093a089c10b0fe21fbc3f98cb3006e10e42138c7b0d3a1a3c6928113008209546c382a5114d044e21d867f087203c4226844b0106023c08a8226821719fc12e867b0216044c245410b82161fbc3f8867f087210ec12e80f314ee1fcc659803718f61a740898d2519b6033468041138d22224a085c7f10fde10ec33684270216044c5d6410b821619fc21c843b04ba03cc18587f10fde19fc21c843b04ba03cc53b866d09fe32740508d1f09c6346a185c4cb00b60252089c1f1188e4742085c7f10fde10ec3368427035e07c45d6830b001a042c0898aca86171fbc3f8867f087210ec12e80f314ee00dc3fa866d00b6021404384ff17d61bcc6438c9d0dae0c2a089c7ef0fe219fc21c843b04ba03cc53b8065006e0b2428d87f3196616cc1be88b300462f2c0aa84270cda06bc0f88bad022603dc27080fd01f6177c86888110eda08cc27f889084bb1fc43f787f3196600dc00a825d0d3a1a7c63d8bcb058e00ec01c8acb14ee0df42d9851b09be22ca2a7c1070339137e3f787f1006e1fcc659825d0d3e2f2c26f82551125137e03280370fde1fc43f98cb304ba1a7463d869f179600e453b851b00762b2c2d9837d03f619fc1638015019e10ec33a866d085e056c428895f107603742a788611906003409084df037613fc0c0863b19392186091920d024d153e03287f10fde10e42178445190e01bc1478bea84bb09742448d251152379a163c0370fe2) (ReplayFast.packedGroup 6 0x384c3cf85f7100112a64538695140219b433a867f004e026c4538505011219ec34a85970872109c15984a911fa12dc3f787f1127a1e8440a84b2927b009c453866d0cfe026c282867b0d2a165c21c8427056612a447e803714b1237605180ab1481229e3f887ef085e109c49e88a70f421e7c1d7819310a1229e528893d11ba229c2178427127a0ec40138a37013610e415a866d0cfe14140448675050617f45fc84b711f9177e2ef8dc6940328046e34a598fe21fbc217842707620ebc2fb879e927b19ec336893d11ae166249ec02714a228dc04d842708720ad4336867f0a0a1a343f987f10fde1db41968355149a24f452c87a114ae1fd43f987f10fde303c60a8c1118262fe43c78df11c261a744ae4a59804e19b433f809b0a0a1fbc3f9876d219a0ba46e08bed14af13ac6cf493d927a35f2528cdc70cf619b42cb8027013610e421382ad146e2804336867f004e026c2828a4d8fea1fbc6058c170df6306a51bc2a51aed28066d685751b3d23f627484eb1bc50b9e10582e691b725ac4668459887e1162449c693084e10d41af868f08c616340c588fd11b6224a4b9c6c1220115063f987ef0a8125b621f845d0e1624c44674969887e44d4867495d887e450c867493192a224c23cdc79b125f436c4b648dd8fe61fbc33d866d11b923f66c88e1311c6236a403c009100e221a471cddf066a352a460c20b18a922463458009100e2472254c7f50fde224460540278fe21fbc2178427004e1e8468a84a9006e0eba254c8e30d2a371c34b8d9f0d2236cc3f787f10f3e1e84044867b0cda17dc0c885f5095236b42cb80c90aea08e446048e38fde1fc43d08439084e10d4217918710020eb40e748dd81aa16643b648c181121fcc0648235125e230437d8c430e9a322a460c7f50fe6328c3a68c48909b0d440a944e18bbe383a0e7c7ef0fe21e7c3d08089085e109c1d781930019062e4718d33177e0ce46bc40278872109c4268d15004e1a5c157818a804f009c01bc0fb10a1009e6cf8439084e10d421780270d2a434c21f8dcf0d8e1fcc3f79189006e1db419680d5114e0a0c87b403789c22142013cdcf0fea1fc46e387d1006e009c3488db30e22444c6dd40279b9e371c3e88d9f087e1fbc21c8435085e109c1579187118225740e7832d06ca040401388dd1b5a15d44b448dd8a96129c47e41cf839e0cec69c810111b9257621f80890cf619b42b785970b3e042446e832d02921d5c064895509ba257246ec42f084e0bdc46e83b492d300dc60d87570dfe25544aec8d308b924fe3cd91550a7524f669985771b09224e4498e0e927303fc0ed8152925f1fcc3f78037194e1a7c5e3491f81f60bda2a0c541020603543b641d383a61fd43f78c5f0dfa318a0c5c08909ee12dc064818b001923f604488fd096d246621f845d08ab0024466896b0ff5009e01b80270fea1fc43758c2708a924063fa87ef17f2300437d8bfc91fb451c00648fba23614ea46dc7f50fe6236c6288c3b0d3e30f2471cbbf066e0cec69d48db8fea1fcc5dd8bbd0d3a2eda46bc08921d9222688b822e909b1fd43f987f10fde213468a8dcf1b4e222434886970d2a12a46d98d9f1b8e138c3e8803719361c4434e87711b7631dc90d8dc09113369c044867f0cda10e421a842f084e461c15788d70d26367c27e84e31112236c46ec10510a1236e69c87f5087210d421784272312035419a81cf188a2fc246bc0891b8e1f4445f88c19b8e10e42138435085e461c52f9188917f041400648a98fa21c32453c0ff10a122562be83391885177e3f987ef0bbd224e6a08dd90fa2313a448cc8d0dfa32222efc5df11221d343a58bf291231fbc3f985df039e1d3c60d488983b60322436c8e10e1a21a64b5892e90c730d461b869f1769218648f868a90a30224006484d8cea19b421c842f084e0ed42ff88611b9e369c6a885db10a21a5c34982af109a371a428cda70fe21fbc33f866d1b3e13f42718851192a1e3c649484d8fa22132430c6750cda17fc2178427076a373c6d38d510882176c02a81d3227a238c4a8891910c6218462e48639b4e1fbc33f866d09fa1a4c5008dc690c3074c3f7914b0f1e3252428c7f10fde3174631878d18c121363f78027183a1e44600480f8df629640508b5a895319fc336869709f910ee33f866d0a05074e38286ff006d061e48c8c1e81af294453380ab147d034e104914e817f02fc52180ab14ad02fe05080a316b102263fa87f10cfe19b440780d31b761bac26484b91b4e110436480891a2a018c28184e92406238c4a88919017e373c06b87d11b8e1a54869868a81af1fbc4fc868a817f1fc43f787a1032a1e7a044c7f50fe2034c6dd86eb0992369c4078439085e1bb4147800b0fde10ec33f86750cda109c02e81bb017e35dc34b86951b3e13f46e384e301ae02243cf83af227617ea06bcd511b4e1fbc33a866d1b9e17fc2ed87d1192902fe33a842f0876203c02e81bb1aa21fd43f880d31b761bac2648da70d92110425c80490fe619fc3368439084e08a440082af1b9e0ed42ff85db094623844b588cd017e1f446e3868d0d2636cc6cf84fd09c61164647869d192102fe02e87ef006e035c09e86ff017e3252069c439101e10bc36682950fe21fbc21d8675086a109c426805f00c234541598d51037612a406984ab0f3e074c6e787d11b8e))) (q (ReplayFast.packedGroup 6 0x2f2625c8bc78a9a113a5e2c5c90a752f0e45b91ca977f44644894bbd82ba010a5ddc2ff21952ede2348bb58a9a11325d9c24301a52eb63aa86a3045d2eae22d8ba988d22e5657c844c97270f6c3fa4b8d88da116a5c1c23d04452d6e17c87338ee21cca59ec93f0d152ce627284a121de117259bc44b089e11a42a68b2988b62c868938536961f2024581c8a321952be62a6853695970e8c17a4a77874a29da563c321230129de1d5843c94e7171c0914a71864a089a26bc4d7089d29be20181f294d70be41724a63889a297e234845a94b3153452bc2f90e8529462ba85791ead29361248a378022085a500c4a522e2244a4c0c3df0f9925d629b910d219525be066800f0ffe20a403c496b82020d4417b496786a248124afc013042d254e48b8951929e1d524a4c3d10529251e0ae812092830eb408282f4927f23dc29b493da1de1282499c05d125703fc00649238942248623484b90895200602c80f91001247625d84a09227175c29d491189ca1172486c8df1189242e221893e921307e48f346f38a321bca407c705101d043e0fd810e8af707e42bd48058fd22012483c7eb178524160fc915e920701745c1472d8b5a1cb22d7c1010b5d0c163f483048cbf1fac32f47f38fe647aa480c387232122ee3f9919e8ef31fac3bc47778fd61dda0d4c1f903511f563f387d48eeb1fac3ba47b38fd21eca10bc207042d115e21f845688b710fc22d421b840e086a10cc2070431037e0fe80de81b707f406d47178fda1c5a0adc1fb02b5055e0fd815682b307ec0ac47b58fd21ed23dcc7e90f711ec63f487b08f6f1fa43db44a188821282251c4410945127e220849e893b110424e44a588821292438c91110e1002645d8008914b22ec452484b9176212a42fc90510bd21264828848905724144154823920a208a476c94111d9225e4a0889691b3257c46c48eb92ea23aa45bc975116d23f64c0890291c724cc4a4485d9266217246bc951125520a64a88828919b25ac491481d92d62072464c967128d231e4b389208d172474345466592261992462c90d0cc9230e4858664917b2424332480b920e199220ec8c508391fee461841c8013202c00447f18ff6002229bc4430a6d14ee221853a83ab07dc0ea40dd83fa03723f7c20b21f90b9610582e4845f0824117422d841208b222ec43f08b907660fb81d88a0f1b1c28346398fde18e2289c7f10a2522a63f991aa8c77081431d4517840a145a453c3d123a922360fe888c91271fb4912488f840247ba431c1ff23d91fd63f8918a81eb081407a40ef840a03ba076c20501d903ce10280f281e3081407841bb840206ea0f9c1ff03e507be0ff81ee8e471fd439147218fea1c8238fc7f50e3d1c763fa871c8f9b1fc43e647898fe61e223f1c7ef0fc51e1e3f987868f0b1fcc3c247838fe61e0a3c0c7f30f0107b60ff81ec83e307fc0f847e18fde1f823efc7ef0fbd1f763f787dc8f971fc43e547c98fe21f223e3c7f10f8d1f163f887c490a30f748dc483592be223a418c7a90f49205620e86652216231a400c1af033d1f9645e841c8f37107446488c68cff03fc0ed92008cf70824884466d8d961b0c82a454181c20302283c6c120e5074621f857503a11406152900a856f141c335850085630ac421182b6887701443f2443980a6444221ac6c7115110be0df8b54842b10fc10a442789960a62141d0dd10e90856104811283a7082c88741d18baa44a20e7c4eb2255062e36387d10f35035610582ff042902264828834806f15f422e4027887210d421784270112009c04d843b006e035434b8693056a15041af818b001a041c0e78a37075e0a0c5f740d58876022406a8107001903562178427006e073c1d8866d0cfe009c04d80d50a0a074411a828303a6240206ac037004e026c33f866d087210bc21382ad039e0ec42a080d50a0a28dc52b87f10fde2fe460a8c1317e21e3c4718d908a8310ec081885089c32d9c0508a5c88cb2e5404f8a7083a3214401b8439084e009c04d84650566074421d44658876009c04d8439086a109c1568465006e073c2a0868f0d26224c51b835f09c115060138a370cda19fc04d85050872109c156843b01121fd43f887ef086a10bc1d88541100223f460a8c13181e2fe440a878f0d1a38841af867a8a8310bc21383b1004e28dc336867f0136141421c82ad050615045fc4815902a361a2a0ca57004d119643188310872109c013809b055a00dc51b869b0876022433f866d0a0a1a6423288fd096e1504428486390a21d242138435006e0d7c21d87f50fe61fc43f7842f0206041c0c583af0f420a0c43141d182060742440c7710ea9205601388fd21aa10ec89987f30fde1a646f38e131bf21bd43c68053094a23844b588cd11021174118856f065a1db2400c5f3096d19ee5f887f30fde30543a68c108ceb10fc22e875511a2177e4998952895324cc4b7443b804e026c21c842709521a5c34982b5087615bc51b85df09521a4c34b8435084e0d7c46b836488cb1fd43f98bb118221a7c607443b804e026c2548697084e10e415a869301121fc43f7867b0cda10bc51b800d087611942cd88d701fe0ebc3d08283120110ee0138697146e026c2138439056a2934013809b0d2e109c21c82b50fde28dc60d87f318321fd460b86930d1e1fc421d8461180a1a746c38e0f0fa2) (q (ReplayFast.packedGroup 6 0x465610582092012460412b903904aa465472d518b84460f5c11247c3a316460414587c304420f6c37647c38f86082c10482352011467e2509034a3334604145919787b6089a3e1d18b04164604104900905161a4481c8d411cb61a5c819846d08b2232c463823b047a1a5435586ed207e1f0c3b8903ca317082c8c0820920120a2c34890391a82396c387918b0d2e40cc23684591196231c354823d0475462e1059181051608248048d411cb610ac81c918b232b11b48c8c6972065462e89a87230a56278245cc89711714606103820b1fa1109e264842693b7276c504874d140545f612d823aa2e31dc489986aa940315d4500515f8be2152a8aec45d221604e22bfc5b70afd455e27484a4a2ab131c23b843ca29f0e048a4514b8806052432581f2a2930b4c1e883b8a28f081410191469b3307fc1018d98a28f095401e5145840e35a41058d952287080410180fb22f945062bb912ea27f0ec40cb513d8402080c07d8120957708140ff82031576288c0508a98a2770814101803ca26f0f6c3718513089d44d629082d10e4544ce4698924a2531bc437691218a4e1c8a88dc6870d0a003c3f851118a561c72887c13b08ba442e42588d4a21316d4323843c904f01e4017881d104d44162f884b483230ff4322819103dd43f636585db09492f462208bd08e9f435c86e845b0e9e08ba670c209066a338287cc05f096943de3b08c22a1eb1d8c61150ef8b721e1a875c5b50a7a166a45dc38f117543a61f2836b2395438e8dd8280a1bf192420287690fbd436e26484b2a1ab0f7c37487caa1a70b7407a4d33848e1aac699822ea19b16dc2e2814e9c431abc8e74e1d836e047a431c64b10c538562e387889c2717c425a800b0a91383e26c844a9c17186c3108548990b025c04a82d501e5009e0138c84836b009c0da4c1b804e306a53bc02714ed15fe013857e858f009c1634c03804e300a480c02712011a0e01391d6887b009c34143b9804e10f21dbc3b7083e0ee2704c57508ad381603083ae9c031d443864dff9a82095404780409bf7172426e84b69bf336b45d24df582da2c7a600c04b10112ffe5ff8c010f1a2fea6f8c8f7129537ae26e845897071aa45c186de9bcf08f41124de38c7a0fdc8f14ddf922e23345fc4ddd95c204ac5434a7d95aa04b453e4dd9964e2e2c0b58c5a9697041c2fa8198968b2b3c5a58171168906a64bd85510351222610488889b9f091c1164dc7866a432a6e0c46908b136ee3b88711140936ce2ca835e9b5b31ac0b58b349a3f014468f4da7894a23846cfc82f016136661a8814a9b23175c29c4d8d80aa12926c4d1bf1185361e8808d859142432a674c9bf19d13606439821a9afb06bc07c81249af306f414d80c89aef06fc028817f10b204ea426c1011099242e3e8890a91f715e447d4b818f1a2e026b7c05b099612ca6b6c11b0299359614880929abf1b140c348db89ca236c901429f8e960a7a4a9c33912a5356e3a487d49aa701240064d5184aa010a60ccc190dc1352e10e82909a9308cc1114d47848a08b26a0c255044533d667a82e49a7745041164d39845a34ce40689269a63110487a4d2d865a34a617c82f298e708f46394d25964211723a9c7710ea5347e0df80b29a37234c22c4d15854a08b2685c051101134163fe88bc9a0703ec17a4d0184161a2a67fc5d50a752dae10490d8955f2abc0968b6a92df012c4b746f58dea1a2a67ad10d0a7133ae43a90d7045d33a648b8ce7919a1aaa670c807045d3376439895e91b7236c4704cdb820a0ec266bcd5902b5196632c841c832b06540064ccd80b6133c2594cc1870a1e1a65cc0f101de0b640214cb783760f640914cb38c4a0f4c0dd4cb181ee2cea657c3dd052932b63888c190dbd32ae2fa81070a9132a622a8458994f03240618ca5859e03d2651c8f70a75328627184a0993f15d422e4c9d86fe0d8264dcd411a7e10f264cc7fd2395325e2bc8536992b0cdc1174c93867608ba648c31918411b6613b822705f212e436c8c8f889e153439a4c8d8bea041c2a54b8384ee2e0a644c33905cd321e0f780c8990b0f5c165843c99071e9c3d0861d1849320667f8cfd087931fe3b886aa98fb0cdc8654c7b8ee21cc263cc59702990c4e1898aca98ef0b5c3904c7385f20892638c33718df08bc11e8c6298db177c4424c6398160892630c23d065a08ba62fc0fb1ef9315e3d7860910292fa62bc8be898ab15d422d4c5189ba313e2b78466988f0c6c1794c4585ae088a621c54d0b9214e2620c5290c7530fe2b78536987b12e42274c3b8ede1cfa61bc10905ed30d68c9823a986322844014c2fa1d2085a616c7a50f42101431c4c278f4e1e7c1ea87cc984b0f6c3e64c23870a1e12610c10905e9248e272892286cf150c2b78a6286c70d9c21083629247248c22c4c1f848e08ba60ec4790895156e07e855b0a91306e2f185eb0d0530664948914982f15742274c1589ca304e469845c98170be486541878942440c0c34c09875a2002603d1710a713016469845a97fb1f3c3ab4bf98e221aa20dac199040206d43414a018bae28025fac33917752fbe244844c97db113c5f5c54d0a712fa619d813a97cf11ec2264a37848628da5f1c4e308b92f86271845697bf00444044bd38676433a5e7d1b1027521c6438841c979743bc252493f927e25524c1d1bf1305) (ReplayFast.packedGroup 6 0x95400190330d12038412582ab04761a54196840506ae0fe481f89c51ece13742be80370cea23443b885df207a1d5c3e890410f761e82125c0e1230213144e88d41050e0954112919504161a4481c80150006081c34482090d0e26448c4917d06d22b1c1c4838b0d2a40f401e8d51207e1dc405c8469140633a44ee899f13661c4c12583ef0256222a070d18113a2131412a80030e4a038421184310552038c11d803d0d2a05741b040e1a3022744262825500060384155822304760a5420180570a811c968c089d1232a1312070d18113a2131412a8003041646246a0829501c2470c01e44c593a21a441058e5b1a9226bc001903313121c944c589e109c640d402f8ccd0966131439190d305a203124c5c725131227448c091ab084610ac12882d1132208ea392c9890416396c6a489af13a2000c8198725138a476c81a84e313c2116446791031352113c2de898b0916102c29680c69317082c72d8d49135e1c944e280032066274434a91db0fc640d4335866909c6122c4f04725800627448c0914505560aa4392898b23160ee24c5c9d100060aac3928989041640e472d8d49135e40cc8c0898b206a138c4f789bb0d3e27cc1c582249317017c86d49898416396c6a489af13a2000c819918113c644444c584e3206a476c15587252316088c6b791d48e4b27444c482330e49476e02f89c50192102c32886dc93c7082c81c903b0e22396c6a489af000640cc4f089e309c61c7c81a82d105ba467e02f80c4935f082c4d7903b09ba40cc22c88cb118e2744105915d13a2082c8c08bf90e2208f43528695207e1dc481e8dff865208926a4c9d10416476c81949af8416396c4e8903323b61374105903308b2233c88184dd13a226a4225844f0a3e16f48eb49a9800a082c34384b90992467a4cac56d22a20ca4107874693234604105898904460894143837f231126264e891810416094412991888dbb1a543f1437b8b721e02153c81b005d0a862bb853681171534090400384163c4481989d1230213ac4c4800301160a8431d8d4101dd0a86296852313c1022e4e8820b22ba11a44e89181041611b472d8d411882112a001c9d12302082c3489039000611a42368e5b1bfe112a001d18113a21a44065820b1e2213ac002800308b2232c467881b118e24a48b280b105420a9c045828d1a82088c72d823d005d022e105903b2302365c6c9820704121a1c81c871117f22e0c352823d09720dec1118277050a022c04086dd0e3e26a44f183cd0a5a343c6428835002a092a4c4c20b13a246044c88e5b04aa088c1058f11206613ac4e889911cb646044c48255008211a422c88cf12621a4481c8687051a0a1481d871f13161c448e389950a3e0a6c282864f135d26464c4820b206626448ef8d48a3c306bc0cb51df93a2082c8edc46d22b9352614d820b1e2213ac4e89181000a1a1c22c88cb119e206c8b2893101661c2c6a4828d20761c448aec691207135268c089d11a92460411181bd0416000c11e803102aa45747b381bf0ba63e928aec0f7029526464c4820b1e2240cc2759181000a1a1c4c8903908da116446588cf118e440c8ae8f6723b608f45fc86a920761c3c14686ef0972133c8cf51dba3022744105823b04460d1c1ab8289050a46228aec20b207211b422c88cb118e46044e891db20761c445fc823d0476088c34a832d050a40fc8ae871f004626528edc8cb118e46044e8820b051a088c11e86ab22a240f43b88695207d262e1059039207644444c549938a421c724c8c69113a126261058f11206613ac4e88ebd1312264472d80cd1326147c282866923af1a442454991a302274410590331e223af44c48255007a0554275846908b2233c49888cb119208946a091950712264411d8695065a40fc8ae815d1ecd45762be915c93230be4105914513a21a4481c829b23aa009c1fd84090d2a40fc21a90410f421eec3d48c7b207926264e891810416262472d8255008126264e89181041603344c8846d2072095c2268225023626228e4d1bf23870e2411251bf807a145c6a847c78f8e1f34333861d0fc61e9a445c33d115a222a4fcc9f909d213ac83d4a09881619440f849c98a9a048a4c5c71113dd26260668989132200a44c549af9392027c4d749f99e46138c79249d18416082480449c593a227144e4870513dd271637e86fb138927464fc8a090dfe27428dec5c30b7e11328dcc63f087a46de2db85b50899469e1638647089a16d421e5199889e12d422585bd0c82186428f843c8aff18fc2bf4df19a0a1ed24ccc5d50a71098e18f8262904f14e46f887328f872094416426384c60892392c42b2302082c1049009232a396c3e18f11233240ec8d3827707be0a2475e80ed019a26648db918b13220014001823d04ae209c39286d3132946de1059181041240248ca8e5b0d2e40cc236903904ae462a8d3d181064a089c8c05199a332082c8c0820920120a2c348842b22511f0e1059181041240248ca87c320761a448d351ab8a561c8a8d3d181051610ac8cc9128a3470f6c894519584aa462a3e1c20b041240243e191810006396c8c5823d04ae465481c8bf9124a208c01780cb0416082480484dd046a1a5c062903300be138c81a47c3a302462c10587c3207608248049181047a095c81c91950416082480486972066116446588c717f1))))) (q (q (q (ReplayFast.packedGroup 6 0x2e9239ec39502d607fc2d58b612462081452181f516660efc6878d59166a2e149238ba10f3623fc4be842d0cee49343e687270e7a2e5c30885528b5707d41ca816b16660efc6878d59246216ac0ad524d872a0efc0b58bff03fe0804216843724662e9418287b50e561b545b08d4b1689491e34084370d76473a59ac02502b52cce0ff87ed0fd62e849168ba28b5707fc1ca816b040a290c9188681086e00945c285ab0fda38845d045ab872a07fc0b59231040a290c0128b8505f20efc0fa8201083a15440d68dd90b5627462228b968b57080410189d0872b08042168677040616ac59a87cd072a258639c8737024d196601182c50cb10e5633b842d040216ac59a87cd0e4e07fc57183e9040a28d49188681086e2ccc1be85b3248e473c59882c90a36493492783bd07760e5457a8b0724a22bbc011869f0ef2375c4b0831b03ae0a6403280dea4a310b421b8d4aa49f08041028a35059216cc1be87eb0e4e19bc0fa84250f36259438987490fc5493610085ab166a19dc216924b8f4e1f2a923c677085a1f2c3d392418cde1094418c68d0fc516ae0ff820115c60fa491883c124822ccc1be85b3106216aa3d6c1c302ad16ae10081ff17fe19bc3408437084a38642d587df027a1eb434d91cf24951eb60ff820115c618f43f48205146a07d463b8b310592146c3cd881512ca1eb43bc4c778d0210dc39045ab8fd208041028a3503ea1a043a485ab0d361ddc4b2879b05820b2457a8c77166116ae3a48bff1c321fa41008205146a07fc0fa8681086e473c7088b3105921a74369879b164637644b285ab088a2cb2920c7a9040248c45ff8681086e49043d18e19248e473c708924b8e222cc2924c73b1659491e5ff8201040a28d49228ce5004a008c59186bd15dd49162449243840a080c01f52418f5219bc21292410f4a1f7a920c1ff04022b8c91882030eba1d6c5868151247f04ac69b523d8f1648ee33784250fc148e610281ff14760b245bd4b1d83fe08045be816d163937d60ff82011be948de0ff8201040629fc0b68a9097ff1e2c33784250fc22ffa91acb3302d62e8a919c16b0c2e2e92918c1ff0402080c54d816b151136263f5837d0b6636243bb522d8d0210dc35c91ce97ff19dc216878b0f9607fc100813d245648a458c8c6b079a2de431e83f7040a29843f38681086e1c8463386fd0592146c5ff8203156a081453081ff16f207d421b8425055e0acc04d8871186608cc5e0802306f203740eb87fa90e304ac1b7887103b148ae0ff82010f2a1e3c6fc522983fe08043c68df59bea2dfa4ddc3a313760f6c1785225899635bc25a824b1806112a911d20d11aa116249ec4e3089a113c23484b9127a2f826b2c437085a08041028d64856b102436e82b4874304141d082f4a44307ec0fb85770269487642d817ca437004c26045ab8b561ca43ba461f8c3e06ea90cc1490c9607ba90bc38b0e761e2290ac2d501e9484e0288008a423158c2b4843ca41f132425a520d84120022905c1bf026548261ef82cb051d481e25a851d096d47fe3dd87a48a43148439151fb851a456c26c91378dde44dc37850f1888213a487851ef91d212928dcc61b089a14948dc51ed820a0bd41bf82f6a3d7132c25851e9894e12b48cc514f87f2089c8a78224a3c711dc22651098a3a382c2a591090a91447636089148f87012c00780cd01621f0c03a4ce98c46189c2274cada1b6190425a4b9fa1b224c48e3449d88864472002c5c90cee19bc6748531173e17ec8f18c4500920804102809304ee025426c84b903fe001400389331b4636dc69b86c50186137424e88e5223214e429d854d0aee11346ce8479195a36c28f3c10523f5478e5cf8d48a26344c44784d3d84fa257a5cfc049222a34f45cf84dd19d2172489785771a6d34f66ce8b9f094e092c69e91de9b6710cc0ff84250406052c6d9814c973f01248e18b9e989b0c6c1124c4987260b925cfc20504020c2c8ef4b9b8d8232b255fc1ff040631245cd812b157d2b0e0ff8203189a2e7c0958ac2952b07fc1018a95025e2e3a485c6c71215477e679804b1a25476e0ff820301fe0d6c0a551c3840a07fc0615189a25a11628c0c8d31b8145f610281ff21a713dc0614d5188d200fa674cd511a2633a46d580490be6353c0268cf3040a08040ff8095094e030a6a8cce900a2353c2f98daa9a93368c0298d129a7b08141008049012933a66508c450a9e36aa2e8c1ff0406040c2e84ca19b4601546a747418ef61d02622ccf3009e368a618c7ab1831280e0ab8d591a1d27ce1e687b493c719f4337869513c31a5c2cf49dd98620b9a4e8c54d024d26ee1d187a0935f0c6411249a98bb214ea31dc03d008614b431d499f948204ac51142979afe0cec69e4293852610ac14b499189ca24624c5c37f044921ae3648ca08b430df42d9815910d603722cec5a10cd216724c4c5b70b2d222e04f83f303b11c961c082cd046609ca389c37d0ee907ce32881f28d13042438982f722ea0ff40f8858b0d111c4e0848403229607c4344c6450a9515062ec85388a5f132c22544c580b644e2144c28b050e0ee2142c28505120ee2001c9d10d2e000a1b4c3db0a25044608880968497017c27b84b281c3117c8d3844b0c421132001c9d12302131412a8691000631148d587230a5e0102001c20b2302274426286912072) (ReplayFast.packedGroup 6 0x76610281ff0d0210dc0ec8a3b049a146c28c8b7b1c422dba126c24f246e093458e85b306fa0e540ff820103b22b5c3058205147607d4367813d0c62199442b8721166a20d45b78023248e2cfa390c24f246e093458e85b303ea07fc10081d915ae182c1ca86cf027a18c4332837d02de081451d89ad228a2dec41a801710121bd2367c24f246e093458e85b306fa0e540ff820103b22b5c0b7860b040a28ec4d68bff228a19bc0fa842d0d0219dc21b84250f5e243c332896312f61c843f18b7b0e9220d43ba80170e4e1f346fa83050d9e224241ac85702b51ebe12781ff03b21eb63168b770e5b19bc212850d8eca1f8a14cc7cd0f4909361ca81ff03b2093c100850d049a0a64316863116ee1d6c09e439583fe07641008681086e1fb43f38b7b027a49048e7424d83fe07641008ad7049e48dc33e84330b5a16a42d88b7516ee2dbc3ad813d072a48e4396824d0f0e1e2490b87630e6e2d745b18df5078e0dd41f88904849b0e5491c81ff16f614341028a3b086e109434d86bd167e008c1bc80df107620d412682290dfa0abc5a7472d83fe081451d820115ae01b42228b70872b1a0421b83948a1b07fc1028a3b0d0210dc28d851916f62dbc1cac6b7239d0a6612781ff0402076456b860b03ea243c45e897b236a093c0ff820103b22b5c3058bff0cfa10cc14c8727056b1e243468784853307fc1008ad7085a19dc4f98b7f0f9a1cdc12ec55316e907660ec8677085a492c1028201049e05b45168c771636146c16481ff03b204f43f3825d0c6648dc5ff81f51bea1e8c3048e190e22384414c8b1d06fa16cc40a890f0f5e258c3bc4299840a0804516924519ca00940118b110d7a2bb20ecc201049e05b4340843703b21c8458d41d9849e05b410081d915f609741028a2d0c6648dc337842d0cee10943f182990e922c742d983950c122c7c3e687270e261d943b38959162e2c2428681311115076612e824f0c6605b491b866f040210b433b8437084a1f8c3a48299163a16cc1ca8609163e1f3439387130eca0ad43b38959162e026c584850d026207621cac24f246e16cc1be8205040205b4516851b05921fb412e863303ea10b433b84371b122054487869f12c62bb43ba87270f9a37d457b83c71a962c1214cc66f084a1f8c102820102da28b428d82c90fda18cc91b843303fe07d42168677086e080c3ae875b1612054458b812b06de350c2d4871119361dec3e68d4518ae37d212ec201049e05b40ff83f707de04f439e8b08849f097434084370532080c12e8ab5049e31a42d9837d072a080458c820514c207fc5bc81f5085a10dc164851b0e5a07241e283c9034a30a45ec88b30046352c5e0472d84062ad41028a6103fe2de410083f7038a07041f983ef027a16845fd8c33248200540118725178107260e4851b0592205420e81a7107e215444681bf02ad072616481c8821f0b242d9837d079a043c0e4c1c90386280a36ac85502ad043e1e686170a360b242d9837d102a0704087424f872a09741018ab504022c641028a6103fe2de45ff867d086607d42168677130e093c1bc836f06ea2f046198c29245a1d74633813d0a3618f436a87cd0f0a22ec6d6874918b2185c2d88de28dab080c55a8201163207fc5bc81f50e4e1cec39c8c651b5a18442d68df0872b097434084370fda0a663908c66849f09745998987072a080c55a82011632081453081ff16f22ffc33e843303ea10b433b8437083a472c687883f10aa26143fe883518b21eb45e080230e5a319447f87cd0f1236b434d86b70c2e0c141278c67041a146c36a80df17b2019414c47ad84ba2ccc4c38395040a29845ff922d0f5a146c6334b3383fe2de410083f707de04f43ae8c32930f080412e8b1903fe2de42168677078a0f346148e1f1b591eb61018ab504022c641028a6103fe2de433e81f5083a472c42a87fd130a316445d88ff18ca18442d687ad1029261642a85b1166923fe39387371b5a185c3da4395840a298416282c9178248b4633425d97fe08140ff81f5040248c41ca816b077e290c12e86570cc2196c2d685a90b6216cc5cb8b99170a2e8c32c875b027a20f4429879b058a0b245a192471741214e33e81ff06f20dd45a18b610e7622ea41ec67d086607fc4c3897d0faa1d243c287270e6e23fa3adc66f084a1d6c3f1465983fe08041f283eb16d216ae3ae813c84bb07fc1ca816b040a290c1df923103ea08042d58b4300460b141bc8985027a31dc5d087ed0a3619641f28b690eba2e8c34f88b306f20b1401181ff040210b421b806500d62d140ad829910a6083441e825c8cb30de432c4985a4620de410281ff02d6290c1df81f50fce0fac32c45ab83fe0e540b58205148648c45ff81f5040210b433b8b330b56103c1b7837d06ea2da45d18b61245a2e8428d875d027a1f4c3a48763173218dc3ea8985121e48cc70fc7390f991f4e0ff820102d61d7409e82051486146c1df867d03ea137c6119233174a1e8c3938e1f0f6a25ec3e9890e8ebb19bc212875d0fc516ae1ca816b03fe08042d583e507d62da439e813ca49b10dc21282ae8e7b19bc21287670fc516ae1ca816b040a07fc5218681086e16ac1648721174116ae1ca816b166608140ff8a43077e48c45ff867d03ea1e6c687897d1ab22cd45c285ab16c21cf45d188bb0e4e1ce491988ff8f6a)) (q (ReplayFast.packedGroup 6 0x69440a86150c2227446ec41a5918603440b581ff034a2e120d3c6bb0e45069604d81ff118603440b5866f0d0213b45c884610a09043e0fa80d1077e472c0ab879b12fa1fec0eb820503fe230c0b58a4302261b343378201084a043c06d865500d601b45a28dd90dd22c243db878b0fc209320abc20503fe230c068816b14860efc08986cd0402145428d8dd914ca1b9c5a2806b21c5043e3fd881503ae069c06d40d184062ad40ab89870b661fac08781a5040a29840ff8b79118607d40688c670592146c0e481c503820fcc1f785a117f6256400a8023004a2f0462c86b50e4903460ff8b79118619bc1008681086e109406883f7027a20c439140d184062ad40ab89870b66043c06881a5040a298408981f50d0210dc0e6869b0e4507363f586cd100a1de463589650dca1e6c1608bd882af043c06881a5040a29841018ab51186044c366867d086607d4599815719761e2434d81ab18ce1fcc35b8bc1008a008c66f415791862ccc08780d1034a08145308203156a07fc5bc81130d9a07d410091ff247604f43f3815718ce0b240e4879b0cb616b44be8c650f721cdc635415783fe0804461811323fe48ec5b1813c821f03440d2820514c2080c55a81ff16f2230c08986cd03ea080420d836f06fa0dd44ac898718521d7409e863d021e1ce439d8b0918ca185c2d687b90af625ec035806d121e2f646ec851b0dce319a087c203156a0df44c3836f12b219f487b40d184062ad433e872701a20dbc1be895921ee261a068c20514c203445ec82c1034a080c55a88c303ea043c330865b0b6607344c3855116661072087c20514c203445ec8203156a230c0ff82010de6316408786150c2237642228c64821f08145308203156a03445ec86f318b201ac1608727034a07fc5bc88c30cfa07d40e682b910ca15440118d591782055c45d81c1130e1fac20e40d18e4e06941028a6104062ad40ff8b791186044c33e843308262c243f48617021e106416282c91782319c3f986e7130e316c2d9851500da03444848865038635640ab410f88262c2430b820514c207fc5bc81130d9a19bc340810f18ce1b9c62d851500da219c0eb88ed01b612fc04d80a10789219e1028a610226104c584810f18ce1b9c62d81a510ce06b2087c6170fd206941028a6104062ad40ff8b791186044c366867d086607d4100810f0a36261c3c48b330d36224c4a1894511be20fc3cd8b7506de2f044ac88bb0eba316409e85b10c7a2312209c1a5040a298408986e50dd2319c62d806d0c2a104c43380d088270814530851b02261b34337868103ae23b444684bf013613a41e2c48d0a0631720d2c8c30226104c20a83c9034a0f141e68bd9185231ac3728c6716ee0814530851b04062ad408986cd0cfa037c459883f0b5a16cc4a18c65130e1c5c34d921696ef2f64614820514c2080c55a8433086e005401180251782316410e91ac96bb1ee428a8d0483570b2428d81aa966b08041028a351632230c08982c105922bd43728a64962f1b8c914490d8a36243444949618a2a01b445e88eb097d1ec64618b35022647fc39386cd03fe08041018b17027a25840ff820115ae0fdc3198205145a48dc33e8433040637d491486090f6225c44bc897f11be1f543a487870d36224c58d86b90d6e2d745764b35822647fc39388c30d9a19f4219820503fe0804101817102ee28a453c8b17027a1e5431883eb16622ba41e087b312e225e44bf88df0faa1d243c3869b11262b9435c86b716ba2b32598c20304022582183c1ff0402230c08991ff162e04f457183e924621c9c0fa839724560e6c39c8b0706ea472c8d7830694cb07fc1008b3102d62e823efc1ff0402230c33784250fbe04f433e84330f0e48c410282030d721adc0228b77166a008c0148a6496ef07fc1008aef02d62d0a5b1cb1f16c52dd6011837901be06943cd4b638cfa10cc3c3820514c2080c55a86b90d6e2f045aec04500462cd667287d119c52c7e34084370ef61c8a58bc66f084a1d643ef49879186261c6344b09918607fc1008df894db441c117498783fe080491a4959918607fc1008c3316c605b4584490580b612d247fc575166d1b763d3866f084a1b72461c1ff0402066c6a7488b840a07fc5c88a6d013e303242ac437084a0aca41dc109186e152c1a889e28f6b1f443ab47af80b6133c25a4721863a340a289c1091842144c2a4411383fe08040cd81131a9d1c2613382228d9f21a4384450d8fa21eac508424f8d8630c2126c24d0f221e3c5d3424d97022de20ecccd71185044e0ff8201049e07640bb817118ee2b941018a790cde109408987e30eca1a343b3815115c22b540978d430e2234fa089c50d0e4e0934100824f03b205dc10281ff02e228a463b8ae50a360b243f6820314f2268c5ff914503ea10b433b813d0f4e0fac3e58e1915d21c4430483c10f6a38444bd897d0d221a3c487879b1b1e37bc2d485b106f20dbc089450d849a080412781d902ee08140ff8171145231dc572851b05921fb41018a7917fe19f4219842d0cee1f342868ae90f4a04f430483c11c320fac38886cf1c2216cc346878515cd1b3e0ff8203040229e433e81f5101620544bf836f06fa1f5456a8ae70e92308a286c677085a1f343378425072b1e943f0424d849e07640bb820103fe05c433784250c5a18c4570850d0279) (q (ReplayFast.packedGroup 6 0x69c3918b7a834f19bc21981f5086e109428d8665106a1f8c00a869504e505ae0ff87ad01a1043e34084370e45037e06888c302261b3433e8433040a07fc0fa82010406037c0b6860b02e228ec5488b7d02d6069c45d87890fe62dbc34d810f16f616c43f6889312862614487836f0c6216ac4ac41a782d6034446180df02da07fc0b88b7d0d0210dc0d392390d721c8a0d3c72701be230c068817102da07fc5be8b311bea0f3430581130d9a1ee44bc88df12e225fc10091ff247604f4914863102d6081451d867d0866069c20787d50e921e1c34d86b9021e1c5c5bd41a78e4e037c46180d102e205b40ff8b7d166237d41e6860b02261b343dc897d040247fc91d813d0fce05ac0fa879b034e0fc44ac41a78fce07fc0fa8437084a1e6c1fa824d169d05ae06888c301be05b40ff817116fa080c54882051476044c1008b3f004605ac8ff923b166204f4914913b19c905ae46180d101be05c40ff816d16fa19f421982b4821f146c28c8b7b0d6e2dba06fc0d11186043c3d880df086619f43468788821f07fc1008b1d02ee2b9a06fc0d10cfa10cc3d8878481a3230c33e8433040a08040688b19146a043c16282c915de299406f89870fe61ae458f878681bf034408788c304022c641028a35059229940b582c515de0aec580841903fe2b8c1018a89086610942d980df02b204a4095812d161a2cbc119876b06c9037e068810f166a2c241008205146a0b0457a811311862c641648a650dce2c9c30984150d9a213c3fe80df0f6d06960df81c7082e05620b5c201040a28d41628aef04062a243408437004a069c591410f83fe080406881cd02d6043c10080d11632230c0ff8ae302e60fa41018a89040a28d44d3914503ea10b433b81a50f160e5c3e4923b027a1f9c3c98307130e0df43fd81d701ba06b600b8890834b080c10080d11512081451a81a500462bbc0128b23002a19f42198681086e1ad470d41a582d6043c10080d1163207fc57183e9040a28d4089867d086607d406e883f034a070c4c38785035a137c8ff8b07197a0eec20e41c3840208140688a35021e07fc5718203151219f43378433084a1684094812b025a2c34597836106ca20ec2cd41a5840208140688a35021e037441b897f107e2c640ff8ae307d2080c54488c30e9206944c385a1025604b40e18b0d165e1f543b4813c834b05ac10080d1163207fc57183e903ea06b40e4841d07762c1c3ac81a48393080446181ff0fce1d6409e41ad840608040688a8906de0dd45868b070eba06920b5c10f0402034458c88c303fe2b8c1f48205146a2c240b586550c26183c6ec8b2d01be072409e8379035a037441b839512fe356a0d6c20304022a2410281ad14690e5606f820101a22c6458483c10fd207fc57183e904062a2408986cd0cfa10cc0fa8839107e1ff420e87b306fa1c9c3c2898686f307fc10080d1039b2b8c1028a35086e109404d809f05662c020e4c20103fe03445718205146a19bc21281c9013e2c0492686dd0fc107260688201161205ac3078b2d03fe230c3098dd90caa2c641e087e9021e2b8c1f482031512081451a81f510e22c343ae898706fa1fec0eb80dd035b00942228b2282d72c240b580df8f1619bc21281ff0402230c58480d101be2c620b5c20101a22c641e087e9021e07fc57183e904062a2446181130d9a19f421981f50f6e25c44bd897d12fe1e6c1b7837d06ea2c344c38b070eba04f431e87d5121e1d242d692490f09043e10080d1163207fc57183e904062a241028a351186044c36681f5086e198c32e85150a36143c6ec8a6516561b9c3718b0915ee043c3db897d0f360de41be8aef130e1ae4290410f918619bc0ff8201084a1e2c06fc78f01b71f8409e40d19186044c36681ff01a248c40b581ad0392043c20783990cb2261c2d980db161248cc18289771ab2056c46180d102d607fc1028a43246206b40e4810f081e044c366839901b648cc584830512f626145c2897911be0f9c5ac83e516d200540118b430e4a1a6c35d889314c9036e46180d1246205ac0d681c9021e19644c385b303fe08041f38b5907ca2da41028a43077e044c366866f03ea1a040e68a650a36037c5a286e9171601b430a8395128620fc477890f01b612fc273809b091a140c5c84395840a07fc521851b086e109438b869f1686093611982ae81bf146c0358281113246ec41f893b01be1c5c00a80230d361c945a141cd83fe081452182010dc61b945c5809900da33ca0e4c20503fe230c068816b1486044c10087ed0fd229945d286e30dca2e2c04c806d196906b610281ff118603440b58a43022619bc100842505820b245a28a650dca0e5410281ff118603440b58a4305922994089820105822d143738b8b0dca48cc58483bf0d9a0934182897b0aa206b2087c1ff118603440b583bf246207d4100842d0cee043c32b865b0b5216b42d985b117322e5c4c38b850eb6214c09e879b107a1e2c91587370f91043e0ff88c301a205ac91881130d9a0804087836f06fa0dd45b4898716c21d7409e81a5161248cc3d1922b060a25ec4b8897f039218dc5cc87630fbe1f4c53241c9840a07fc46180d102d6290c0fa890f0a361f5453287490fbd069621686770e72055e3d387c8821f08140ff88c301a205ac52183bf246207d410091cb083a26145c28157021e) (ReplayFast.packedGroup 6 0x1ba45728b45077a03760d5869d088a2b6206dc1131186034406c817102ee043c1f586310f2a1f3c06f81ff0406080453c837d0b66268c1028a2902f21fac8a2843303ea10b421280dd15b2202c332897f11fa215c3ea87490e9a1d2c56a8ae102ae14c42ee86c9035a056409480da82af07fc101820114f2268c1028a29228a19f433785970b36117c0948add02b21c040d6410f840208140ff8a290a2a146c56d86e315c9037606c83eb01a218c43ca87cf01be230c0b881ff040608040bb8a7906fa16cc1028a290fd619f4337843303ea10b421280250a32202c332897f10ae1f540ac87490e9a1d2c0948ad515c2166c06dc3610f4e144a06cc0df0fd603444618113040a07fc0fa8201246e16cc1be80db23fe03640b6860b147648ec09e8631034e03440ff82011186044c06d91ff01b205b491d813d0c6226b41028a3b0c161c9c06f92370b661fac366914503ea2dbc06e851512c2243c2ed848f0922258c5b98713053e11846f740dd81a2230c06c816d03fe080408980db23fe48ec09e8631040a28ec0b7860b0e4e037c91b837d0b661fac5b880dd039207fc1028a3b03ea2dec28d81d88217056c2a991b5109d03760ff8b7116de26b41028a3b0b66451401180171012042c4ad8445236a097206cc8c301a248dc1028201145a03740128b1101b2181c3028b13088a2c5206cc0d1118607fc1008ad7228a0814516923701ba005c0ba89a510120094011811301b647fc91d813d07ee18cc39380df06fa16cc3f581f501b2042c4b18965121e1e6c28a851b16262c6c37386e315ed042e492837d0b6645143bc86f50d5103661008205145a230c068923701ba0094588802315da07fc56b811301b647fc91d813d07ee18cc06f85b30fd61b340fa82c905820aec06c8b1b15e22bec405890f0d761b94456897b1bea197c0e040dd83fe0804461811301b647fc91d813d01a22b5c3198205145a1c9c06f923706fa16cc3f586cd03ea03740858b1b021e10541608af10dce1b945898b5d1be9043e10081f5246e081451681ff15ae18cc0858b1b07ee071c28a816b162e2c4a085c2c90a36071a06ec8c30226036c8ff80d10b9e172c0e58e0681b7037c46180d1246e0df42d987eb022608140fa820102ae18cc0b68a2d01b62c6c164851b01ba2bc408581c70c12181c6fa86e91625042e10080d11186055c0b680dd15e2081451680db1636146c4d2863302ea037c91b85b30fd6044c366914503ea005c0858df50dd22c4c30388c511da12f4248889082170344461815702da080491b8205145a008c576801501ba2bc406d8b1b0a360b2431980df06fa16cc3f581130d9a10cc0fa84370c122434332810f0d361e6c13a83c7043a2c1206ec20101a2230c0ab816d246e03743038605162a069446180d102ae05b41008205145a036c58d80df246e042c04d809f10aa2bea0d2c201034a2c4a085c205040228b428d82c9021506961028201145a00942228b1081bb081410080d11186055c0b68a2d01b62c6c28d82c9134a18cc0ba80df246e0df42d987eb02261b348a281f5039a24344058665121e2bb434d88ad0586043c20e83c301ba005c0e08afb0df2224206ec1a501b9070610080d1118605b44d28205145a05d406f923706fa45142198437002a005c1398725101208a44ac88a302560b9419e410f81be230c06892370b660814100815702da28b406d8b1b0a361fac31981f50cca0b0c08986cd121a1a6c1be81cd15da0b240e283f307de037457d8959002a1c9206dc20101a2230c0ab816d0c66037c91b85b30fd6044c366866f03fe07d421281d703822bb40878665118a243c42b88ed12f60ae457882b516261b8c12680db1be90ae60eb8205040228b491b837d0b661b3421984370dca37d432f8b05043a056c00a802504ea1aec58842b5840a0804516806f098109360eb86cd04021b9c3718af70f6e37d2087c0d11186055c0b6820103822bb41028a2d0a322c4435d810e8383044c46180d102da075c1028201145a18cc06f923706fa16cc3f5866f03fe07d421281cd0a2a2c4c3718df50382036e3c5878d01b507060b68201040a28b40fa92370c66075c0e6851516261b8c6fa86e715ee008c16286cd02d61edc0e089771ab205620ebc2010c12181c6fa86e31625073601182c5038f069433282c301b905ae1028201145a1b340fa865d0a2a2c4c37386e315ee37d43cd897d0f6d055e06f88c301a248dc1be85b3022608140ff820114762b5c305816b167e008c0e381570a2a146c5b88b7b03931b9c5a283c900d60ae20e3c1ff02d62cfc06f80d11186044c91b81ff040a28ec011837d0b661b343378425106a25140e18b7b1062043a0e1c69f112505ae340843702d648e4358872282d703440ff820115ae182c1028a3b01be230c91b837d0b661fac08986cd03ea05ac09e8631034e2dbc0e181c702ae145428d850f16e22dec5b986e70dc644d45a28df5169e0f243db83f51931055e46180d103fe080409e81c70c622b5c30580df246e16cc3f581130d9a07d42168677121e25ec18281571be9071e21686770f161f2491441c383fe081451d81f50d361aec0e141a7804a14640ec416b81a207fc1008ad70c16081451d80df118648dc1be85b30fd6044c36681f502d6069c34d86b1038724345bd41a783fe081451d8681086e)))) (q (q (ReplayFast.packedGroup 6 0x14ea4b8c0fd2105259607b80fd1ed9258607b8f6a92b703dc7c5495981ee03e47a5495381f23eba4a2c4dd01911fb63f682e6928715dc48947e981f23eb2316c7e90fd61cc20e4c62d22ea07243d3493d827605dc173493b81fa03dc7c448fd81f223f2497c0f91f35248e02a886688ab10fc22a86b8921b15dc5df4909887e0e6427288e92405241e07e905091fb03dc7a748ef91a61ae2476c0f91f2921960df886491bf014475348c581ee317a433c0fd10cd230e07e908c918303dc7b348bb81f23e92371c20b087e1b8a459c6b9224e0a820b7c2d902dd22b610585d907361b0c497865c913300f428b8042819711a40654893a02609f475b488d89da441c3d84879905e02ba43bc7710afa0ce433a4871a2de1162433c0f91f5510ee21f84eb054a10ea432c57d0275218e44390ce90af1c441238d390d51214e3608890909f17dc25b483f866a20f6121883b99d6086241cc6ff045920de0288890906b03f47fe483181fa417240ac23d0197032c020480b8d862302402c76f0d551ff621f8d0a8ff715d419b857b045d1b7e2a686de8fe703ec7aa457b8af6221a2d0c4dd0b411ec612287b08fbf0cd43ef47ed979e22723f0d14d17d11f7e09d88472362234447885508fa710fc90947c78d823d1a3dcc4dd0de51ede07b8f548f6708f464a47b1866a08ba0e9c5c903a51eb617c82188f3703dc7b7479591aa23e42a84793866e08523bcc0f71eb11cf62bb873d0d711da6360903a8ec703dc7a94191832203223aec0fd1fad1d6e07b8f708dbf3704224465b8cb61b7a3a7c8f103a646c40b9813a8e7b449c29d472d8aca1cb239cc00b1ac91cde1cd86c3078d1cb624384488da31b4435444158bae015420a47258cce19cc27e47178d82417a389c2450492396237cc6c120911bce2bb845c8b4315dc2d046e58aee44c415041ef880e07ba371c8f505411b763e38c2c8b73175c2dc88f90a691ae62bb845a8aa721d443d90dd0aa51ade02a8ef68d630d540a7466586560f64090466387161e22330c201040a024a32fcf150d8a3c6a32ec7ab0f31196e46b88768cb30a0c22c4657a21a14da32ac8d508b518f61fc83b88c6f1dc41f5462d8c8a07b230ac2030402047a309c2191b0a21e2308c5d70945183e07d835305e5182e1a8815a8c131b1c790460782120bca301c64d0a0918062ba83e88bbb1b2478a45cf8fae14122e5c6190c4212d22dcc055001116b619d822f18da22022d5c2ff18f916a608185810aae151a2d0c5c9225d15ee469855391ee154622e852389ba2f1425b451b8be2441488484b68a2b45cc29b4513a36204e2287c5d700aa43ca276c2ff1b8d124e160886089231244249841489cf1754365849c89bf0e6c2ec81d2899b17f406844c185fe12fe1cd85d919e912f62bf84b68837016c20d441d9e421b0c78d441b8be244143d784cd184d106608f917f0249105e47c8540882b23d429c441380a6248a207c6c912790fde12a91be87eb1b2487843f38416361a1f7c6c1173d0fae105895287d3110c59e410b8b5a042a1f3c20b23f90f260298990878f081c87f43c583ee378a1e0c6c11bbd06d602c81b4877f016c91243998416484a1cbc25523910e5602a8a0086f30eec874436f88ea455219ed19909650c1e1038972860b081c5ef42c980a62ce2162c5b10de50b0e0fd8906858310fc90642bb8702262a15cc4c919590ad6025911a806f10fc01b42718c2e27ca137c271086209ba14fc05f21a509d602d91ea84bb18fc875424d820236620f9c05521f9043e080810e83b3100c90c41d78b7e485a0e6c05f22f9072620581f2838f170c45d41c5872238520e1c5b921e907060848546835b189c86a41ab8e9e1aaa0d3cc55034b15d4590416f8a4603c20b6c4c90b4d05ae27582a512d1056e08082f282b3180c333860082af108c147413d801605745eb88630295044e2be845a821f0d5417940df8c3a1f2206ec2db0d62148206dc28d04450366261844b0a3e12ca068c1ff0402230c06d813d01a203640bb8171247a0374316872d15c1037646180d101b205c40bb81ff0402037406d813d07ca1cf456a40dd83fe080446180df01a203640b8820302ee29e41be85b3040a28a43f581130d9a07d40ab8159168a0ef408786090c0e18145748adb15be1b8c06e8ae4821f25f436681ff03ea080433287b7021e2ba20acc201040a07fc51481f502b2199428a851b15b61b9c572415983fe08040ad415781be230c06880d902e207fc101820102ee29e41be820514521fac08981f502b22d140ab815b8c12181c57486e915b5055e461820103fe034406c817703ea037c3f58171040a28a41018a7906fa05645a280db027a16cc08986cd0cde10cc21b842502ae2ba408788c511be1b9457282c9121a070c40a869b159a0eec3f18ad3043a1a541364159877a0b043cd415781be230c06880d902e207fc101820102ee29e41be85b3040a28a43f581130d9a07d41e087b70f3625ec16482c1121e2b945a285150dce2b6a06dc0df1186034406c817103fe080c100817714f20df42d9820514521fac08986cd03ea1e5431883eb01b62ba430483c10f6e25ec4be890f0f36145428d82c115b62b943738b4481b703641f580d101be230c0b881ff040608040bb8a7906fa081451487eb02261b340fa80db0c0e181456d8adf0dc6) (q (ReplayFast.packedGroup 6 0xba46de819f0bea037c6e4862f0f1e047408b8547152e2a840e18729153d1e3e0fd81f903ee29e456b8ae902361e3c2a390df15d5067e174810906ee37c408e819b033e01748a54e1f809a014453accf121ca34421c1c38314e9386e88a8d349c33002c02e811f07bb0f74708463d86fe18f270ac443101118663dd91ff0f42190c30c85fa975b253c86b90dd0aea0cdc5d68c54868b0d1418782f29087057431d4133a196210c0994e11823e048c31281ba8f2715d43c94e078c0e3084112822706860d348a44a758b7629d26fcc6190c8610f269dc011048634ec10c4a5194a23e747cc85d51f2d29467ff85db0bb23fca4daca510aee3fc24d9c6950d2e16724d5c9ab13661d344da4df5869608ea6f8c1090a91377e18c810e82b70d040808ddf02b5379e1878606877704041dd4de38632000a6efc3431bb30e240a543bb86860c3c177437387760dca1cec8b70739371e31581ba9b5b03ec177437386e61f926ccc351047536260ae814c9b0f0bcc6c2d14f05e9356e865889d21ba044a3c0c5c30f0135663a2873f0b860e2c3c34d4b8dde1bac1ef8d458c461f226a1c55d0a8d32a62368ca89a7f18642da863f087915fe2bf844c9a7329cc3a14d0fa40e47c425b457f889e15fc2a448078412012c4034d0b863a35f2682c1bd0165340e3478693200533ae0258eaa99cb1a4c8354cd780c23e52532c05314c922b622188ac9633147c58c4ae388822b8a530c44114c110ee104843a997b10fc40443e788860f9a65dc43f24450f163f383c495b31b2482a46b7891a1ada25ec05f09792ad656c8ab4872f10c41cb4cb5a372113a521c0611485213e030884e995b01847cf4c9b8d1a413264cc68f1f59261e09c8987219531de3498eca85c7089c171822296730f441d747ed8f761e7a3a7c245167105e63608f1a82ef137425741758aee0cd40bb874f02f205d43f64177866a15dc105880307ce05dc4ee498785f2055409141738af2082c4c38b7f114632240b98179236223c429d417397d205cc5bf4c71a2ee19c40dd4af584162bd2637c2670449269e1cd85d900a2269a635c7bb0de10446005811098d305540a84c6791a223544508c65901a31c2586c5751619317e21183ae98bb03dc7c0449b81ee3d5a24cc0f71ed112562bb84950932126c8a044958416246424a83e68db71c4436d86a498b706fc152887082ef211c0bb813a98b31a5482c474f8aee1d3c29d4c5781f63fa261dc69120d530ce3469058986303ec8454c2f81f64212614c69520152c3632b853711e223e486b88a5161a31f2606c8b5073d1c063808756980f0cd46374b0d85f20b8458646578aea195c48d4bff809e3afa5fdc1f703f604ca5efc57921312f6623486b8979f15d429b4bc58d2a400a485c57512152efe7ef907122b63b2a32ec6c30cb92b5645084a905ca2b543cc4ba7a09e1b2c8214ba58d8e413a5d1c5770baa138c8974ba18bb2175c84d41d189c607425cfc5d92135261e4c388089733014c0258ed0972f175c6c64b9185b203ca5c5c6490fb9133e891853682230a348ad84cf02210b8e17c823d05c5261e2bc8986970b0e041af440b88161f8a4c3c84911ee261a5c1c5d70d9212725c0c043007e0b641364b7f8af20ce4105880307ce211c450813b02ee322258dc6c71635201e403823096131eec58491fe96fb1eec3a24b7b866e08c25bcc04b1d352dde364896096eb03dc7ba4b238af214dc19a8b2296e703dc7c64b7191ee33fa5b7c5fb01a12da6363901896c71b1c7354b618d8e41925aec05500a23cd25acd0510d9641925a7c6c720b52d1636486c721752d0e2eb8c070c210b0e2d982c293bb082c4ee46b78d921b1c7e044cd80a61ada1d9c4250cee10b41d984cc87eb014c1fa4b3f8d8e3dda59ec6c70d923e4259ccceb042d196e32d8216960b30ac3ba46db960a1b6a59ac8a509d9230607d88c0966703ec7924987930e2fa2598c051037e2c7440149d180a206fc4e88802965f03e47da4b2d97a615e428a4b2b81f63f1a593c0f71ebd2c8e47888f921ae22941178c7318f92c563608b14964303e407b8f5094af1dbc52b4b1f81f63faa58ec84702752c6e88085df0f692c66339866b0a4a17f42584b1780a63c3258ac71117052c4e07b8eea8ef71dec3a144bd839a13dc25e824a962303ec820497981f625e245dc0fb11752c3e2ed84a2961b379c1174b018416445c5804b098f3e2c1e1ff87e2960b1ea461d4b01866a0fcc639822e906f082441b4ad58f520be43a2489b91362324399497b81f625ea3f9c207048a2b523dbc7f302021eda57dc56f13512bde1c982e695eb0cd458748c381f6230a578c0e70771277619a89dc95df03ec7934aed8d82471a572c1b707712ad655a8fbe95c71b244304adf80aa40d256cc05520a92b564038d14956b01547d74a658d9213a45e84a618d921a2a521c5f7096928ee0268e92946b221c1174a2d81f63f8a500c0fb206527ce07c8fa693a321740bf493f8af20ce449f8880934f06fc4d349ad8ee215e41f549a7a35214e24d2c57907d1264619a823093170e6c827498782ea14ea4b8c0fb12e1184602a8610930b1c7c88882dd85ba0b6c020497f80aa13943e991ee92fb0914617497b9ece03fc7d248c581fa23124bcc0f71ef525de07d9034892f15dc21f88910d16234c47b86f3092e) (ReplayFast.packedGroup 6 0xca418e8d671b26432c451882b006a2854006807f009233c40098c3d00ed00d601a8da901d6038c2a680df1a6a03dc20181211032113c241848703ea18a421e81df196e023416a40e381be34d407b80df1a6a05740718dc301be34d40e183511ae206e467883471ace004c10380351b52110c1968401074215d46cd868f001a36bc12285331a22076c02f8d4d17063682299cc0114690e8622183a08803110c0a6856f0743003429b804911e9070e07580df1a6a05740e180df1a6a0cb46c980351b52038c6e1815d05f20dfc86588a311ee14dc2b78575029a366c201869706bd0d1e075832903ea03ac0ec82bb01c6314c113835f0802100c0068d710372037c69a81fb03ee057470c8a8d054a34420ecc31b1b0906e606f8d3503b2364c080834d068603ac01a8da902ba07d40dc82d583f607f40fb8a15001a358c872805b1a9a07c46d086450bae28920ecc0eb01be34d40fd81f903ea07f40ec834706ae03dc0ae81b9007a284c12c8ae483b3037c69a815d01be34d407182df03b203ac07b807f08060d7c19181c280ff07ec0fc81f714f201fc88a41d983f607f40fb8a15007a100c5c240e381d6037c69a80351b52110c0fd81f503fa0cb41aa834906b2000c6c980f702ba038c0dc856d144106e607381d9064e0ee2071c1f501ee05740dc8d6703f607e40fe8cf100260b5417c832721960ee44518c011a22038c510811d14250b5607b815d038715b409141b986524544112811f05120a140a4c2d3195d03ae6de80df1a6a00d46d481f501d6153407b815d024604841bf83d917de36bc0a48dc306aa0d6419583b904be00f40c6c2d5044505260ae81fb03fa07dc3a487830ee22a7c5138149222a2b0403f888f0a662b12075c0df1a6a00d46d481fb03f207d40fb818d06aa0d0c1a68dc3037203ac0e1831507720b641d08149152e047453c43a183f607e42378d9b0aea2a1c08e8abc8373037c69a815d01be34d40c683551b8600d46d481fb03fa07dc50a8149144605042ba8d9a81d7037c69a818d06aa04041a683431b7a07d40e18123023e076431281b9077206ec07582d91282010c3e485bd184610f40ef862e837310ac0dc427fa43a23ca0e1c0df02ba34d20dcc68305e906366de80df1a6a07ec0fe81f71b2603dc0ae81b905f20bfc091811f1ace18941d0814d142a070c006827f0e52063402e807f07c21f3428b80f10c3f134422543a181be34d46de8d9302ba03dc0dc82f9023e0bfc6b382bb03ea100c30f803d04be0e8230fc11f03ea09fc1d0d1d9077109fe16a82d9043d076670e8af08373037c69a832d1b2600d46d4815d037235c486588a311ee14dc29c856f01ee05341968d932196227486b81fb03f207f40ec811f0242284c08a80b5046234420ecc0f703b209fc0c0800c84ff17246a685d70bb236846e487a50f4e18ac1f08a0903761f3426c90f883b3060c1e991848373037c69a80351b520cb41a8834706b60d5c6e18dbd01ee05740ec81b90aea1a5c6cd41b9837214da0ecc1f50a9a048c09083d906560ee412a8d4105aa00f20dcc8f1129e22043488dae81bf00d46d4832d01bd06ce34b8d7081bf037c6cd92210aee211c4688a5f244206568d888f1176a0a8206fc47b01be04de2bc81338d26370a06fc1fb03ee04dc8d888f1172900d60fd81f7065a00d46c980df0266065469a80fd0366359c17f8dbd0ac2072c09288130ade04dc422885b001a17240fc81f7009206240be8d4c83670cb406f81951a6a089411e82551ae22fec4238885045d065608180df02ba063e2af8122831b047c09181fb03fa07dc50a814d00fe070c70883e10e5104ce19680351b2603f406f81fb03ee432c451885f026637240ca81fb03f207dc0ae811f151e445402481811a9a0e6c0bd4133865a00d46c980fd01be07ec0fe81f7026634d40ae811f151e286488a80b500fe05240c0915f00c5037e17c80351b2607ec0fc81f7065a037c0dc81b3023a29e40998d351c3605240c6818f191a29fc5448dc906d21e4454541b3865a00d46c980df037203f465581211b920f6407e8121195606bc0d980fd03f607dc00681850302223c5488a9b03961e443e48aa0826707ec0fb813283730be40fd81f702ba06560998d3481bf03f417c80351b2607e40fb832d1a9a037c08d85490b92065470f817c832b216c44f90ca81bf00d46c98d4d01fa0be40fd81f903ee0cb406f8a791c3e076486588a310be05f42e4854a81bf353407e832d023a0f642a485c90c3e037c0ec854681d3016c88a40df83f607e40fe81f7142a387c03f817d2366386a01ac32d01be35340ca830f062a00d407481b9023a187c6f841b983f607e40fa81fd03ee29e450984030d12038c1dc40e98212387c0fd81f903ee046c0ae85471be234d42b785c9026e21640be40358632359c1038d4d021207ec0fc81fd03ee4394688868901d2268c53c8a290236057401a85471a6a2b34006856f166202041088ace81d304240fd81f503fa07dc08e81170372151c6f88a150c7e03a4046872d0879065606f8d4d02120cb461083930abe151c6f88125024615bc2e483d30c3e05748728d351aee344206fc10901be30841d08941032a072c1bb8df10ab636f40e187c904fe1ca60fc81f70c5e04645698ae90e562b9a317c1fb03ee467454740df821207ec0fb8315063a))) (q (ReplayFast.packedGroup 6 0x11523ffc0031979143e001850e8b73000c2dc441580061052127c003049d124600184908fef000c60c47f1800622421e4c00307910fd600183f4893b000c24e4791800644721f7c00307dd1e3e0018bd08e5b000c4b9472b8006357a1e0c00307810fa600183e88e53000c698472580062e6a0c5c00303151bd600186f4830f000c0c3470580061fc2345c0030fed1a2600187fe8d0f000c401468380062182331c003220118e600189148c67000c86c462f80061a2a312c003122d183e00188088013000c00446078006246221cc003087117ae00190fa8b63000c88f458180062742285c00312dd0e8610281ff074110d610e86148803034433e866f03fe10b4340842507620ed408281b487432d441d08a4f015628f21d0c20503fe20421c7c66f040a07fc34084fd01850dd62e4839301a10d4e33e866f03fe10b4340842501a206d41d743479b3a10cc0ff842d086e109410191871a2634dc36484e9054a0b24554812d16a90d161d780d0863719f433781ff040210b421282030d2e09341d781931696476c63c430d82c2159c09043098aca15ac21e42d1902e1dda104c38f040f0b4c13941eda37a071c23c86630449063e129830d044903ae8de87868007000c0f6818f000603ec10382091f8a0c6c075834105e503ae10482071f8a03ac105c6971fa503ae0c7831b05a2081c7ef8d6b1ace08247e2876f000603ec0758531041611442ba83450e4e0bcc305832d1ea616743aa867513aa2554469884911ee1ae409d81390a7614dc2d8850b0c660dd4302890f11560c221a2c31b05a2000c07d87850b7e29ca18dc2d100060e2c18e91bd0f090b46103820905a21a547e242d18636000a0c7c18f05a10c6e18c914501f60bd41a282f307f2087a168c209040e3f1400181ed863207b20c7c18f00060c6407d8225032308dc179418f831e081c16881911fba0b562b6874285a3000c103831d1fba064610386910d2a3f643b88fde831f000c0759145040e08240c789d7061e0c6418a8fc503220b5434b86951fa63f7c18d83b90aea081c1048fc50d2e3f4c3488fd900060b446cc823d04b2391c23686ab2266116a18dc0fb05ee108c1fd85af1b3205748c942d580060c6410382091f8a03ac2988f53136608241038fc501d627f42bc81f58d2a3f7a0c8c00313ae0c6410382091f8a03ac298835106a63d4c7ef8579136627f20c7c2f9000603ec179800305f2063c307820703223f7c07d80eb065a0d447a985790eaa255442488f7027214dc0aa89c883230be40f6418f85f2081c10481ed1f8903ae10480eb040e3f14001818f061a07b20c7c20901d6081c7e280030632063c00181f5041203ac1038fc5228a381a0c7c191031d063612f818d0089063e104820701d63f1400181f502120c640c7419181d608241038fc5000607d4084840122ee0c6464880eb041206441038fc506360b548c3431b8412081c0758fc507a2089a16ac25f04490646104820701d63f1400181f50322082407582071f8a000c0fa83f9192108e6885845a843f08948a4822683230c6430340eb8d2207d40c8823904a2000c10f82cb1b320b5c2119145086a0a2434a823b0d2e0894001862f063603ac64189c50006042400682d5095a190415b872523ea17fa110c31904410b561bb8df10b6a191c2cf421f80060c6411c8251043d08e66f180030c0e308421a81090d060d1c08f419183ea10d4001810903221a543c390ef0b7e151a0c8c1f5040e3f6400186970d2a3f4c7ef82d51842181c305832d04723d4c2be83a11dfe160426e84e31faa017c0c884b68b03000c303832d040e19d43b88fdd0aba1d0a1d0c57d0006081c275845d221e23440df85df1f2a1ed44a08fe085ab081c7ec862500060e841a582d48743081c7ec86250d2e3f4c34a8fdf07423d4c2be82f9086a000c8a2862f0b023f743b88a0f0fa23f842f5823905a226ec1dc45eb8476273419687050ce9160600186950c5e16041038fd90c4a1a5c7e98fdf07423d4c2be82f9086a451418b83b905a208ec19680eb0c7217ac7f087d10f6a283c4aa86a3180917ae1038fd31fb230b43d385eb0f7617c42cf8fdb1faa19e438884e30e3a13f44f74639800604246a1462f8fc618e432483768b03081c7ec86250d2a3f7c0018581137d189610383a11ea61a547ef86971fa610d41a380030212451411e8237186e0f3c3128e4704b20ee48d083ff07fa3f844d587d1134204ac4ef46258afa000c103846d08b6232c46386ab0b031dc418e8fdc87430be410386951fbe10d41a38003021245141a885af0296053c61b864b081615bc2c083cf07720b446cc890105b6276c4e287111fb61bbc705851d08790b4610386951fbe1a5c7e9829b05960b4415483a109d63bfa21ac0030682379a200c5bb0b82151a1a3c55f00060d1c1a983511be2070431f85bb13c10d1e00183470c0d0e86103868712da117438888cb119e3f6c46489310dda10d43d48fe118f61eec7ee4347800604248a2811b0afe070216acc3707f637d20fac003040e3f5c18c82071fae07b6001914501f6361a0e1c2d901e906e6201814f03d903ae1748c9c81c7037c7db8b9f2129037e04690a50bb63ee2046c5d70baa3ef203fc18103e101de2eb817c806b037c69a815d01be34d407580e30a9a03dc0fd81f903fa07dc196812305f2) (q (ReplayFast.packedGroup 6 0xbe40ff820302960534196856f12e91006007860e8767002447c43a18c1e228a1c7c66f07650d4e0048654846f12ec2f54191840a07fc0c8823706a601cc51c80ab148d0d4e10281ff040228ac0558a28846f07fc100806f014201b45674191812a01b446d4095840a080452480731461007600e8695012a06442ff91f506a506460c89143003a02540c891470cde10b421b8425071e017402b83af052a1f8c11b897e871f007404a8697071d0d4e04a888b1592118218dc05d033102564458094852f15dc2be8e02812b025414b831b0206003218dc01d134a07fc100880f08c2065c18d8198852f007434b8855032200748a386911b3a19f4340848b0cde167c212843306c20a5c6848cc31a2e34bc69183390afa11b461c4297852e139466983a11bed0a5e337868109fe19f42cf8297074236c214bc42508660d846678cc5112a338a04ac095003a064434891471a26332c6d883a10801025600581ff0406025414b814a812b025469b429783220a5c44e8d95065a4774631429786a6007441782970d2e378214bc3530536365404a800b1a92064400e914704ee07fc10184411b3a344c69b8ccb0ba2053414b8dab0ade33cc066800f0a1602c424783e686a7025469b800b03fe080c0a6856f053635240c8801d228e10d44708d131b46002c2728911119e45940588ccb019a33cc146805906a636dc6a785c90d8a363221ad14721ba10d4661845b08da1a446914435a28e244422d8cd308da1a446fb43a18cfa19bc340845108da13fc24583a0812b064400e91470cfa19bc2198681084a04a41b080951ba6333c68b8ddb0d221a5c6eb84ff0b3e3744245846d09ca15f463a4095832200748a3809508031a5c6ce40bf95622ab43a58ab2812b04a433e866f040a07fc340845109fe167c04a80bf09ca37f419c857d09c102fe33e81290cde11442cf8205040610044b9889519c6358402c8d07019a287c0958a5a812b19f4094866f08a2167c00582050406330c69783390afa2ab452e8023086a2ee200ec095003a35ca04ac88b012a002c21981ff084a080c0a5814d0ed60d7a00ecd37012a002c30a888b086610941ae888b1b2a02540c8821d05f202fc47d83350406081401e804915ea332c1028203003a291400b8aa4803b0814101801d0032286a4ddc7711a6526ce44085df0cc526ae0968606934b17fc4be83b093470cd46ed49a181fe06624b7c12f02622a324b6c0f90331236e0ff820115fe027c56e434788b2002446a4095817e06443378433040a08042168681086e109410184fd055e470c04a828d1b46461c6ce8d1319e61b244b782a515fe294c066806d1996354446d4095801a10b421b8295040a080404a84b90cde1a0405f84fd238610941578da3068e2406081880e8bff19bc2168677084a25b21d8c66f085a19dc21283b10bf20342230c66f085a19dc2128900817f02fc21b8425055e08140ff84610182344a230c4250cde1a4c3f1888b017e10dc157820503fe10b433b8d1300ae01740638295075e118406885ff12ff1e84374844a92fb07fc100842d084a041c5a5913e92db0ed42ff80d09117450c0c840bf8d2602fa14bc00b0cde19dc02c896c817f1a0421b80bf052e140e3478722817f19bc340809b0a0610dc21282af03fe080c2e8880f029636cc196888b029a15bc17a8915017e25f41d6897f046235fc6c185d51b1d25fe44285df1b8a1ed46e5497d9b4636ac2eb8d4e922b19bc33b85fb075a17e2445c191040a080c10e803d0521203e337842d0cee109408080ff12010a5e212866f0fc6203c340809b0a0610dc157843303fe080c1b2829715522d5491f8bf0901f10cc2168437084a268a148c66f0d02026c2818437084a0abc219842d1b46332c8c384e9054a26820c8c66f086608140ff8201085a1a0421b842504060a4414789151116383c227809500b2015c42a8191046e09ac4be847908c61a4c230814d0e461f8c68989a30cfa10cc3c382971342303c5d88c110d3e336214bc433084a0d9410281ff09d2203c6fe829717ed25f611b867d0d02122c3468d130cde1a0427f897d1a9e19f433781ff040625fc0a6855f0b2d268e1529186934308141018aa914a6008c5d8497f8cfa19bc21984250b3e0d9469b8973837e10060ff8a9516c908de33e86810d2e475a0c8c2050402025402b80590802222c024844f0a9a383c234867d086607fc3408437040611ec244803d04da1a5411b87870e46052c37587bb1b62278c34a8973032225f6275896f1bc106460c884591b3906466d188cf2206232c46486950d9212942e4835303220be46df87331b8925ce337868109fe347468c8d2f1a1234ac4b787710afa322a445c2050402002c04a40bf840a07fc05f888a92df138c2748d1892db17ec1a9453d829a14f409044018cde19dc2ff84009233110c2208df2922f10cc21b8c34922b10b421b8291121f13641474901875e2dba47dc43f08823782299c60f10f5109e2168437084d000e001853291eb000c60048f380063852455c003195118060018600913f000c58d44938006124a273c00309cd224600189a4911f000c5714861800623ea42fc003166121660018a6490a7000c42948458006298240bc00312fd2046001897c892f000c24b48098006484a401c00321cd1ff600187fc8fa7000c3e944558006) (ReplayFast.packedGroup 6 0xd12034c44316fd007e337867700d2080c10281410182027c33e866f086610dc00f85f10b361a5c3478273017d007e00f812fa28619bc04f867d018227542cd8203040a050421984370d2e09ac05fc433084a027c1b2866f086e1f8c15784610d1e13f405f812f0dfa04c205fc4250cde1f8c4df80bf15861bf45f940bf884a19bc3f181ff017e2d3437e8b6c817f19f42198787137e080c09689a3017e2a9434f8e0c89fb26fc0ff820309fa2abc55f44618d0210dc2814131937e07fc1018461143d04be4df81ff04062b0c098812f154513f64df81ff04062afc098812f153911864df81ff040625ba1c7c6c115b103064ea8d4f018236aa1aec04d19e50a465f5844881830a4434a8017137e10dc2128693055e35cc6ce80c10876344a148c66f040a07fc3408677086e10942fd86950d260abc27e80c71b46110c4df80d10726005c2eb85811a25033e4d286f2803f27541c7401b93aa17f200bc01b002e0804102830b101e136439c801f003610cc100842d040625ca00fc35d0522034400d801704020814185880f09b235940058535002e006c10082050616203c00f8203227a111401f80cf122d0d7600d801704020814185880f09b201646b24291802e0804102830b043b19bc33b806993aa17ea00fc201040a005c1858437101e136400d8d650016007c21982030242111401f826b0521019e23386930b35007e689801b002e0804102830b101e136402b8d64803727541008205002e0c2c00e91c12286118200bc0170036007c009800f248a331a00fc01b19da00449228cbe803733cc00d914313aa1a340078cd5199e26fc04f867d0cde10cc21283610b36338c2bc8339003d006e10282030912099c02240179472005c67989bf013e19f43378433040a07fc1008425040627548a1806706c2166c00d4067a28627544df809f0cfa19bc219820503fe080421282030d2a1a4c1ae85990037006c00f812d14fa019c50d401f840a0804585806714b9006e4df820503fe080410181311bba019c4cf4017947201a400b844d0a9a26fc00d924319b227548a1856d19aa333c66f893f19c6007c3498cd0803f26fc04f867d0cde11442bb85991469006e1028203197e27540a0821c802f07fc101801f002e006c549421d884a10cc2168437190226fc04f867d0cde166467c857713c501a651c8a4500d226fc219842d086e10944ea8c810aee15e467c86931a0d01a633e8681001e01a42229143147e122c4ea91470402080c093913b043a26fc52385771b06283c6ea4a47937e35ec5078dd0947f26fc10282030282275466a85790d26338a034c20503fe080451f8a2900d22b6a51fc20503fe01c40338a3e948b33cc51a8463013e19f43378a3d93aa16624f1c20d137e027c219820503fe10941018a411532005c65f89e3228e33dc1ae8cef066a2d9a51ccd69002633ca51ac20503fe0804520806715c128ce4e68daa9457128c3658dca944f01244b64a2599b60662510c6c10c5d287e5ab812b1555285e361862e80e701cc50b4a1d840a0804101837514f601bc509417b937e1a1c42e817a941f0cd4171480f840a080440749e1943e283a1bac20104062a0c1028203154e01ac50e417b837e05ec1ba89e0943f08140ff8201143e2b6c0358a3e943f08140ff820100e601bc51440c180be030250cc5790321283e10281ff04022d1c567806d147127f6102820114ce2f740358b2493df08041018a7b00da2a9a4f1d14319d903060ff8205018127860df921d0d111b7e36f8538939b041c4e649df97523152067c66f0d0210dc212885513be033c27e49df840a07fc02b80c293b71b145a145f381f217ca4ebc87d0d05275607e86d493a3004c40149cd83fe08044e645f383fe08044e8424d820e17cc12649d180ba065a4e6c5f300c206624e2c10523e526fe04f8d3688c30814100830b08c1268e558812d1895007e10281ff040628f400f8a149343435c312491d809e1b1448e497d9346362a431c60f10c5240640d868a912b090c8fc822e8db701442ec81908c2b10fc29e822c886b13a418dc6c9172d09360ff82010635027e0ff8203049a24040a5809f01a214d421a453da1ae1c12126c24d0202027c06881ff0406052c29ac2e90c29093604f80d103fe08042168425075e1b6c4d0409f840a07fc21b8425086a093429a88950a6a0814100830b086e10d4216809f22860a3a256c5c90323110c4be40d79466292c0398a68813f10d40808437084a09341568535001a12ac2568d1319e608140ff82010322035c04f8bcd00d62bf204fc09f01462e1a29ac4350202093433e866f03fe19dc101853d0bf617e4902832d06aa05342cb856f227a35cc2a685c9040a080c6d5853511e2435c8a1822f1ad2090c0a08cca934b43743124435886a36524bfc3b30a6925f61d9853a92e718548d2812092c711a41a948db885a10942f880d1075e1b6c4be4353887e0d4a44ac05f055e0302445c60f160514f608181ff0402080c29e480f803a026221ac43502061b5236dc42d084a381236ac2010406157c09046558992112a2ffc0b122ce08b22f5c011048614ce299821887431fbc00883a08ba30f9c30785c911462bdc068408b811614e21bec5b306fa1dd436a896289c31b0436d448f8d820fa20e9c39303a510d66d58201040603dc09086150a9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1419e4027800a009a0dac0051835065e0028a7683270014163417b800a300a0b8c00523e104c6002843c825b00141dc412b80a6002206bc4750986112a068c00500be119c69f84b6817f001427a843d0c4602fa060c4c9089d02fe37586f1013f0b5c8d5409589ee436a049c51517a5022e5f48d7917a501ce5da83e880db2ff43d3406b86aa0bda034c08f2429019e11182250896113437386bf0d1a16fc39d838b0f09007e14382db0445007602f82b880371b242eb8728802f1b243c7400584020814002830b0036016400e8092800b001400d8017137e08041018069001601844ea81211232153400488f9003e0a84098401f80d6019c036801b00d2001400b806113aa246430788a3040608048e282f903fe007c2e4819b072637942ea8def05ca0eb46e8406b803601a433786811205019e03580690016080c1008121088a275404f867d0cde019a036c017003601a4002806113aa246400488f90016080c100812100d611142a689bf0cde1a046f982a10a6e37842b7890308cd01a60368017000a10fc30788a3003607fc1008073072601a48f38005002e26fc6ca8c8913ba371434a8d7280e701b44df80730aee005c002801b03fe080406881970b9204140b84073803607fc1008069169636aa034c06b00e6005c0368005087e002447484b900d217245158da280e7006c4e68dab00da005c4df8005087e002446a801b0aee01cc3dc884e80db007c00d81ff040201b2039c005002e12b4034406f89ca480a036c5c912d901ae0358d130182005c4df806d19f2275467e857700de0f2467d406f818233e44df8577000a005c256808a80db0304035801b013e19f4337820503fe08042168437012a01844e6808b0b32172400f806f052a436c26e8073017e2e24570806d148101ce2258469040a080c03980bf01ae288a05fc0bf137d035e1008203150e01b455b4073887e001400b89bf025a002446a845680df007c0028017137e278403980a1135601ba04ac09f0cfa19bc340801d09fe278404a80a1147a01ce4df89e100e604b4102820101ad0306102820308a2050400f80c1026233cc2e4808b003a278422181ff0402006c0cd8005002e26fc6d18ccb0baa03346e58073075a04b409585d11b2904c64ea8daa80e70814101837500e62872060c06b1a25022e00d8061148601a2035c01b00ba07fc100808b00d60662045c08b000a005c4df85c9003e030409889151b5615dc0b8c3e71b2904c600d80c103261b52037c37500de27ba04ac20113fa0254037806d15e503062f9801a811726fc00d805d148601a42e4801f23861374126808b017f15dc6d5408b803e001400b860680d3006c0ff8201085a1094512819a803f007c002c005003607fc1008a26803f005c00f8069058a002400f806911f2006c100820313aa03e40458de480d703e400d40698ade1a5c1018205028210cc21b868f04e61a4c05f401f9b3a007c1008205061607348ef8017032228cc00d4025920200aa00fc0250036005c10281ff0402007c098805d188a479c5a58919001223a406184dd00d60f9c0348df280d7374c034c6c90949007e4ea89191a92006c100820301f2007c090402593aa19bc33e86770bf2246400d81ff0d020ec408281b5188a44f400fc54d1b56005c4bf401b803e19bc2168677084a0ed400d80d0803f353c060867d013e19bc00f859f004a01a4035805f137e0804102830b043a005c0ff8171052e181c26e80c282e3007c6ce406ba2be042446d406984020814012830b043a030433e809f0cde007c2cf8171059201ac0bd8069058b110c4ea8de480d3030433e809f0cde007c2cf802504020814185821d02e20b24035817b137e005c40488f913aa37942bc80690a6e37442a6913c82f726fc0df8201040a0c2c00b843f0afa05ec303835310be137419890db03fe08145208203153210b421b82c5052a2d22035c9bf02e206fc1008205004a0c2c10e80c10cfa027c337801f0b3e005c0ff8ded1a0e10fc0bd89d5052e217c520806d019a01ac5c48ce31692109c8a1914712f90b260608dc5018219f404f866f003e167c012800b22be26fc0b88201040a0c2c10e801705923794221857900d220246e888f915f244f2164c0c10cfa027c337801f0b3e00944df8171037e0804102830b043a005c0ff857d0c0e237442a8b5682e326fc1008205004a0c2c10e80c10cfa027c337801f0b3e005c68c8d2f087e15f438286870c0e437488c84dd025e348429b854d137e15f4531412fa2be17c400584b6804b007c00b88fb025e203c25c84d902620b240128d1d1a4e015436287f0804b0b2400f88fb0182005c40488e9004a37f46f68e1709ca1b149014025802e26fc00f88fb0592014438291b10c1e228c0bd880911d22354337868109fe030433e809f0b3e00946f08de90d8a143c2518de50b9205c41bb8c891ba100964df8017040a07fc10188650afa044c4cf83c9157611a4012803f19a50b2600f80c1137e35846aa8d571aba34342be86c5059104c602b801d0cc104be4ea821d025e153400f88fb0182005c4df81311bda37946aa8de10af216e210ec35d1a9d04c606089bf052e007c47d80170d0e446429b8daa825f030433e809f0cde007c2cf821d0a86367465089bf003e23ec0608017052e1c1486e8a62803f04bc2168425003e) (ReplayFast.packedGroup 6 0x11a40128d9b1ae215dc69a81fb03fa07dc03a8077103e00cc016822b0002003c0568cf11a22133e07b90e480eb00946cd85751b8615dc69a81fb03fa04cc6b3817d047a089417c80f71bbe364c865889d1146437440e8459005a1374007807514e905f60fd81fd134a08ba099c011112901de42d8cc908d200946cd8d7103f607f40be80330266206c24285bd119636bc22c80771b4207ec0fe80331046249422784c917f236d20beccc9004a366c2ba8dc3026f091c3468dae80ef00946cd85771a6a15bc0fc81f709ca344449c8d4d00aa01da099c0251b3611a40fd8cc903fa00cc40d88cb08b213744118887045a0a6c2ba8dc30d1a122c29684eb09c634448cf8da0804b07ec0fb80251a6a04cc23d8cc902fa208442381368267009469a81f7089a1a5c2a68d71026606ce2bc84cf17d1009607b802482fb07ec0fe846908f2260c0194025804a05f4347814f029a36bc19680351992267c23481b303f607f41238c1f134b47dc019499f88ce193c0c6417d804a15bc0be803508f6052c0a0800d133e02d46a6827f1b42016c4d1c44b0a5232e24cfc14108f6076c0ce8cb90a52169a0bec02502fa35344d1859103f607e40fe800d02420604184899f1425268e0fd81fd03ee28546b18ac901de267e23a89878a52112a13fc05504fd00960128d4d02ba05f6664800d009205f42b7827f1b42261c02d8cf0930f332422181fb03fa003c382881d0d1e00ac4c1c697130636ba13fc1f903ee175c13f891282fb0034024844303f207dc4c38cf1133e344459d8da10bae05f442e86ce933f003c0fd81fd03ee21e438284dd103a119c234802c930f01240fc81f700ae016c6888da10bae05f442e88e512e500960ae8cc90d1e36bc22181fb03fa06cc123819d001a33c4024800f0049260e1238d7092ff13941d8497d806a2f5a415c31d05e504de09b813480eb234c415897d09ca36840fc81fd044635bc13b8cf10096003c03a497d83fa07dc057845900a6012c2348da10a5e33c2453c84b12ad0bc634a8e6885970c6417a820305e5098618c860a846b0ce46ad423384c2088a110c233046a0882119c409031e0b2c096824d050a229c01382f10466462a436c6c910da25ca28dc4e500a6146c227497591a6239c209497380a61b248ab48798096033443c870492df06f42b781528797017c1e5496d825a09348d18226858f0f3c16346418c82147409849539c863e9c2368fac9233110c3824917908e22844c346b180161ac2162c05b0589024e2b6906f0a9a1d6c07e905f0126404c348906701f640ec49f87038d2a41c2049c91720ce024c3469070812703f482f84430eb6153419d8579012614dc4789119129e1d5c3818662922f245c07d903a922f15b4837875b111a3f6c3ad83350ada03f482f82e3001615344a981150ad608944c0823d045e221c44288f7114214e42a082e70b9241cc1c987a487670ecc29b49158b2213d42334903852e11142f684b491f70aa411d48db89b22102156c41f08560ab23b0c6c30cc612a432e4095801602542fc4385870a1d8446d43d58e8a03ec17a812507aa06146e348db8d6622a242ac77119ce1892407c2e918591f5636585db0e51028e051822c8f730894021811b08991e1616c80ec8eff0cdc60f4121830205140904777871a09ca32cc46d0cb229320c6c44b089a147418440e5888a05740a0818d0a52020c07883090b22057421b803f03ce0394184474d880e052a332c66502451cee19b89ba865710ac218832a8e730574090812303620604195837f02951cbe2718d1b10891bf67f682ff21411b9e2af8caa8ac3158465546d5996e04822ddc5bb0241028e051802e8a9317c42a446cf8886013400786868c63110425d824e83e312cc257806103e10fc631883f10e9a1f544c18776880b0ea43d3840505ed0ace8ea82cb083e0aca35fc559089d1aee37592090ddd1a062db8130800b0014623467d85b61aec8d54677890a11322e3c77f026107c632281f084d710a413543918722171c8bb413f827e0032034c52900d119be7e9904904fa3afa336d0470e2241220e3c745038d09ae21583db07be089c13546618baa1ca231ec0130d9209f425d87110cb517fe450911909520b9429c872f0f3117e686d920f02f619522f9c17b0969174626581cc8b7310fc4d28c548b3713ac15285fe8b33147c09845819ef215d47be457f8c96165a2a3cf611eca15d47b145358c96052c2ce451b8972061a28ac3090899140e22087f089ff090c0088614837306e40f843d1a0760bfc837415787a2055c1d743dd81fa157c19e419f8bea48140cf8940810b002c0ae811f010a0f7227ecbd3037e45a2256c33508c3433c8a6813a887b1c443678624886f03dc6c444338aea227445190dd11ee277a216c25904b604b2213c51d084b120422543e78aba0cf21dfc429070e38421dcc5b50b2d0ec62ea878e86ef19b45a286c520b50dd6000821886df3f4c7ef912b1fad0d7608f812105f215344ba433d867a151a1a2c22d03b344b422e4005800a076219ec0050afd0c26002830886630014687430b800a37e2164c0051a7d0b1e002863c843f001410f42c5800a146a14bc00524210a2600283be850b0014142424d800a0a2210ec00523d108160028cb4840700148a740e1800a0382100c005234d07fe002836e839b)) (q (ReplayFast.packedGroup 6 0x1e54692884b101a137404587b68b97002c868852f1ade172c2de892f89f204c241acfef0d223f22247c68f106a123c347892e891f1a3c247854d17ce39448688eb5001e013404a89bf2001123e681868f012a1de48008579091d27462ec849c939b0cd419c8fce937f110c4294901920200c24ddc0fd206d26d60088e5a935b00440098e24887b1b0421e412b8256223a455c42306c11dd602688aa8e2b1aac35487eb0eea1c5461549ab88864112487c337121d26962bc83390275267e44e90ca930f175c42c498390d21c2a4bec75f060a21ea487ca6d1775203e19b880e915709f44e8487989722d0a428c123024e03e4428486d848e34522f0c5e10261218617f875e907b1c6483241ab88da091c46681aa901f004441e47d58016053a185c5bd06151df67518ebd07363b32191c35b02a50b2e07d82ca82c70c8c0b1475f84921d660088218868f10fc1a3401b80aa006a30cc619051d1c8e21f88aa8acf159c69c471b888626b2142c05b05090c5e364831681e710fc07944fd80a213f238cc0550fa91bb600788788dd713a443646618d961982068c4f701a11ace09489b482e7110c0b94175887e05d21e6d137044d06a61e681a8880310fc20046ad80aa2c3a1eac56d07a919e621f8a20861b03dc186419581f2065216ac31d05a907de07d81f680d70404035440b8ca2102a019c0331b3512462208490892710fc249450f8882143a20ac441082914b607f814c8767383c26c828d01b619f437740398a5a00e45c8413588860eca01fcb3b001a00fc02d8cb88187002c06480c3026a261c6524617a1ba185c22d4135801604d46534617a1ae46c409c8029045d17ee07d8f008b8709f451b45bb84fa3c6a2c1c5b50b7516062c1813084e3149440c41a984e2185c0d442cd859a0aba2a3c5470b02409c2bb90308b0315e42be901e8a4f0cdc19d85808a433e9c2ba8faa871730343f24327888623cc68042d78bde04c2147c7bb0e7e0c9c2e182d7051e1ab4290428f864e170c5be83d70f761cfc1c582d7025a149c35687230ce619ac33c87870fb21d7c3f683d70652204c1478ccd0bf5190e3248b068c831e9432187a082e3147432081710fd9170e2e187bb0e7e1acc40c43f9901e30b41fc835e8bcf0fec01345c38f76170c6ac88188b871eec37585c316fa0c9c1eb8329121d170e19384230f761cfc3be86eb16fa135426881310fae1e843f685ef0b85171e16b87228b870c7459c45278f760b5c0cb812d0f4a1e843ed87d90bce149c33c87190f0d149e2e3872289e7110c430432796fa0c7419384f318d61eec37685270e7e1c6c30d81310b86206238dc7bb0e7e1fb48ff83ff0eb21f8a279cc6b0f761bb4293873f16fa0e2c334897d0fda1f6c279871b025925f663587bb0dda149c39f85ef0c861e843568c5f0e4524e660281fa808f12245f78c6f04ce011a18bc4e317962f8a188c311062e04b227ec2a509f9240e2f884ae912b13248e9865490eb132486d82b91075216e22084bb0e491fe636087910e221fe241dc44f0896147c18448339c1e13648ad828d01b6113c01c811d0131044602d8111001920b668d81fa80cf099c2448066904315f419d816a903f13d42778309031a07fc227409f8f76112c635809f0dd51d363dd86ec8bfb057401f4587887e1fc20f7c0c303de0312285c4af096601842fe44f38fae1e1c2188722884f090c1228e6287630bfc31c88c90e610d260278728867b13cc23a8466862b130c09842859ade14bc868851f120509fe122883a8473110c31c4209854a0fba0fec4eb0dc9033e22180ce83f710fc31741f9865245446ff82090e8507de18a8aca832b06bc08f417d8b1204de2ac8130826b147c29680c28267161c2c9813081e728842758c12817713c4259409182ba052a012c091004a36a407e8025067a36a2048c0250abe36a2019c0251b52157c0128da9006634d4081833c806707ec0fb844d08d200cc11c8134806700946d4856f102500960fd80911a6a00cc0fb80251b3604d442388d10d7211a40ca409181ee003401980251b36012405d8d4d04fe368402f8d1109d6024205dc049006600946cd8933245e34446d084e5012307f40fb80af22da117203ec6cb076101d607b8bd702ba1a5429a8989089900d611d874d004d00ce0128d9b0aea370c34a80251b3615d46e185771a6a07ec0fe8d71006600d46b3807519920044121802b103a21d440c8dbd04320be417f813680eb00946cd85771a6a15bc4be4035804a366c2bb8d350ade25f401a406987fa087a01ac033089a112c25c80251b3635c42bb8d350ade332401a80690446089c08d8151023a07ec0fc81fd14262a0429482d908a603cc05d8a8480d33324226844b0c4200946cd85771a6a15bc22181fb03f207f40fb806900ea284c5148a2f08da114c6d78a31084e193c2e0813080eb09dc25c8851012224e4678850b1a2100d60128d9b0aea370c2bb8d35088607e40fe832d06aa0d641a48d9305c609dc1428cf1001e142c03e8d11105224cc344804d1a9900ce0128d9b1ae215d46e185771a6a07f42348033065a00d41aa8cc91b2604cc0be80751ace08f441982251142302a019c0251b3615dc69a856f17ae00ca09bc10f1b2501de02d85d0806711a40128d9b1ae215d46e181fb03fa332403b882d103604dc01940779992) (q (ReplayFast.packedGroup 6 0x14fc11e878b08860ffc0b79031205e143481643ff88863d0479f850d1e8505be2218685054a345444189310e1a2bb436b4141889a1704237816f0281001e22180ef04de001c73f8f3f205a3b8c06682471319001e0038443090a1c4438989bc8533129c27a81ff062a118c26384c90d1e113434989930b7e158c2778c270fc6107c1ff829889df110c86290c1219236ec86344638aaa113222fc0fd0a8911063c6844113fd0dee22f8a068087130c221843f008605f61ee904481c3262c7d3404388c611342af89ab089a1884277858100861c742da817d0886038482e853f10320dea277c68f089a110c21f9162826f16d409b445f94221bec4fb40e187ba0382220c78d0df627b21efc6fb0d39081606b85e1095d0386221845f20ca11044d5820509de0382102c4411356035c102844307be3db411e856f095e131c2c090630fa22754164c697201d081631f82050b6a0b2418a8475089512ce169894887bf10fc221904507be110402f85850b2213dc18a84b287bf26ac021845f088216142ca8591062a1a3c5c583df0eaa110c36986d70fa21d923aac4430da63d0c2cf82891dca169c3aa8e808ecb110c86087110512169c2218ee71e8a3a0c3aac785019a265a36bd0c30fa243121efc4430da627a450583df1e7e169c73f82890f0a3b8c066899a8da70b6c3aa43df8dae1b4c4e18a1107be33a43e547558d1e1c7a34ec6ff13a5188e07e800c8bcb1f444cd444187ba1104221843f212a1a3c2208443087e4254231844308821a7485990ad008642bc22f90b5103242c41bd87ab0ee228343e286230bc91a76220843f08861a4c84a45e58c4e112222fc4430882117c2f1c3dd20a114fe29f8a0513ce1a844e0453f8a7e26e434e89bc8a7f1a8c34f89e488bf117c29f8a2f0086035c8db81310c7e163e3248c26897b035c02f83cb09ee092c25e80d10c7e17dc6b7891517ce03d22c0c58f0b01167e8618711217d117e2b584c70a7e1794257845f089914fe29f855b135514fe29f8a2f0086309c4d585f10bc5120e24181308a7f19243b285ad0eca19243aa81030a7e167c2db844c8eab110421f90430c9215242da8599862a156448185990895178e21f8441208516b68db859681eb07bc07a8ca50846321a18ac4c7062905de2e481768ab7178c2ad458992aa1ed2021ca27236e1104221843f0ade28a451684d509a204c42c78a210b1216447c48a2f2162118c22184410d2e40ac19d868f215a1dc42d68755047a091c0aa80431cf128be40c8463144d28b62278a27236e112c23a817d144e28a4515c44108864142514c0c10992035c16484af08be1952513c3dd135710fc4d546478c7e191c25740bb80be02ea35fc6bf0261229e268848308951d5609c88a70ea928962348e0e944342cc2c490988c37092c30d83ca922b13dc48a84c31442119a511c3e9176e16e2510c585026106d609881b50b16152a281c6c50a05287e33c84eb1a35287638786ee943711ec5f3811b170128564288226942711ec40c4a0f910e373a4fec54d122d27be1da83cf85ee0f3c17949e384fa3b0a4f0d0650f5641824efd05f0d8641922f0c5e90bc1275619d8c9318da1d5a4e6c2470d512696119812c92a33a342dd8efe91f740e472d8dcf201114de29b905e84a70944129812c8b37012c066859a90c703ec87248478d722edc15048358aea24423dbc0511d1510f63e8843c8ef323c435189508ec71b2c341475d870e221a359c75f05070a0c5c646b182ba1ac228bc56f22bd0e1e22080530c1d02d602984e5068d01fe0ae85fd00860b6405a826d08420e1c03f811e8623044c19d910b10c90b3e18881b2816f010c01e80b7059e145a2fdc6cb1d810f5618e83d48be715d40fd88f71351096612c88fa89bf15d43ca449b854a2644247d1671a3d0ab615691d485a30dc416840ab837a0242047c08f1881029e02c91e0814b10fc05284610276443c42380a90d0d029621f80a511aa117405580a710c5029640682c1014a433a242ce4f1e0a1c4475980ef001e03344cb8852868313ac01b41b395960bcc1a0812c82e7138c01b40c983ee04b4187834305e5022e00580d9011614bc2658d6f0b9617ca045c08b0eba23b424780c91fde3abc41a849b145a1a342448ff11c96003c0b940c98192153422784c7011611a400580d90eba23b40d9868d0d22121409887630d72234445088470aee002c39e85c9096e13e426f8b2b163e0cec43285fa89bf273449e41b38eba23b40058c570ef215dc39e87951096229449e833506722f147e540c9811611a43ae88ed091e03240d380f711661eda064cfef1d5e126c3468489009a1acc725800f0269022e3ae88ed091e113432a854d011603240d98fef106a1a347f8818d093506ce0d980f703fa1eda0d9c57509d634920c6c1bf036503267818f071e121a344ea8f0a811711342a6808b13be137c346875d089a15344f080c909f20632064c00b096e172429c88f12362435c867829b01923f7c3b181bd1349278619a833701ee1eda26fc00b01b21d74476848f1fde1de41848577066a13e426f84b70bda40124efc75d089a153432a848f106a277c7e590010d2a275480149df889a153432a868d0d223f347e789d58d821802045c08b01f63fa43488fc68f6f3d743468f5881171d742478c570d1a28b458f800b0aea) (ReplayFast.packedGroup 6 0x14ca104c00704111fe60038bb28eeb001c3ba47f7800e26823f9c00712f904ae003812a8c6f001c31b47f1800e26ca3f6c0070ff10ec600383b08e6f001c39b4761800e1d82376c0070dd91fae00388548fc7001c44547dd800e285a1d0c0070741000e00380028f97001c47a4495800e12523e2c00715e91ef600388068f6b001c44f47b3800e27723ccc00716011e4600387f28f1b001c42f4787800e20da3bdc00710a51d9600388108ec7001c4044755800e202a3a8c00710050e660038398849f001c1274745800e1fda39fc0070f210fbe00383ee8e5b001c6704307800e0c1a392c0070e590f0600383c087d7001c1f5471f800e1c920c5c00703151bd600386f4860b001c1824705800e1c12345c0070d151a2600386888d0f001c3434683800e1a0a331c0070cc518e600386388c67001c319462f800e18ba312c0070c49183e003860e8013001c004413382662f5a2dbc0070fe116c62a6849c8aff15dc67f4567800e1a0c43e8b6b22a61d7c2f382f9065a0bbc1c985b10f310c76234881885b303ec876809117ae01fc2db857e80ff0b6403f41638cc22f24273413f8ada04fc16a831d01f6159c0b187868d3b1a745f7471389722102325c819091204fa03fc09117ae192c03f46d78aea2eb44788cfe8da7091c2774681800e189486b86808bd7001c2f546bf800e1a0c43e82430022179c69682188d3f2dc40fd469d8a9a139a342c0070ec620347218681848632547d243c7800e0f1a32bc4691271194617c827e8c8b3bec8728ea48c5714c414786190a9a0e4c32b4629848a13ba2f4c243066e13ba2f3c24309dd17962b6828e8bc3153448b88d08a27144c11345c188da16e22dfc32922a220648bc85128b6b15d4511459f81ee45e2167d1a1059d165647786788b231534300403b8652454440c803b0a251616003824f0f5612e46474581865215b43bd81f88247057488a80f70ada113c4a3812307b2021a2abc4891031152e00382430d0613bc43e832d1a521d7a072c5a717ce039488a4545a2e2315229fc47b09e114f604185fc8823319c208452b8aea11b48b88b8c8a2715b4428844e88232c345db8c5487a71eb4179439189d60a941a24269800e275c2e1413f81f60b54415831d082215b4091812507a6113c1c88087027d039e07382690079143627a815d139113d62ba8bcf165223c423490d70f662ef216cc5fd05b22ef2278c5fd177a13c416cc2d9070209b2278c00d17ae02442c8807e89df001c444402980220bfc19c857d17ea08d4309889d0052144a1f9c00707e5121e12a8d410bce08ea242c54d16b5120e003853d046111de008883e8887121c241439da1ca0964216800d025a08ec1c480b68663136c2ae85550662309a043c629010e06ea1bcc39d06f110fe2ba854d02690d2636585d506910ff631f868081a7001c06943df8fd60bfc17e8b0483b3076411741b983720532185c54d0829075e23691891b9d05063f6864d16110466003872512420f02003c141000e28aa050c2770445008e011862b00c2290c43a87ca80470f846e34007828210fc2219045000e092c06b848500460a240774023800e13bc011869705620284225867d1396113c4e380d7095e0c2c1ef4023890a110c0a080a10d2e075c158898f136e008c34783fc8047028400384430562121406b814100b63214868868f08ee0464011899c89df13d400380d7094f0c242274485800e169a1fec3fd08ee033475d82471dc111de72c8e7d048a393a0ebc147088605040508007089e088c06b8225183a0ac42e381d7023626dc4c789cb139e267434f80231cf911be295865488c70e6c17240a182820282220c4f1125d028605089aa87ff017c43a43fd9e1e38d41238f3c81431a5c05043d79e2a0a9480640a1800e110c225847707ae092c050832087af001c8708a2a86f7195438f4321a01e0a9478b420580be140478941ed80b617e20b7c5590bc204c425a86470016152a0a0c55f000e113a050c0d7040a13d435f400787ba001c51540438e860f5c39f40078282010c0b78007088a119a003c16f0282010c1ed80070bd2150a003c0430282132c0b783db08ce11ec061868f0d2e130c26480070141030e1e586450185028638e844320ba03bc1588321014219440f6432188863c5a050c44301421c4482f40a193e226c4050899683db27ec1ef8a0a800f010c0a0816f08ce11ec1ed84c30992110c347871d0d2e131c26587cf07fe19141e5905d000e12dc00580610d2607b422f87a7184e1ef41fe8005075d07b63e7879f06f607b445483210e890dee3e7837b0e7e110427743ff808605040b7846708f6132c1ff80c381862cea1ffc043028205bc1ed87cf0ca617b4233847b0cd2130c264868f0e3a132c077869307fd117e0d691970f950ffe221845f08c60ffc4f8446388c61bec4cb446381420ffc4d8445f9e8a1f447a143ff8886167c37d89eb0ea21d2c4ec8cc113e90f6e0ff846681c3038481943d787b61f2a14cc3d7052905be02189ab02de03f489241418282010c25389ab02df157c22f4141828213d4253851d008605bc25381410086155c22f416f826218842a141418d2e13d418a867105321e2c27b84f50a3a137426584c903fe1a3c4c9814101de11348de85630f8a1a4c3c584430fba0ffc0b78ee11cfa42fc06685e482df)))) (q (q (ReplayFast.packedGroup 6 0xcc61968650849717c48ac4177848a34f2065c0130fe20f2c382882f09d60a9406f8347016208f4065416782ee14e203cc16700f21fc47888e8d00261a343078f1f110e228c19b8c951776090c78e85571c5901e60b387f1012a01e41ce80790d1a1fc400987cb110e092a03cc68d0fe221045f78489097213242a68079066204dc761433180261a3409b9037079e418a09bc4c30c4213242f8813700160cc203cc0791d7a3b2c0c684f51d3501e600987cb05821a2443d88f910522f3c838827d1a7a205403c41678876059c21fc3dd1e2d059e21f843b0fe202540b3839d873a388a0b3c013073a059c0848e6082cf13ac1ce86070a2e398209ec355027904de2f8816722be163c09b443f88761fc404a843f002624561ee8ec288bb0f7482f443f9082132416088d508b910ee3f88095087610fc1ce87f100220b0446a88f310f63a3434685c31e3e3c6c62a888f899226da21fc7f1087e217e0098e22887f0b0434687871cd110ee3f88095087610fc429c0131d1910fe34687f108763c7c21f8bee88771a3421d80131d96122432a84bd8aea03cc763443b85821e1c25e810108763dd225ec2c1097a1e1e47c88d50cb731545db8bce8c371a1482e45b3a06e2dec831445d89d611742b787870e2e04248af44bd8e0a20bc16088d5087613ac34082a508ba02cc196856f037a054c7ba43db8d8209a206fc05101bd07be1c985b2812b025414481ee87970144342865a84970e747348b7b1cb502560f78095018b0f2c2f6861b09ee092c25e83da812b031404a8145802600447114095828a07bc34780c50fe2196c213869311e614cc43d888705f2085c117832d0d0a38b478f89510efe02541798f108cb7398c1ce8f18818b07bc11481690cb6017c12584f70c360f2c2f680c48cb707bc2d3816d0972214c122885f1d1a196c78d485f848a1a140098ec70d822222429c7f102da1a3c762906700261dea3f8c04d00a23a322e5c4cb0176172a2f5c6c10d050b3617f85ea83df01dc0f781ff80263afa0f7c1ef00ee0ffc16681fe8e5f202c29c404593120112166c04d1d7d07be03b81ef059a07fc78984c9073a11fe4208e5c88fb04f487642cd809a0144748429f848a23cc299888704bb0be4117832d05e507fe3bd904883df411c3428f1282fb14bc2658d6f02f624120a2c3dd02fa1a3c0a2805f00b641740ff80131d8505163478693051207bc0a2824b20ba07fe3428f1683df004c0088e2917ce11ec40f911508ce097425b4145a0ba05a43428f1709ee186c1e585ed03fe0f2c2f6861b09ee08a40b480c5818a04c423f84bd08cd031627b847d0a52119c14f81ef018a05140f282cd008907fe06b81ff122a03d232dc01304fa1c44360865a8d0b01443c8468180a2120a1e7c3370f790e76008824301bf201c68a408d811a0e747d4813f1f6a1cbc2348bb509cd02361ce8fa90d9204fc1ee89970d020f3c3a486851f7a037c34c808d03163d341c9896b01c11a164de8681873a3ea409f89971f2a26ac7d98fad0d9208a434c868501f61a047218be70a9a139c7da468584521a643648fb50baa062c1c985b30d0a139c2a68be68b67091442f82f6879f26cc7dd86971f450b3e25c871e827f3ea409f82cf1f4e0e744d08f9f0d2a3eca1cec3dd1f5504fe7ca82cf1f5204fc4d8888f101a21144698fa7137219ec5f18e43065a15bc5eb85b2859f1a5c7cf8f950d263ea409f89b1111e20341228fa5192a3eca09fc0fb027d06ce2348e08827f3ea4364813f03661a547cf41b39f52265c1ee89cb1f5a1a6416791a10c4a43747d38fab1f66148442987f1106a26e40d9832d1dee390c1e7839c859f265c4e586991f520f7416788538c4a43747d38fab1f66148441a8be110a63bdc4a98f4b06a209624e5c13f1379272626c809e827f03ec09f49c78d92214a4e1c2290d3104fe7ca813f04520f744cb8fa90d9226c42a58fa71c863eac429872f1e9611a44e0c07f001904fe07d8fa90d923e544d889970c72189435f88c721ae04fc12286931382324c7d949c1848a1a4c1148fb31e963ec47218c7f08d213c209fc693132e04fa4dec6971f3d26e6236872e936f11a422549b38d2a1a4c7d041b5820606d24d8c9971f5926ae3498fa693431b244cd499d848632524cdc5751205265e3468fb31f521a3c1ee89970d92148448149978d1e3e9a4c9c04f1d45204e590800c81ab09f406a469f8aea0f22338c33907e514962bb869e861b183c33c41b78abe204c8ac856f0b920c5a0b0c8190ada03dc0068123089e1494245867102c20c3436a81b7010d06462ba8190931f328c0fd408d811a13ca4c6cc1503f5262e469867892fb00442db4283850629324a4c0130b6d24be88c866290b3175442c43f58baa0fd248bc607243e1292481c88b17c5240602985b68fe33eb43f88fb0901320240fd45b1897216c422748f589c601f2477c4390b924562454c0490b6d16ce7d287b11e950f7e2b683d5057b13642274031848a0044236875f0062273435585b3057a0f7a44fc86110fa1a0a445d0dd0c49222615280d290bf0cb427744a5894a2156881868890a7138c067485188b620fe2348072906f12245de480588d220123acc2430eb1204688c8beb15a9202e88c86869013014c3ff48078c1e221a401c2f9021d001e0038900887b001c21e4533800e) (q (ReplayFast.packedGroup 6 0x124430d462b865a25ba2a1d0350a861a3441d45438c5618643dd9059072629ac3a0449180a2150c3e988e900a21ef427280b50bae2e5c234849f097212442a684468f7b1a343e988d520b21e1e2758c9e8c371ef430d8f168b5f183c2d7461b8f7a039c30d45af910e1e1a073c68f208903260ae85af01ce03223dec079102a1ef478a80790cbe01542db47958b4e1e545f347bd8f7a20a403c88151e2921be3478f12909712e4287481580f2205402885428f0f09143c346858d0a414a414c4d9105120563478814907740d482c85ab20ad20a6185844e902b014400488e9086a410a3dec07902d2018c0064543801223a421a85428f2b153443c4787845e34b429945e1a17242f42e7c2451929150e3c890528a3b4204854899d1ced064e25d819289bf1b242db44738d9222220c9c6c50a1d04de02a80511475021e2f8800b220a12dc09b84c70a86064c2264079849601e40438fd687b7003c39143a9801e03342368247054f0a9c34540bb8d1a417203cc35d00f2021c1258faa810f021c26580bb02fa021a0bdc17b0a5d037e3b7876c819711cc46c886e810f021c06f83a919ae032c1ed884f09ba3f4426f88ed0a2f15dc19a86f30bc21b92065c0df0196037c1ed884f148613742648fd30d1e1ef21edc08701be3e521d4c3d91f29037e1ae80de862b0fcc10984ee81bf021c751808701be017c88a851d07520f6c18a8fa51e96145c7d6431580be2fbc42086210aca110418a85538bda12da1edc0df00be21d40438faf07b6390a28ec65101bd14362e185770aa50ea606f8087018a3e9a148c48902ba2104261803e81bf037c14883a9148613241ec80611d7a3a34763850d1d8a145c4958e9a8a1b1a3476584f58aea03ca256c3350aee25a21d4c0871d460a4606f801307520a445218061099212b402589511e3613d478c874f066a24ac77544f58d1a3c7c2a88678895b213c26e801308a2021c3038cbb0aea15dc2348a43098e1324427851d00c217dc40988190b9e309a253c5c31cd10ea606f808705220f641d4804b1e210f6603088be8753213c26e80130c0e15dc4bd922e8523037c00980871dee012c00488f911aa021c77b865b1f661a3414840df81be0d7603091d08623018488a40df810e3e9c0438ef71d46004c02580df1ded0a463c88fac81bf1e4464c4087852214c406f808700f2017c26f83350aee1e54425880d114a04ec867893d037a0a6c4a29140852314c42538086819703147e9408782fa0ea41488001095a037c03c80870d1a032c755800f1c8e0c447a983350aee05aa188c00b045201fc23480ab89d60a944ae8871065a02aa065c4ad01be01e42fc80cb0d1a44547ad83cb1eb1021e14884ad01be01e40b487871d563f7c0078e47010e3d4c1888bb70319021e19b85750016057427a850d06ba15341ec8087089d1e1e06584dfa22a3d4a148c4ad01be01e426f84cb1ade241426e85c91dfe01441cc829089bf12b403c8eff00f220543c3868d1fb20a9426f478780f23f7c1608786895b037c0be84ac8f7b3f6477f82091fb512b63de807910523aac77f8fd3001e0a940df849b1c8e12b426e847b189d20a603c82291d563d4c7e9800f0d1e03dc29f8e46902b01340288e888f7b01e477f8fd31d561ef419b86931fbd037e03c80df1fa11fee0fd855191ee234c2ba85508dbf3aac0078e4681bf194406f44a7818a129a06fc17d01bd0ea603c8efe81bf01e47eb80791dfe0ea406f80791fb213ac15281d71c8e0f2c7ed84c9114e195422784690a9a0c244ae88b30c8e0cb45eb8f5289bf13ac4798347126a11a457686551fb50ea603c8fd701be1fc403c8eff00f23aac3468fdf0aea1e1c2758d25058215340078bef1c8d037e03c8fd7075201e42538fd10fe201e477f80fb00f208a47558fd901be003c723847b17ce13c4349854d1ea606347ef40df81be26fc1238fdb02da391a253c0791fa50ea603c868f1fa50d9e778888d1e8102ee6b780bb09f2129a03cc079099635bc48285ed10750a461a388f908d20a421a7c34f0752247a0bac68d207d0546264920f21b6172426e86de812b06f40a8407980f202540ba84df00be3b0c2f8920f1d8e262c1b344df82ea01e404a881500be3af426f8ec5048a21d488a8ec71d360cd436084ee89bf1a3476584df0ff60cdc45282431776388c2ab8ec88ecb1afc711443ba41e436c2e484dd225505d603c817510520134009843b04961d92414c09500f205d4328868d00be1144114887507ba4454149905f206e418c7b683630b3a278c19b857d17a91d9602f887520be278c3b2417580f2205404a882902e91e6e197803082eb004c02688f310f6017c59d83ff222a1e6c1228d3d207605d47b8479ba07205d43cd495384fa1d42414c013009a017c16084df0d1a40fc0ba8b751675205632880788fbf1a34831465180be44e22bdc68d1cd1145e2bb857b0f610f3e46988f70cb50d9e2f89105026e0d9a065c577037e1f7a03cc079079e032c3f88f111d1a3c6400982450c1e14cc43d82ff1a7a3c742f28f1a8877092c82e43cf80f2032c1e743ef8c1e21ea1e7c7f11d1a3c641e7824b1e2d0f3e122801311e60a7c43d800b1a7a17e478d439d84963b0a065c07901960e721e5c4eb04110e767628245012a13ac15283ef1a2a3b1c44391810ca9032e03c80cb0129) (ReplayFast.packedGroup 6 0x2ac34d8245045e221c4698011002605ac4a0920506fe067c1d6819d1d86388c50d8ebf09ca20d43798ecb00d63a6a0b5c19d1d8102ae03c807f027e02240cf816b240a0cb41d68013091e41440558344891f067476c44838bde29ba1b3c48f206902262418f1106ce02242419039054a1d746a3448386ce022403c807f027e4814196894105f209fc78c807f00f204fc902832d00a6120a247c0530a0640ea1b3c08906ce04ac7884367811205ac03c807f027e067c1b38f1702d601e403f813f075a177427180cf0c4a3bac86e806b17c615d478f4367811205ac43742c3911620d20b5c07f00f204fc902832d0d921fdc11840a58aee0292055c16b0aee15d47b5806b20b1022603c8f1500f201fc09f9035240a0cb46a9848280ff01fc07e808900fe01e405582c306ce118478b447d8bae005a1b3c49f00aa0d9c57785d7110511862eb8055002f138c00b43678b9a123a161c07f01121184008847d05863cbc79e8aef1c6a03dc5098366858711f42308011002601e403f808901560b0c28882450a7a0cd436484ee8a7b2c4c03f45119e623a5471b85a70f2a13643e342c3858613c42eb86c909e61a4c07d8f2889e303ec791447d80f201fc04480ab08fa127e2e6849e88fb01e403f8089015611f4247c8c3118a091427482a5091e345223ec07900fe02242e680aa88c301e403f8089061602aa161ceeb02023c42055c2c301563cd479b8b33048a03dc77783350aee13c2161c53d00221a141618f2d1e6e38cc07b8a131dde223479c42c380220b0c85690951cf203dc5098f89111a42c2161c2a50022004c23e8335037e264424d8461110e21fc44285791092231c450920b09da432c161821301a61b0437b86a70a2242da23ecc5d12b6091406986c116e603dc74e847d1c7d1a165998c2f12e225e412281bf0d0a30c43f08c928d0b03ec349907a8a7b1a1478a408980fe03f4044430b80aa137a044c07f00f20224185853d1e2e175c02a8883862e15dc589482980aa1f3600486f591d20c6e271831a8a7b3c54185c0ab0b9a0c2c24fc7cd12c90c2e2e684e5118a06fc29e87de815702ac275849b12c102ae4b8897909d602aa044c079068a0224414830b0d1e00447978e31085e3c8a185c30b04861a3c02a860f110e3c8c64a868d1e650c2e3478f2f061638c2044c079068a0224347805500221c1440e800911d20c144438243208a175c20a854d089a113c23484b90146127a044c82900f20d1434786f50026220c2e680891ce9220e736907d1d9e21045f788db097215344ed907e8deb1a3c37a48798ade244a37ad0450dea1052438c4e90d92480a185c30b17dd20a607d807e904311a43f5481789c61b2448b407f87ba01fa195c32b2069205681f8c931ecd1f36274849a8b9f42642e790968dfb414c7b5888d1426415a358cf6b09da415a2d8cb7b20b114f62be833b221d0cae2d7905284db09b444c40bb88560cac708407f80fe02ec78b44fd8aea1c2c48944f1911a085418e8f38885f1a3c34687cc817701fc05d800100f210ba248c94322e6324a217cf150bae17741c2c5b10e510b5616a882b070a2062044c0790d1e2104244868d212a3b4c26c88192146427c37e83370d8a0fca041c6c9030d01fe04180bb0022398403c80bb010601fc828842f09ca004c0008ec3054a126c7b6800d01120e4482e442f810601fc1aac229208a1a3c23d8a1320ba13c41a7d061111a3db203fc0830176004473080bb010601fc03c82290562114415b849120a213940b49063206e04f41a78355054a07ac217449180f24144272800109224174152882101123db2248c6c909ca210425c84a1102a238203fc0790176020c0088e6102d24144114807f0922414436482a509d23db468f9165105e220c4708d47240612e4420905c8923003403183910a7e41f409e90a280ff1b240b4807f09d213f47b6407f845200340918063072201fc29f8469213a428412287ea8107173404140c989d6126a055c2a51a3e45b4379408380f202ec24880c90022004c00082291cbe3b04275849b1ed6003405584690bfa01fc041884087232104244853c819301e405d849101920e4209ec06b027a00321c8c011206a416472f86b10722091434690528d6315bc2bb8f6b0d620032064c01100f2397c03c80130aea3b043a4845100f208a481a882102d63dac19680c905b11f362eb801310822fbc25c854d168614e4362870b1daa236c853470b91f2229447890d7192a084c63e461d8f4218743e646f58a9a2fbc72e4491892202ea375c47b001a383c031468180f20d1230dc4b917d9124624885cd8bae10d415284e90d92238447386eb10d21bd4385449180f20d14248838f20a6091444445119db2425c23e8e7a8923004400990431cbe3b0423ec47b1c1d0d1634790428177124478b80bb0d02186c03c849120a22d743a4878b206e02d41e485a50e0a20bc160893709ca1b2440b8909054a0d121aacf6d054a01ac1aa810f05f234ec23e8e6081771a0403c849116ba16bc05d43c592ea18ba1a2c0b30e1a14442e683c4811309146a381d7068a221c730856f0112341421b46818c3601e4248905116ba1a0240ac2a509ca437486b8869122238041184681858224dc1e484e520c61b241528e010d01124630d849100f23c543dec0550e831b24249449180f2))) (q (ReplayFast.packedGroup 6 0x1fc05280130022439406581d4814b02946a984de814b022400d80792086003402485030a21022603f829f0026090414f80130002022403f8079014a0d1403f807905fa2714195c47d027d029617e89c5027e175c36484f30d26029214fc089003601fc03c832b207240d414f9033082a013c12044158aee138c303429f848a04a4872829f1d790d562878bc908290cae044801b00fe0cac10a8355085f43947624355842a006c1aa904700fe01e4217804f121a1a1a1aac215003601fc03c90e51d8a0d54217d1f3027d0d5602785d714323392198c355027d0a7e027860f110e1a4c40a421580f216bc02a83308113022414f821500fe01e47b390e51d7a004c185c30b0af5085603f80790b4a10bc00080130322085400b45a5803601fc03c85a48b6715d44c745a59ede43947628013009e1f342bd429f80f240d411f807f00f23dac17e857b0026013414f457b926604fa217c0790662015414f4331827e250419892048113006c03f82290112004c008842f21ca064429f8e22885f0224009807f068b09044318ebe8113022403c903500fe439475e804f11e62112044c32b003601fc21790e5068a3dbc0448e9a868b0d1400d82290a7e398c36486be885f006c8238345801a01242d7432b803601e40068049065508fe00d807920a508562e485d7027e0eb433f4089809e16ba00dc01b011210bc10a8013122a138c11f401b811210bc10a801b00f21474000847c811310bc10a801b01121ef44334089885e0d1410a801b08fe256402a8088885f006c03c851d003603f42174573871e16da217c215068a039c347842f0a310d1600d8345137603ec00d455789c621ac2a1c92108b1146620a854d089e1b244254345842a006c1a2851911760c5e2bb85d700aa0c5a28cc8c100350d1600d868f140108561a280791866146410a80790d1e1d2416f9043086620ea1a2c3450035085600d8215068b01e448342158aae01e400d8519042a0d1228ec0f9027d085607b82148a33006c24bc07912ed1256364890288ff125424b42159cbe3dac12183350aee185c10a889d08d22064358401b80fe47cc00d419980ba17bc0f08198803711fc00d807f07ba13fe00984fda1ca3b0a23fc3dd08fd123e0268ec088ff01e409f801b08fe414402a860f0d9207ea23fc079027e0c2c34041758f3e190c3d2401b80f204fc03f801b02ea004c23f848f09fa1a34052448f8d1e10be008842f1cb911fe0ba845d802601e417e807e82eb006c03c813f02ea117402a808900aa1054479854d110e228c5f7868f19360b7c3a485ab0a39117603c813f02ea015403c841500121534474828f0bae01541c78373987a128a0bac01b00f204fc03f868102ea0d5602682fc82eb0c9c47988a305be14c42a1838e82af18640ab874c803701e409f807f02ea004c00d8241a1ca3af200dc01300360bf20c8d0e51d35006e2eb8001002e006a0bac079027e06440ba824103231a3c8218d531232002486e819085fb4394760424180aa006c044c2c10de9006e34786c900361afc044419191f2196c61941758bae01543479033032205d2052d0e51d95022625c847e80ff01e403f813f01f201e403f813f033a022442980a48113029403c807f027e02240ce824085470c7482b424180263b04762824508e5075663b8ebe81973afc7628e23142609144878ec881130294044807900fe04fc06581d50026245424784e5047f004411f83dd1cc108fe000884111b612e4395845c83ab000411f81d51866139412080110af5090602c884117de24ac46d84b90a9a1b943958f7083ab1c2c2ba81d50cb508fe0b584e5047e004c3468eca847f15d464f81d591a608fa0b5c0131d81032e06580a5002205ac04483dd06a9032e1208089014a0044009807900fe04fc38580cb02d71a3c72e40cb97de1a3c2a68c971d7e358c7b440a580f202942ee80b39aa616da052c16b00f201fc09f80cb014a02ca05ac3dd20b902ce0598053079215bc646879120b902ce3739050814b05ac044807f014a075402984e5016a0e1c1e487050b4a221c2b9882f054a351c05941d580f201fc09f808902d6032c05290531ed61e44024892a819701e403f813f011205ac06581d505460f242b78c8d0fbd0a8e03c85e283ab0b7c3a481d5070e0f24443856f191a16ca0eacb7b066e221c44287cb11422eec86582f907ba3b5c2e690b081971a6c15180a51866014c27280b5070e0f2438288870ae215cc41782a5016713fc86780b301620ccc0ea851901950a8e2ba83cf047f0cdc3c588871146255464a90cf18fa246c3ab823f05460bf43f3839f004a0dca0b5c12b02d50dce45a837284831a3c64d416b811201e403f813f0482012c03c816a8b9b15b46be453da0ae414c4468f6a8a07183c45183371776140a120c3450482410c17f85030a231a4c82c45038c1e221c3a48c950b9e17841228243142639ea24fc3bd050222e41cf448f8a9e4142241cd7d18862002120c60f11461e2c3a8853321960b94120823f06660ef41cf8da1035336945e140ab8d264112053cbbd18c22f5a03dc68b104a002449686c5097609f4370875100f60bfc0d440a5866a0292044c07900fe04fc04480a7033a004c75e40a78112004c03c807f027e02ac1d692051d1a30240538d63090502ae03c807f027e481419680890452) (q (ReplayFast.packedGroup 6 0x1542d491d11f8516a631483351025051e4be801b091a0b7c0a381631d090c5624685a9062a0b2223bc05502710b2624685a908ee0b222d4c04900aa47440464557891a0b7c0a38e6a8a7f153441344a18d9639aa19ec05511e50b2624682df028e1ab20eac3dd1fae0f7416481d5201e123416f81471cc20cf4761804f08ef004426f433d87ba358c7b6847705f20bfc2e6906085930f747eb848d011a0f74364848d05be051c730805512f9075611482c88107174c761406d867a40d4041847b089a153419e806d09421b244bd889103a9020e006804908f6112c25c833d0a7e47cc0418f108a7f0cf40368fa48a7b014c0278e8e8a231a5c80444a187ba40dc19ec06d028e3ea407c806d028e144425085e31f5247cc23d844d0a9a1a4c34b905907ae2cb419e4511828e3f54250868f08f601b40a38fa9045203e440c89c10a7913ee19c85790d0e27f409a44a1828e16a20b8c0530105051e0b880e502e2128403684fb0a222b2423d844b09721a4c0a38eeb1eea2dec8b58870828f11ec22584b9089a1534349833505c6023c0a3823d045e221c47388f710e2325c78f451188f611342a686931f662c8c7a544fb82e212841ee86c9069f1e647b64171869e01b404686c908f611342d3854d097205d40b84315862a16da1a7c06d011a1284114868f09f61284347847b07ba206482e834f1fad128603682c9094226f20b8c171030d13ee07f853e89431a5c564847b089a169c2a686c9097218bc1f488e70ade119c26e8b1709410636194855682eb01248e8417198a20fa2036c06d206a1ce4036872d02ea1a4c23d818d169e41641c7801b114e112c2268fd50a9a05c4347905320ae24fc19ec0e51ed5063623d844d0a9a0fa42b78467067a13ec18441758d261ce423d872d00da05a40ba844d0a9a14441c785dd0dd606344b0417580da1ce4341880d0b623c520b8c6210ac605c43dd829708ce18fc0ba4003800631cc3f1473980da16a2396c5e300db08fc1ee903708f61a4c1ee844b097220f41ee86970d92403c22584b900aa0f743318729030e22842ef85c920c6137448d833708ce15bc036408389d2020a385c6c520751bf64528c648def15ec19b90628deb456c031426d817609b41df889885930f7416446e19ff23fd47f2877f1c991ac60278eb688632c7434342af88620aba356c6971ca51a162fd8ecc8d03091c06944e189c23f5233fcf731ede3d4c44f8e3c8c87097c1114619809e3b3230bc6c9169d181600787ca8beb012c75145e180963ada2edc00f0ab5166600785988b9f021c8af406d872601b22d7c2a50d8e034a2d4c697201916962e98eb68b3301441cd87b28b2b0e6c17288a10cc516363b186828b030cdc2bdc4ef18e60fca17dc8e705f50c5619b83148ac33f643698e468ab71cb463987c4840f089410382268aaf052409245558976061a0a4c2250292089a287c31f0449140e35f8e2c89ff1b14365900689c31b2c7f04497809e014c746449185760d9222fc3390f19117619c83eb14ae0fca1f8c5550b3105be2aa816e8753012c1d4413d820204f201fc47b007d0f862648d4a86e30dc41f84121801604821dfc38d077d008e1f08022882b00ec2c043f98986113a1bdd1ab06f50d16313845e85ab03ec16a433180aa264a01dc03b1bfd0c2e26486f0812303dc04842fb8d961ab213fc0fb1055006e106801a817f147c05f421586fe0fe203ac35100e9082600587388397176c25241b586721ed20d7c0791fa904ee03c801b1fa9042e27482088197103c2a686e48113175c2bb833b0922244c3bc873c80ff3f5c00dc10b0196004c044801b00fe20c4217410b80f201fc04482150196004c08583dd082a24ec44687b1216221fc2b68819118e24a4147844f08d242bc25c84e082170f740658013042a022403f84fd002200047308965111a1ec483088871426234c47385572089032e1ee82fb00fe01e40d781cb0216114410a801b0195042e13f810b0276156c2d481b50b1a0cf403f427f839601e4821413b839604ec03c8f6a8217042c0e5c07f00f20c2c09d81af00fe064402784de835f04ec04489648277091410a807f00f204a439687b1110a22841a2813b035e0cc42fa81cb0d6106be085813b842a1ec44438849066a09fc17c82450e5a0124446808900f20154027813f08ba32342b7813b037a2d2c0d785611d91117683085cd1d850d160448079120e0854122872d0112248a10ac21501fa0d1407d821587ba0d141ee807f011213fc10a4415a1ca3b5a10ac089003601e4828821520b90d1604490368657133c75e42fd8d7e398217dc08900364172085c08900f24142044c10b011201e4120851c853f2564120c5d700aa1b241c2423f8d921e520eac693207d04e62eb83848217075404480790482004411f8961066a22343d88887110a212447b88a121960bec14f8577054214ec09c860502150a7e0ea808900f2006c12089610252004472f86fd208509060ea808900f208fc1228961066a22343d8827f20ae21fc17c856d10321d0c463880483ab125c04440a58aee20fc2ca408980fe022405281d5000201e4564832a83ab1174044c089014a075423f807f00f2137c0278055027e24cc0c841d5847e02942288089003601fc03c80cb848a0034024805d0e5a14cc7b582ff02c2415a052c0890036) (ReplayFast.packedGroup 6 0x55c049903306e21a54307903f134240d21b8d0330ed21a542da903e8127055c3aa809306e2410c36484770eaa055c04989f306e303841b886950a3a1c3c2f286c920b2415c2198bf48a3b038428e8b770c6618bc88188f70c350dc61c7870f0c6618bc88188f706e2186e308896086e31c3c4ac40938eaa055c34a8093209a0ffc2e590490cde3afc360873f002621cc10d82ff209612642b686f08127055c34a875507fe186c1b886c10b963b1c00985cb20e2024c7638575089a01344b143718d2a002c317852311a62dd41b88bb70c01186e30d80f90545186e005862f0a46234c47b8b21179e2edc1b846118c22175c30d428f851e1eec32082968e1f15dc31783e911a61d32378c57908b90dc62d98dfb1c11055e34a8791206e1e44822879120c62cec82884e30d9203842aa87630f1643947618013009e055c83082ff0c661a0c31c8017030e24c443e88a5119212e410d82770de21bbc3d4870f17760ec463d87070ee60dc20abd0e520a203848f9869102ae41744dc8e608aab1e4459d9045071e439482f90511d86138c2aa47bd89c624723c8c0e1167647cc09f82411676410c59d879115920384230813e8f2b179407047918d2a06dc59d905901c22b2409f90e5091e3b0400981358aea04d45db83528b8f1a4482945b1802223ca220c5ed08810c2e18585c7222511f63608ec685f71b0473242a38d823eba070c69708fa03ec07041b589b22ae2070c0e108fa40dc07b81b481c31a5c23e80fb01c1074602a838481c31d54070847d0c2e16c40e89043206617544f9805507360a8c17f904b0ada113c42284b905f50dce2ea838485470b9467a88a30a9a239c1b941d18b621d54070847d0f22074481a8ba3118107462ec8617073603dc151852503a10a8e4b0873d078e0a8a3c8c0e108fa03e4046474d8a9a2f6422645b1a09e038423e874d165d038623e80fb01c1062e0528fae81c311f43c883ff0d8e0384819903b014a2302070c47d0f221e542d88fa701c217640c587b58d2a41322d8c47d0f220ffc36387950d2a1ed47d785b120e11ed605289590b622dd23c8c0f70f211ece2ba85771d3d1e5607c847c8f23413c7bb83ff0a0e0294839447d8d2e1e44564847d167602345b090e520ca123c8228ec320a2004c0e5c4e303951e4623e8fd68f1b0be430547798892396a23ec69715922cec3aa808d0c2e1a5400690e5009211f42ec8779070a410a3bcc5f311ea416223ec61708fa426c5d0838488fb11f44a48ede891f015424741d18d2a07420ead03703aa414237fc6ff1fcd06d68328695208a418c0da8f6c8ec706dc7f6475d8d9240d23abc6c720811d560db8fd28e9b118482d41d19ed63dd40e88f768e87260c31247398d8e3ed2398c24d0ddd105e3b1841689ef13dc02f80d1051203d2396c4c9013d1bfe0ea8ff28dd701540b140d188f62f9c06b80d08aab013c2aa45a1a41e168486d46b786722192356c00f1d611296027800f0949162602585888d0b003c3bd40df81be1cc232bc04b080118fe02680088b6317641cd890a836b15f40da42dd89d6181a03ac3510d2a057403a8bd70a6a0ee20e0c2770b6106de16e80fd03820b747ea81b700a6013c77f90e51d55162600780cd1b3e1c1216ecfd703823f5436489c71ea60b741e28efe85bb3f5436484e31266023402a81f482af055c14741f58bae1e3a0abc09f02ae111416e9120819715dc06541c18b1207d40e0416f8992384c0b7866b07e107d626490e0838316240e08fd703ea06962ba84c9034915a602d88748883017c22084b68ac724cc0b045538ac615a414b84410aa5120e00784828c4315342a045899fb607041ee8fd70b121b0402f9115014a3d4a2c4c6950c4113d62648ab8838307047e88fc500f2178c27a8fe10d1a3f7c19b83dd1fae15d41e7858889eb01e47f084f5099221d42278cd70a9a157c4e88fd689eb3f6403c8fe11fb60f2c77f805f222a3d4c59d83350eaa23b20e0c4f50d2a13d4228848d05be1a340e044f589ea1a441ee8fc51fbe3f5c03c85e30b6913d607d82df091a11440e0863f1676178c1258fdf1fae3bfc27a857509d613245e38d248ca311a4297463f87ba1a5407d8b3b1fae1884264844f0a9a18047ef46219fae13d67ed8fdf09ea3bfa307c00b10e914ae23485b888b7132460b41c183823f52123c2470a55069632a844f08d215340d2845a8383183c0e046158d863f6a307cfc500f2178e3638fe08b9b3d4c291c62f11ee15dc29180ce814711b4123800f01461162255c4dd068d07067ea81c11fb10dbe2758051068d07067e88fd31f8a12ac0e085cd0ca201e42988f951dfe3f842ec84eb06de450409e8f528b9b173402f80791f2a3f8472385d908da1cf48768f528b9b3bfc0eb8e4689573f147e884ab1fb116c625c824e89573f4c2558105167512ae0308eff079617e47ed41c19faa3f4c0e08fd68583013400782c0838307047e84449801e16da0e0c6230abe45640e084ab0ade195c22445a9848e16ba2abc4eb18b5075e27582a503ad0b06123846d058232ec30a89270dfe2732241c46d06a50b264978998828f1a3c164801b03aa051c36590790d96006c24685570022090c4078c9505f2221c44288f70c1e228402a804f12361adc1c984830d09155e00d8556862b004c1c34147862a0b240ea81470092))))) (q (q (q (ReplayFast.packedGroup 6 0x1b1c20e8f3b1e8a06947a44033805200cc0c5810707cd033e2be82dc80cb1e1c7c74033825601ec0c5803300ca41445a780cf0b6e02760258ec080cb062c032807a810718bc469882301390196032808300960a0476184eb0c5e234c142428180ca1a54025862f11a60a0427582859b8214ba140c7871d95020e2db806580c2019402580830096141c34a819d199a1ebc26e85c922560e8a0cec6c71d990196032887513bd019638290dd0d0e44640a88506806701ec014818b0066019472f85b70c5e234c411809d0b8d033e0b484eb019e23f40ce409d849211b4017809d08b10196014807b031616dc02580650283213c26e80610d2218bc469845908da41742a8861280cb0a14711403380660194348804b1d8227241c7406580661c9c8288e5f0b8e1c1486e87ff124a0df2019c0330096290c42785f70d2a050436084cb1d8d00ce42784dd063a0d1a014c0330052106c0c5807b1e3a3c540328e2d113e1992032c2ff0d9638b47908c8d0ade1a443598f18806701ec019818b0052014c0838816806701ec0c5841b00520194019804b1d82153c0c5403388a21ffc2db80330c2d019620d9056805300a478b807b031600a420d8f1d00ca3c520d4cd631dd5019617f816904521b244e386390c5e0fcc1e3887311a60f9410d8219057e0ef41b68e2d1372137c4cd8be3009e0cfc2b888b1115e0b4444b88b707620a043d5839e80671e2c17f816910f6228c10d82190fde2eec15f83e5077a0db41cf8033035100a61c58065096e0bfc0c581690052014c1c387510a661f8c48088a3057e1b2c36287ef07ca127a014c18b0716358c25b841b00f6397c7b5802918b10e2e25b807b0836062c28e82ff02d211441cd8053070e1d4429987e311460afc1b687ef07ca0ef401989010d9637341c5439b9cbe3b041cd85c68a3b1e2c17f816908a2147434a8ec120a2416402581348a3b014c1c387510a661f8c451894b057e0db43f783bd07ca00cc1cf88b50c5a1f9225bc07b08361a5483090570d3e41d224cc27d049d10fe025895288370d740c5c18b136a062c7d2818b1e22062c0288e5b00f613ac391915c8743424421d908c873711b424c418b831600441d0839b1c590e860c580111c850e6e0c5807b073600440098e231cbe13941d0855f057a23bc73243a19cbe39842eb912b05e10e6e0088013060f05f4711418b83163bdc0c5807b060e10fc4148f14860f062c03d83a1060e38b428e845b1d1a1fc478d84010cf10c1e1d0818b00f63c5c20d8f21060e194478d43078bb20e6c3618811060d106e32882851e361fc43bd43a180f6062c30d84511c5a3c7417f841b1e420e6c1d085530fe1106e20d87f10a660924332441b8be2016c20d92070c0612da332c6911e31186e78b8f1d05fe194430d8f1a8ca3069434a8f1e8c371dd40be8e8c83170f7403d818b011a01442db86c920a2148634a813520b113ee46987ff08b219442fa418b87ba062a1bec46d049231541be418b80f613ec30d8fab0a42012488a88751e960a8c0c5452188a20b7434a85211f6518ae234836e86fb11b4355800708aa0df230dc7fd00a213ac1b7872308d2195433c869120cd184e34a8c3a8c0f0bfc73344fb9c8613ac02886071cc215d417841f389ca07ca03dc07b041505fe42e88a102fd01ee34b8f1307ba1a5c822869709f601ec2e5c8592085128e4cc8bc9094515760088e5c8aa703f48f2451d8aba434227dc17d09f501ee34b807b209d13ee34b8ebf0096004c03d8ba50b6d0b9e2e2848a82ff44641cd85d9135205fc173449984920a9a0bfc62b02fd0a9e02582a688bf1cdc7d542a7819a0a9a1b8c4c9148501ee03d9190859f26fc843407b841601ec34b8f13059e410c4f980fd130e4112167cf1302f6021c75f904500260b3a0bdc00b1ade132c0bd84b4859f1a5482689f30932096e2bc845e80f701ec10542098d5a393205bc04b11bd01ee34b83dd208a01ec28e8ebe80f71a5c032807b209617942b68691209219bc22782cf208d01ee03d9043245e0f748228f130096004c17f84fb1ed202ec104407b801a0f748228f130096004c032878b091a018c0b480b72096179403d9048816f0bfc05b82099cba1fcc1b840b7801a154c348904705fe1c9c0ae82090a9a096c43e88a504322eec11e832d016e08ea12dc94d0d2a1ccc82640bb85fe1c9c009806502ba02ec44c823d04b60864309866510f60cb42a688f7187e2f5a2aac5d31f4d154e7b484fb89f61ed228ed1e52086174c7d389871e2510ce02f903487df39ac2248ecc87471b1c83c439580be188a12cc3dd008b1a5c02240e187de2932049c0130022389a022c09301f6096482280e101261a54348906320ba0e5482884e31372211473088d3008a00dc7b6439587fe0e52022d1a112d6182c1d18044872b024c07d855484b309643c843718d22411a12cc0fb0125056e7b58f7509c61b241ca404586a21a5412c842d025a08ec1c4815b029e079c05c804482e7414c3598e5e82af18bc46988e711ee211c18d8f8e8127024c81b809302ae1d8c822869501c2418c1b890510d9205cc219906105fe1472219c79520bd05ce828867911a605cc4b2437186e2418417f84328a3b19c44b244338c1e172c82f8ec313c61cfc0098d8086e31a4482e800b0c1e172c06c905f0aa6278c167844e8127) (q (ReplayFast.packedGroup 6 0x4061b78faa816f3c5c38b80b7067d038e4dc8f3c819f0afc0679062816f1c5c01483d9016e16da059c0b3078a42ca059c62f11a60d02041c08301021a540598f1f016604042ee85b481671a5408080b3025600a40a2810501c600320a2c281026902ce080838f00521a0c3e9808d020a02ca080c695028a00a422881f10c1e17e403a804902023baa0f8c17d005205141ec81790c5e161c02487f10aa23bf20a2c69500520f640be8145050a16dc09a80dc82e73ddc3618f7081071a54040808302e63c7c095c12b20b105ce0b985dd0d2207c20b9c6910aea02a42ba80290c2e0f2416e817300a20be44a0808c83e338b42e08f18815326341b64083810202a478f8691010607b4142804b1d9504064478454810703742db906b010639a206ec6c120e102a606e869101021144014810109920c1430782111dd60d440ff802906a207b426491a112d60bcc0f8879d01523662108c0e30b4104060bc868310fa04041088212820300a408091e512a21e3410d42139de6170471542119152148a06ec0dd010107fe3058369088e0fe4866848a81c7012409a40dd80520f6403b8145026902a625780dd23361bba040c0a90d2e1a548228029073e157404081ff1e26185c07d80750ba60234071862f06fa239c47b853b086a2f7a040c029073e157400982df03fe02042ee84f11e663cb403a85d30c8a175c2798eec810300a40ff839f0aba0adc07d8075001a174c0fb91a10b3a02340f5842d06fa06fc0138579130e4262013cb41171e08441098b4916be0204187802711ba2d5a1cfc4c503fd0e6e2508e5e815302a41c5c6971e2507c60be802909921aec2379135095e19540f891cd07fa2132070c39305dd02a6348869501521a5c07090450b96413a054c69701c241345d2904f07162e94054438b83da16dc0258ebe8153189443485b70cda411c82487d10e0e02a421e43878c2e0afc2db40e181c21a5c095904286fb261c7c040e18d22038401483d90d2e16347d340e181c21a5c823430b8d82419a070c0e10e5a0df2182d11308de0c2a070c02901c20df41ec816d0992183c8228fa720961a5422591a100ea41343c08f690b3a07ac3b881bf0af22e72070c02907b20df434b81ed09921a5472e904b028a4134124830501c21dc44928277143a1a9a1bec6c122f502ee0078eac814b13fc7fd86c31fed01ee30a8fe0805301ec0db83dd017600a403d80a50ba63c5c246808d0bae0df434a865f0b663c7a1bec4d90d2a23fc78f40a58052214c05240bb8052029405d885280530f74014433f878a4142014c33f005201ec1be84d90d2a04dc82c88ff20a10df634a838f078a0e3c1b6c62f11a641643c39050867f00a4052801300f61a5419f83678d923b0219fc3c51dae0c7631789750b6a3b72014c3dd0d2a00a2168cec31d9a3b242608ea2805300a4052807b02fa004c168835d061b3b0c7658ecd0be63a8a168c013033905ee76386c31d9900a634a80a5002601ec014830d0c1e05ec168430da3ca0b44264844f0a9a3b0c3008eca85a33b0c25e8eca805300a4052801300f60b44307817b08f90b4600991e508fa229c264844f0a9a0c242f684af0c9e191c21b81fd9d8607f474d42cf8aee15d47c742bf80a6414205bc0511f55029605b80a51e21059e2ac85f10b9e163c1f840b7814a01ec05b8167034a1d740d9c3c52069059e052836706ba02da0b0c70b206902de1ee80b6828300241a388f902cd02de03d80b7026f1b241e240b7814a01ec05b8281206a0a1481b40b7814a01ec09b87690c5e1ff405b4137a106023402882ce814b0f7405240b789d613ea052c0b71e2e01ec05280b7026e11fc364862521ba18cc8818eeb09c6358c24b886b0d2a12e478f81b3089504de2468461011902de03d8141014b02dc052835d1e2902de05280b7017705f478a40b7814a3c5c05280290d2201ec22880b7011a3a4c09b82bf1dde03dc0b080bb1e710afe3718bb708a902de05b85f9009201ec32a846908aa13243078ab900523a3478e80bb1dd502de03d80b704eb1fc477b40b7861a3c6a052c0a50ba6029403d80b703da383c315808c816f029403d80b702fa414205bc0b7011a01442b940b78996112c22784690a9a02dc0288a1f1f5d02de00488f90a7217242558274814b01ec05b80a5034a41440ba81a50a410296052905106ba02da052c0b700f60d742b98049009624ac76d8e9d0d82029205bc07b0d2202dc14087ff12960afc168808d215a0dbc2348819089a42c42a682ff0e661a5485942d18502195423484eb068d0afe03d80b705021484142c00911f2235432a84c908d20a1422740b7857e02dc38b85b6857f01ec0a2800911aa17ac3c38702850b153429c85c91bd612ba140c04900a217e4046418b93c6417a0a2c7f10be900a6014818b0ba605120d2c0610bf100a60148f1102560f7434a807b031600a40d28281206a114403084c90572436c26e850508de1bbc13b86910cb20e82140ce6f00c239c4737843b1ce506a682086c320750696014807b1cb61da42db808322b905063648808820f12343ae805320823af42ea80cd1b4d00ce27184a480530f7403d818b006600a436485b71e2e125c23f81a880530f74019807b00521a54083862f11a623dc78b865b1e3d00a60c58033005201ec2f28f1b1c5a3c543608140820f) (ReplayFast.packedGroup 6 0x44647e9857f1ea5034600c814500eb0344144807502850516366807b00321a3c3498663223218cc881862521ae2b247ca8a5102b6439407d806d028a1844370415b8d9a01ec2478fd50e5212ec75541439592017c88a815a805b08440a181f1013600643668195005a00ec0d581c10d8607b40d441c180761894341866321ba44640e0879903da1bf483190751eea22b41888fb283db41e4827841120c9070681b903f0cb640ca0d5c6cd06ee070410581ec805b026c00c8143042207c40ca82290502082401680a300b614bc2e990d116321594245402d8d9a1b0c0d4802d209d028e31286830c5e437440e90d704fe091c0fb80a3082206ac73040a39cd2028c7654247a06e40fc72d903d048e40ca104c229013600640a18281042207c43668377041207020cac6cd045203ec18c8195044a09d48f2825f0632089c07d814909660a5408f8dad083e057424842758632089411e80fb000a1b341bb81c1078a07fc822904b0baa03820f8c09b00321b3428381f108f61ee411e888883e308a4366809b0032050c148850704220a04312868321ae099413a86fd03e241d2148c0fb0632065411382250b4e489c25982f4850345446ff80b305a61dda104c05304521b3404d80190286065410886250d06435c13a827f04120dcc831877f1cc10826104903684ff41ac37e903884eb41e4820906d0efe39aa0cac0fb0632089c112820705a60e041c6842108520a541778195076908460a1809b00321a4c1088229082a09d41e581f1209509d60f8906884cb08a415288fa84b3414c1e59042846f08c4225844f0ad6110a118c4c7098608ae2218514842746f43c44211a09e0f2c836420b80a60f141b9904483db1b140f64209a07a175401280530d8a026c00c8e5b1b2e40e434086d3053a18e4330876111921b6418185848287026c00c868d0d9a07ac0a1906503e241820a1c6cd03d6082404d868f0382011c0a1820b20ea412c7338575082240f407d80771d92003c36d922f1f61082e36681eb0d1e08240e081f10287026c02386cd00f208a483c8e6b209e15d4208904116220c644d78077044e08f47668149055a12cc3c280cd0832047c177832d0706050c0ec88dd14a90706366837720b2416c821905120ae15d42088939206a11a418c844b0382089a104c68f0d8a08241e2904484131a3c0ff85d500a61b141c240e189de1d8419680e083ff1b1483c90650586413a0fec04b001e0c9a0fbce5d0c0a3afa0f8c7250b5e238c11e822504460be413b8584811f014c4bf402d86ee277c73580771d9a012c15a800f00064374343855b223205cc0168baa808f2104384808f008d07b61e2904e83d715b440c8dff15720ca435e83450e8d07560278236835f0f740ea415b81ae13da05dc9ad0175055e05f8274828f003c153414587ba1bfa09fc6b1201900fe06b803e825701e410f410187ee00a2061c20d028d02fe02885f481670ca428940a981ee251a04ac3970051022e12c802880f309942874027841a009a022c045005101d627c80c280cb16f405f40199dfe02a403a81b71fa6022c0328079020201b404a8ab909720a9405984e910e204ac470882f21ae02c468a80191c8d02ce40c847900da02ca095c079157212e404a885510e1040603c872104fe0eb4196813f02023f52059c2a5103211a47268ff510da215c4438ff7036a02ca080c23122d610d2045c06501162ae440c8a1308d211e47ea8e471fb2132415288571fb5022e2f18fe10baa04aa032c1b71fa6022c0d786c900c902ee05d8e4880cb055c029808b00f20194045868f00f204040a2406580da01920abc08b00f2174c0a2c13f0bae04ae02984e90f1d040601483ad128248148f6832d14361582045cfe110b2022a067c4d50ad6113a045cfd50eaa0a2405b85e301163f8205bc0c107c21a3c1bd830508563512045cceb0d063f740048fdb0cc644643d586df08f6022c006844d0a9a150466b408b88f6112c25c87ed011502b607b8290812b014c7ea402d8ade0cb4345881b0d12459406680b708a600bc016822b02aa025405640b7865a012c007868b103603342c486ed045606f4634802a81673ac410487ca81530f747eb40838986131c040c3090cee04c203ac0291f89019636f85b68053009c0db820a804f0f740408083019e009c78b86950102020c06780b7004e00a407d806508a201d41e280b31f1101963649050804f02dc00980270d2a114401480fb00ea02a42e985dd00c902a674987b30929009e34a802680cb02a40464027816e009c228802900ca383c26c8469089e153445980fb00ea174c0ad808c815316d40ab406580260d9c18e40278d2a02dc2288029004e0ddc07d8075078a0b3c0544027816e114415b8013005204041c780fb00ea44e40fb85d32342167404681eb085a0f1431782cf11a6009c0df806482030e3c18e40cf8106004c0678029098a3b0a067c081010602dc00980cf08a200a408084c90c1e07b432a844f08d2153403a88b31d0d040634a817902fa16d474b40cf8102020c05b8013019e1324227854d03da183c228802900ea07f2067c69502fa11f42da8eca816f02dc0088e60816f1a540088013060e39a44d08e5e810702040418f170d2a04ac1c3812b016e00a40678f6d21da259c0318a250201033e067812b816e00a41ec865508d2))) (q (ReplayFast.packedGroup 6 0x9142d7420b81f6439403d868f06ee08a431290d7001a174c024808d0272414c1eb8d46830b3ddc64990788067061408f401d80d206b48fd80cf00f2019c15f80810cd245dc019801d0992183c0d28655089e0f346a584690a9a0a2c33e8e11135e0be410582a720ca3db47618e611e2e3eac2cc9036854f22cc7b38f77097e3d2a105d04f1ed241147899033134e3e9a019c06700d247ec0198f6d20a23b0c730804f001e156c16590368067185c8fd806900ce021401981e98e1e3daa019d1fb00d2019c04281e90baa2e8c74d80331c7907a64e38f76810b413c75f904520862e9c72e85d5009e003c344868722064464251406980d207a430b91fb00d207a417a80850412082c82d9051206a1044153857b20b20c1e196813284170824114820b20ca40dc1e286631e2e228449980ef1f560be423142f580924452099c0cf0265082e10482ef222a24cc024837304150bce1b9904085df02741b983c51e41023e836808f1e310b0e1e28f108413413c75f904520860806027837283d306b40c1c4c90caa113c1e68d4b050e46aa099c8a70265021603480f723f608a418c8227010a06ac103834302be0eec08f81830295072e82181711e25021618c8263222a0214126834d038f0e9c6d640ef844e03dc88a8933010a06aa034c1c70c2e01a415f8209038e019c07b81ad23f603bc88a8933009207a483290511cc23b0c7d5800f039507a608381e920b63b0472f8fa902fe1b3a0f4c1c30baa08040198e4302fe07a2100c5d50efa3b2475185ff03d3239418d41c39d9a39ac1618fb4820f40d475e8e5b05863e92077c229056e03bc15881071e2e41447308ec309ca03341908a52820f070c08381e91d82397c0fe8f1483d3023c2ea8e8d006638b2083cf11206a27e472d82a5020d070e8208f211d9a07f47354069857e071c033807901ee47ec0678319135e07a411381c3049a0d346d683fb00d20bbc063820102a50bbe37a9114857f13442124209838e019c8fd904f1d7e41148218e5d174e003c1aa8fa712660fd478941e980f203dc18c8209044e0bbc1a6824c838f01e407b81ad09921954041844f079a352c323824d0cfa07a46b68224835b15b48a888191bfe2ae41948995035a071a148c0050522412482f8f710a0e1c3a148c291059603dc59d90732076417c78d80e91d8e012c1888faf02fe141c33140838106112c227848106110a460028377032b41cc0ca81eda092417c3878f70832b445402481948287003c09a40058286001426481eb957202da002c2290286001428381eb1ee21e6481d41eb8286141c88a80e50092016c73284491d8d001607d80050d1e02dc148414383d607b430b91fb02860b2c03682f315920c0c15f8f6d206e39842ed8ec2857f0c0c17a82be8607123c1988fa885eb1e641b98f6a857f3af481a804f057d0bce03682f30eba17ec1cd809d0bb62cf2179c06d013a0bcc04e806d054d0b763bc8ebc855b0dcc7924143a3f60b2c03682ad1592185c036905b20ca0cc40a142ad9d9a41047bb809d0bb639aa0f6c68f03d608a4148837703da0ab45648ab505ba1e647b842dda10e058c84742ad832a41540298f1a83db3e4c3cc9092813b125c04e8f148007003c00141eb8d1e03dc88a80e5009207ac8fd81ed055a24cc8fd861705ba0bce73084491d850b7611481ab06320be415f859505a73a8c2248e428587003c1aa42bf9f4a04e481a42ad8c2e01241538f171cc216a482e42a786e616dc72f800f1d8109d672d8f110b5240e20f6c61701ca445402483ee83d74454024837720e6065682f837320a90296027838480f70064016807b09c200645648fd71f2a11dc7ea407b87fe3f6a016c2290d9a00b403d81eb014a07b411486cd03d62cec07c805f222a065415386c30f320d3c13a8f72854f065436182cb00be445403a827f03e1065636682cb00be445428381948503037c7ba427f9ece1c3c81941ab83560892108c7991ed107b678b86cd083a08a40f580a505963c8478e81ed0c4a198c86b88a11e22301c456835d1dd107b611486cd03d602941658f211e2222b41888ef683d700ec0f5828083570efc103414584ce12243dc40df865a1f7447b87ab0d861d8429d879705c215bc3e780de81a3013c20040a58d9a0ddc06882cb014a07c2068c0a501a21b341bb82cb028a07b456481ab042209d47b98525209509d63cc88ad1e9508467b38525206506ae7b587992069056e0ea8ebc828b1b340d540a5828a1b341bb82cb0422056c88a804901490846790911512661b341bb80490417416c09c8fb482b74454499815a84130c641d3812a8383099c41b40d18d9a0ddc11480d103821a3c14881f1869e40da0e0c0d10d9a0ddc114868f052207040f68ac90d9a0ddc0f887991ed63d2c02ac05506e507c681a86eb1f4907b678887991dd5070611486cd052206ae1bb8195a0821e647bb40d181a2051678b8933099e41947d58ec320a212ec38c40d1a22a012411486cd0d1e0a44072837701a224cc267814502b701240ad83731f5222b482b415b8092058c219414592661b341bb8143828604e482d41439d52112472240d1a22a012436683771e4202961b98f1480f70064052805f222a03447eb801900be1b3403d85cd1fa502967ea80d11fc21b3405281431f2a29440e88fd6828700644998fd70cc6) (q (ReplayFast.packedGroup 6 0x1ae73582430415015603d800102b2413c822904b0d8608e43ee87ab10e623dc02a834d0cde210425c874480ab174c86886211f4d010e59d841c80030154012837702b201ec03586390d06198c40d8873118e203488c800120ce40ec839905f20aa412412287b10dae19ec1168cff1ee20cb4199832f0ade00c45eb8e64800301541bb806b0c5e239c341880d0c7221cc0ac807b00024194822905d20a240dc12287b11a7a3db476184cf1e2e358c0f98faa80030ddc02a806b0cc64464341880d0c7221cc0ac807b01be1c9c40c8ab908d212e404782451a7a010c0ca800120863b043878f6b1ac6048a000c2450cc6446431c88c710e6009433080010092085c10c91150c52139c67f827b06d609fc19985a30a4e1c52021c377011e091440c84690c72231c355876f0ada09c426b8042811f411c829808f0e1e158c7b740df86ee198c88c8683101a18e4439815b0322091469e819501be40d482b8ec10f621cdc7b58d631f51037e31c8873048a34f433184a922321a0c452880d1192175406f867b0a4a10e419681d50dae33fc2b78bd705023dca0eacf6706563c4206fd033209616ac5dd80df2099065682d90411d9a1ec433d8f77065a358c5eb88791f690646836903920d2065439b87e881c3410483b88611cd501be213830f06860dd2035c05506ee056403d822901f60b54341880d00de419c839905f20aa412483785d50a4a19ec7b8832d0ace399416c8091027a01ac0f281db13dd01be02a83770c7221cc07d815900f601bc82e82451a7a13f41a8406f80aa0ddc341880d0c7221cc07d815900f608a40ca82451a7a01bc760822d21ca0f5a037c07b00aa0ddc16a863910e6056407d80e1032a091469e86632232189486e8683101a08a40ea85d503de149433d8439065a01bc87291f303223a8c57d8bd680df01bc77541efa09607bc3b041d581f6413c76690e51e4213940ff86f3027a3dda0cad04720a641b42ea81d5087210bc78c40e186ee18e443982d501f60a9c07081950a96397a0cac0fb05aa065431c8873084e34f42ea83310a4a10e418084cf03210c062a58e2c832b152c73540e1884e18e4439905320da41a40708e62814f12e455c406f827a0b6202ac07b032a122440c8bef0a9a01541bb81590c722324037905f206e278483082ff0e6901be33191190d0620345f7854d09120bf40e1870f132e25648f9806f187e029a0cac37702b2065402a837702b201ec180904520a240dc73083c504d2179c78b8ec3066a133c7b6430186ee189486e815b10321a3423482cd0e1e315483c90591eea0b8617a8372859b397481985e92099056e1bb863910e60b84387830102b60b341908f6b099e0da2190c5d506e60744024804f12b244540c842cda0ee39ac7bb82f50599056e81a904104fe1754267815a860318e443981b30602397c13c9056860316d433184a90c7223241e28f211c5a3c7478f85d501be179a0d9c1b31e210b868258e5d206609e617f875883db090c3c9405582b201ec07d827903da0154244884117de0c042b580810a5217f45f7854d108212e41bb8663223201bc8f989970386417c4f0818b0e89070e6c8854120b501561bb836900aa417c190906480ab0ddc31c8873069a0da41a2870f00aa24cc1708f7080ab265c02a81c2869b19bc51b8e5c868b0ddc1a8834506990da672f905504d23b021a2c62f11ce189486e834508263c6a1a6c37720920d1482141ed81f60ddc0ac81ed21ca0d34037c62f06a2239c17e870f00de3daa1a6c391222901be42084b90d3a01bc79042fda09e1a7482141ed84f201ec07d837702b20d3426781ed05c30bf417081e920850b8631c887306621c3c71e8f7305c23dda070c0110baa03821a6c07b06ee05641a8834d20aa3c6c1e2904886a3411482883c51e2d0d3613c80fb068a1afc72f43458c5e239c31290dd0662104c28143318c7221cc827904b1cba0b862ea8243002203863d680e084f315b41ea8d0b0c95056603d868f02b201d4170856d1426434413c42e18a0e198c88c8075051209e423d85a717ce12e42a6881f08ce15bc29b83e913c64194127906084f3109c105c5070c72034c439820b1a7a257c2dd85af20e5082e1528e8c82b31a3c03d8377041601b40ac8271884e18e418e8873118e09e42b68819157209c423484db0d56189c3b7874705f208643af885e84f309e40098d3d07a2086213cce231d7a227c764415984161a3c036837700f60564732897d0ba62ad20acc06d00f6109c0d7822904de18e43418873101a09e455c85d3097205641db83290002012410c9115045e0cc419a82e11ed63ddc2ea8bc086632b7c0464329865219844be8e5e84f3198c2548683101a18e4439806d084e06bc01283310002012410c8217222a08bc06983c304f20fb41a183450f6219fa1a2d035208240f46cb8adf0baa0de432e4343a0d20bfc81c43318c5e06bc03685d306520cc44be8e670e6e390a198c5b11cb50ca64be8e6a861f25f4731420b8d1e01ec16a820b061e417c832905106434184761818b0c610c3e07d83770c7221cc187800d15920124190808d0272414c0bb8ec08643415409c8fae863b398c83382691d890c3e1bb809d12923b040b18ecc854f109c69e8ec51d82388c7668ec90ebe175417c80e0841701ec34780fb21ca082c832905d1e2e) (ReplayFast.packedGroup 6 0x12ba02ac0010036006401880830bda199c1658325184a0152035c71701ba10443b440698292049c2cf8124808700c404180470596195422580430fea17b4333805580aa1f6c6134055875e1e92021c41f064a462c135812b0c8100c640c86b51bfd00be117822d065a0a6c206402d8afa3daa00ec211005d00061ee8000800b0afc040400180021b34067802d035a001400e8085000200b402186cd000a01a48fd861703e200c43cc8f6b1d3608047bb40318eba00c2021c2cb005b0004067802d0086132432a844f15720152021c02d008601ec000806b036a029455c84b9015a01bc30b881908d218bc31c8683011e234c04988c7101a091435487b10ac63da441c8458815b01b4213806d0c2e02b45648303065102b630b8683101a02b2052cb590149024e04e80d51e263afc18a904280df40d482083491d7901ae016804300f6000407386170cc618e4341911910e6203404980bb00da109c037813d01c2004c10c806b0f620bfc33f82e120ad01ae036903504ea175403540e7805a010c03d800116b2417481b9061048a227c446890f09de39847b6830720c502ee03d82090e1e02ec06a848f0606037e4ac91f281ab124c0098ec106e63b3205dc09d05de05ac2494031a06a3af402782f2805f06cc819402d808601ec000802d09920ffc2fc8569034a1954347844f1572210402484690a9a00bc01880bb05a2004c0a040bba0823c4405d84171f49029676181af20a2004c0278493208901ae56481d10119010e00080cf07be010c035808589921954227805580aa352a035c04301f601ec30b86390d0621cc406806b20ba414412284731e2e218c761801304ba0862035c00107be185c0218663223203ec03d8085048a035443180a500d647cc04681c30bb215340e8844d20ae208482c406b8c2e1a0c406806b0c5d029612286170c7221cc34980df014a3b0482180130e1e08644018f6a814b17540e880a523e63a8a06fd05b1d9a413c009804f0e81035612286170cc64464341880d012602b604e80ad06e611cc79040ad9a2a3c52049c2bd0ba615340e1808c810b185c319910301f641b482985d512e6074478c91f31f5901ae82d8ecd030a004c499833d1f69015618291ab08561f22021c00107be00b42648655089e1abc6a540319d863c5c73082430b3500be7898fa7209e41140498416805b185c016802f0062414476184e3009e18940c390dd0a8500c603d802f005a00c476080130c5e1c3c7b582f511e500c627186250c664374881845908d21134225854d0972139c30c886a805f039c017868f05f900be016868f010900b60008e0f057a11a423c854d005a00bc82884e3105900be15e854d1c1e11a445986250cc6437488c84590386138c27589971ed624cc78a402da09e4114164904280030004106802d0521000603d81590002010c82f9049005e0154283903b20ce091401282290c72189431480d3103621cc4638bad06660cd419780311ee23994074812303a9015603d8043005e419c000850701f6091431c862910e60cb42628ec700260f4a017c1590086412482f800100f641cc01780551d8e004c283862f0e1e1f2c3ad8b3b1e35015681d84cb0ba6434455c8faf0a9a0f4425f402f81f613147638507002636e401286390e1e206c4398f71015a2cec7328f1b04861fe42f38a37019a0a7410c83ed078600bc015836b08d6280a021c05500d601ec000815901be056c06a86c3035205ec836801304fa09143a7895f066a21ec0b987cb01ee010a06ac0250c721a0c439880d114a062c0ca80d5024605dc38787b120b905de7b781771d35048e188812281ab065411481d501aa1ec4276906881ab3dbc7b98e9b048a03520eac0f716760c440ae826c832b40e40bb8ebc83171a0c4068639118e21cc40d8427063a034c2778d3d07da3af47118c950f35056e03b800081bf413c8229033208e1b0c11c82450d0621cc4068d3d0f623afc0748f6880ab01ac03d800100aa037c0ad89df206e3b0c0c58639002609a44398e610436122417f881920c1056e0ca848910822fbc0568819097215340ad870f05421b0c0d488f9166a41da0adc15b1eed06560ca88190d1a11a40ea86c3035239ac0f6907883ab18e42dc8873094e3b2a0cac1950d8606a40bd907700260bfc21f8775083a2cbc59d41958c7221cc09e801304fa09a410d86071cb504f675e8ec904f2388a06fc05b0996174c868852f0a0e2ae42a684690c4a437422c84dd0962172424e9065206e117c830405580d601ec0ac904f00aa1b0c2b6868d17de0b32035c0df00f6075403589df20ba3b0c0c58639048a3372035c0fb000201ec06f8159032a07540358b3b03b61b0c11c86830e1e21cc09e80131a7a09147b78f1906221f4c7d6413d81f62cec74d813d06220c320edd06d048a082a0eac4c5000106568279045208e1b0c11c824510e634f40c8c0771d7d037e16a807b0002015406f89df20ca41842628ec3031609a412787131cc1037e16a80fb098a01ac4208bef015a2cec25c854d01be1b0c387815b9ee6126474d40df9e423b347bb804b0026202c150406b80d6017c88a80df0d8608e438788731c7a170c74d40df9cd63b342868f7680d70b5407d806b0d8608e4387887301be004c13e82690436399c71e82f9049e043c25c8e690a56112a06fc6c30ec9)))) (q (q (ReplayFast.packedGroup 6 0x65c1268232816b0084499809707fe0b2c03481c100d5025e1658069206e024c114800100620b2c034802108a2025c02f81cd098e02c4041823101a902c63348440812f024c16580690042058404b870f0c5e0f3c7bf409782c224cc317808500a9024e1658069206e024c01083ff059601a4228875d04fe01a4010809307fe0b2c34680cf045224cc0778325037601ac453813301521dac18481e7086d024e165806908a2024c3b4827e81270b2c034802101ee24cc59d875d206a021623b8fa480d71d7408340698002006c0db802100d2015c2e8806a80f70af426c828d22b6047404b406b804201a426783b3071e0d3c1d9838f099e18bc3cc88e71ed60c6c06f8f4a80d3000400d822900d200c40db406980422b24000801b036e008403d805f222a0ffc03482df010a01ac0f84085804201ec02f911507fe01a416f84111eea01ac291407b80f601a4042408f81de02a417c854d1136432a03dc069060601ec37b841102723eca034c2df00421144000806907fe017c0e680bf0d1a445426384c304620c2422682e7142a0c9461280f5043a309c3d287d9075d01a6034808f0d920d9c3468fa920a6000482882c11cbe098c0738f6b066a15dc1718b37049a1ba43ec879f03a61e82047c08f00d21a3418184e301263b0c82e83db1cc21e640738f6c8127138c18180cb0126039c09c8f4a81270c0c09c82d2811f01a47d4868d1d82414c04782c101ce397a034c303071e01a431788e7012604e482f87bd1d85024e75187bd1f5d01a6181838f1d82414482a8799064e19e42bd8f6b001e234c1968e5f17ae15bc42840218042174c114800100360064018806905963c44010835d004208a4000801b003200c403480930596114405880bb09ca40e481b903f207a035416185750ee2058433a88a7067602d47b340bb8452000400d8019006201a405240b582ba028c11e825f0a8a03c46a840b18002006c00c82cb045200c40348b990042024c02380b509ca40dc75e8e5b207e033441a88cf22ca0a9405840b58002006c0528018812708a4000801b003200c422880930133018443a80e08127000400d801905961d740d940318062024a034c0010036006405d809900d102b611e80a39086088a04cc0210132069405d80c901f2000400d8019059608a405a807b09ca02b413180a320c6418419b877110ee19d47b6856f02ba05345eb81dd06bd028e01080f90002006c00c84110146145c7ba40a3804203e4000801b0032114488a815d01460cb45eb80910a6a0ee409040a382ba098c171824d1086077411e852d0ade076204cc0bb0002006c00c82cb00d6000400d8019019202ec16584510132028a05dc0c90176048c01081a50002006c00c809d1e323a3478a8f1709c6032c77583db01ce38b2091c02101760694000801b0032032409b905320a213ac15281d7095a397c7b580e784c604cc1968359049a0b8a05dc0010192008422880e1017602747468f151e3612ec271872a81c3290c26180bf0a0a213a064c00100360064010868d06ba01a434680010036006409b807a812715b401d81f8805f01dc0b04021805e000400d8019004220cc023809281330f142bd807b066e038411b40218002006c00c82cb004203240174039823a00e404c40c98036006403b83b30ed206ca010c001005e008406440d389b20a3406d918f0dde0b6c13940c9803600641d9809380ee0e3c04980bb871e11441e2825920a90086000802f02fa006c00c868d00d20b2c1d9806b067e10447d98e6920e20a940288a1f0ef6008406940939e2e3c5477b84cd09c607d2017c001012600bc00d80190596114411480bb0076098c11b86690f121a642f687d7019202fa05dc0bb000200bc00d8019059640e40738e8f1c5e0b0477c40e7a072075c72d40bb8176114401789c281c311443cc857b1eea2dd4196815d0a6a053a05ad06b082202d205dc001012600bc00d8019059608a420a80bb04c608dc33485ed0fae02fc3c480c98f4e1e7c26487c10c8e46143b640bf8cce17b43eb8c26817700bc064802f012602ec05f80e1005e000400d801908a208a40eb8e611c861b04275849b1cca38f426488950c1e19542278b370356122c08d856f0cd606e2070ce631d8a02d4185800f050902ee05d80c99e323bdc71682c11d1902ee05d84eb054a1d0c31280d321ba1a8422c40bb816a398c0fe8ec48127024c05d80c881ab091c81c40c98002006c00c82cb0eb902ee05d86c9012502ee04985dd1f52018c88a80c91ed502b6056841120ba39841d48ec2815b39a476583a920d5029616590348127018c88a808f078a3c5c77b83171dd5023e0f490508087420c7378ed10286422a017c68d005e000400d80190596010c3ae80858d9201ea021c68d005e000400d8019008e0b2c0218069078a01ee828841120b101a678b84111e3d01561e7908a8087041c81b402f8002006c00c804700f20b2c11480830d1a17b4021846900aa13242fc860f095e113c323804909ba193432782b108b2234446a88a1101a01a43d187c1005e046c0a68363081a01be12689a4805f089c112824d047a00ba034c079072632cc034918502a6106417c82e51f4a3c442ab8f6680d3107c192812a80ab08a4000801b0032010c04185ed0cce00c4023807900aa089c1128069130212cc22287a30c9a) (q (ReplayFast.packedGroup 6 0xdc03a80c1008a0e5401440c180ea00dc0648b630d2a030412b80c5099205bc34b8655112a122c28f84af0b9239a47168e61039e3972062c3ff006d030601b83ff00ea00dc0648b630d2a13240b7860f0d2e113c32a8225112a069408d84690d22122c335851f0b5a12bc0dc85c91cba0304062873d1cc1032608882551a82089426483ff089e046c31d40c59dd6073c7b640c1a0c61cf47ba40bf84a2093412987c1225100de3648036816f09544d740b585760d5c12640ad84a6093453840ab9c5a2b247214037871e01d434a8e5f006e1a5c8214037a0b200dc07d861720b200dc8d0808b031e09346a040378eba022c12a822505f200dc7b5896100433504143825501b61a44131802112d900de19c8037133d008612a80a302ba0d5c01040a9858e121a041d183049a089a03ace5316d21b24360900d20260dc40b6816f0992112c1ff900b201e15a4227884108d2020c1428eb70a9a0c1445981a700261f047af90170eaa04cc131835900e902960228fc4813324cc7af40978c5e23dc8138f610a8e0ce41f5871b192e0fcc3b78a592049024e71d89331c81023e000900e81130f7480740878fae17b43d340378afa43744a78701006d021606b80b705720a5c060408381063bd40258ea0810701343db408191a623dc0a8407f8dba0bda03dc23d023101d6096824d0c8501a6033806880e31ce4026819c80d3099c3848489231611c40204057810e0f9c0b7808702ce152202ac7a70816066a021c223231611c401e40319c2231c420c402f96f23baa011c24d044500860f2814a80371b047b840038c3a1e9a000c3dd00060004010807f0d92000400d801915923e5423b802182760002001c02f000608a400080310596008c0108075103e010c035876900a900be00182cb0eba00bc02b800305962b24042903680af000c052402f800608a4165802100da008c02b80d30eba01b4017903480af008c165802100da000c0b080558c4a435c1328f10805f14f416e40238d1e008600182cb004240ca00ec56523c5000e01180010596000c062806d0d1e007411480570046000c3478ac900020b2c062806d060600bc02a83670d92397c034905280ab1604017c0230002000c0628ac90606007483190591f66014c09c4003800208a4018802300aa010c40f806b109e007403b8157005e0cdc0014043903e01ac5f3847b046e15ac23385ed0b1d000e001804280d7035c06084c9061217b4257400388fa05e400182fa805f000402a80770046207c4278157005e0074035816d01ca03743cc8f7480d73b2c78f906b008639a415a90d710d9015600e8023005e0b2c03680550452015e0698057066e0e3c2bd4057a0c6416483886c50f3211dc7ba8d631f65015600e8023059601b404e804300a60cdc04e82cb00da0d9c2ee80030d92397a029c6c920b1010e2c08e6908923b2a017c68f004700bc010804300ae01dc03d8022808700bc0008053008608dc33380b0808701540178053003a08a401882cb0042010c067904d066e098c3c190452096411c3b8806b0b3a0d8c7b48579189501ae56480ef011e0c940dd4053805e015400e802100a60ffc82690471d7e410c72e804f00d31dfc007880680a700bc00e80550452000401880210086017c0e684c7098602c4184844d08d2413482590470e763972017c053005e007402a8229006200848269045066e098c82590470dfa0b8c4ab824d110215bc2bc8f6917ae100c21b4053805e007402a82290042034c0348052805f007401086f9005d015600e802100d6019c1d9805507fe01a60d2806880ab01ac1d98067004201c482290431cba3afc027800f0d920d542ad805480e301ac033801d0042014e82690431e26397419b805305c60a340018ebe80d7007400080210086020c33380b1008e05f41ae8069a09a3c4c72e8ebf02ae0cdc0014043804201a4021402380d21e640114069a0921b148214043803a0084017c5812099008e822904308ee015200ec001003a01dc01784c90d1a0c140118875009208a41ff82b1034a1a4c0108ebf1e263e9c102804303923da42ad81bf16a601c456840438042411c09480690086283c72e404380423c4c7b4806903ed00be0108229000200c400e86930d1a02fc017805f222a073406c84b90612113423486f90c4a18cc3cc88cd11ae3e1458a8f86805f00740008229006202fc11b80210d2601dc04c81570085007600e802f0d260ecc1c7802120861e6404084cf159201ac7c14081a0923c4c0859046805f00741d9838f00421a3c017904280d71e6423b8f4c805f00842e9904508ee3e9a00ec01d004202aa00ec02f00421a4c00e86c908ee1e6402a401d8d260072034c263014604cc12f835912d900761658f130d9218bc00e8473015a07da02acfa712663da2021ce5d20921a1475f402fa2c20086000801b036e01a401082cb0086015c267807b005e40dc228827e80870b2c03490370042025c1ff8093059601a402180a500d62b2481c903f1ece02247d240438042025c1ff80cf012608a401882cb00d211444998303008602d407782f9064a06ec81e9039207e03547d280a90bae14fa021c021126603dc1ff80cf045200c4165908b21120154021894b00ce05740779085090a1b52035c0cf00020b2c03c82bf00ce020403585ef01f2078490080bb8756) (ReplayFast.packedGroup 6 0x1e9c2e4802b07b240342e9813f002d03d610a87670f41036e2be80da81e3437402d40efa01e402c3728f5e814f404c8078eb71126004c01c821b05fe405405390110d1e402c33c88e70f7a403440c80a908d22c9c50f80ee814f029c38f40ef96763c32073d1cd05ad025e09b8f0c8007000c04b40e580061fea071c0030ce10386001852281bf000c09c40dd8006117206dc0030c6d036600187ea81ab000c28d4073800601ca069c0030e35032e00183f28193000c1f440c58006198a060c0030c6502fe001870c8163000c38340ad801e16241a385008153000c387409d80061a0a04ac4eb09d24072035c1b71f91019621082ae80530254014825518a6350415982990d2a22ac11d401587ba1a5c7898029002a3c742288059035901060078010802b0f741c5845100b2010401486910e4e00540c18065000618bc0358e93080238ca035c06b01c638d2035c0030c5e0dcc71c84011d3101060018029002a0e2c22887270d2209546298d41114e18ec04a869505f20a1c07880a9049a016402080ad030611a408d809d019e05740868117089e110c03184b903c6066c2e4806b0e523c7c11a8eee815b02dc014409f8802006a038c1e3033501ae0018f2b055a3c9a032c0150139009e8c1824d004d016e001862480b33c4c34a8f171e3e1a4402c85e51e39016600180290aea1644027c015089e1134264846900b23a5479b804f081d016600181fb0ee2198c31288d30bbe233422b87530df61a92029c0030b6901360248010807321cc016c0030c71008e0ae85fd1ac6268a00dc0030c5d00568ad80db1c1e13641468039057900462db80038d92000c00a40098696071a001c2cb0005001e0c78691017e008a001c0090d2e0134004800700060164008869120a6410c3ae805308da08d47b5401185f20134008801b002a456c18180590012001c00186912086014c8298367005a120a02cc695001101360088009009a022c00d887500361a54088804900be016400180071e263da48198fa71d7e41340df8339001e1bb4218825b09ba15bc097904480b3016434a805b0036001c264844f0a9a22cc47f8f7480b7006c088800300b6003c1ce405b80be01240038705068e0d4c86e84dd0ade04bc78b8f6d0682418a026c0090022013202cc88f0035013600d808b022201c40038003174a1ce459f8757033a003c38291b1013e017c30486b70d2a0e8a008c1750021005604580088023030400886e70c2d0046060905100121a54060801b0022136400a80028023002434a904320a2001c1678b368013013401e8065003600440888001000e000c7af900b1d6e003c382800921ba23e402d805880cb006c000806b16d10046000801116d201ac00d40118002402c00080071ebe016400180011f8a0044382800921ba23e402dc001003605bc423900e809b0004806801b0ad20164000804c80b300045b4404d9d6e01340588f9e80570004805401586ce014c0a19042800f0f7400080070d920054022900c802b000c003801b07660d9c007802b06064034828869520b21a5c09a9042800f006c0018015000e132422788950896016402d848b00ca1abc1f0406589ea006a02dc01b099219cc335846f0a3e0f8422d850a80b3006c264800703d5009e0568222800f006c0b7911500b2006c02f80290d221a54013805b0092002c01586cd0006005426486970caa2254227872d091611a42a6866b0a3e0ee40dc84af02aa046c2e48225047a001c0078ec30a7223c44668ec9177e31fc7624007800e000a02cd11500b60124000801b0006132432a844f08d215348078eb7001e0164397868f0b920194257406b903e01aa02cc141201500ae060802b0002022c02c40c18036018443a40b186e2006a04fc875003500ae495802b0002018402cc6c9201900d604f84d1051d00ae058801b006a00ac1ab80ac805700d4058801b01fe00ac0a581dd015900ae0aa8035047a016402e8061005502e63e0828b064a06c41f1402b80060d9c2ee800f019a00ac40e82b4806b0184058801b01fe08941118695016a093434b823b006a10241fd84070c2e046c3d38153195606242f785830b2d02c603a892a81230e248c64075857603fc18f815f023e06040a5405786fe376200dc01b0d2201d200dc01b0df21a5c03a401b8a0e006c03a8057071e0c4438b838f0d2a01dc00182a301ba11f4026814280ff3b2c0a38f1e80eb0004360901280af006c1c781030a92457c2c583f08037006c125838e8037015c1c7800100060c2c00d87170ed211b42bb86b91196231c03a807f090601dc23e407f800611b435c88d111421cf42e488b30a9a11441c780150092481c25a844d05ce02cc50a8b9305f231243d24057871e000400180570616006c38b846d0aee1ae446588c7059601d6001846d036e011412482830da2404a02bc109058a015a01ec001201900de0ae8091017200f2001c0010182141c03a80b10052030401b82fb04aa000c3b4807f0d2a46546a08697044a037437c80c5047601dc8ea40c585f20cb486588a30aa2188c38b407f8052000c02d80950052095434a91951a820acc14a823b0846028c1b0400384aa063c34a8c4d0006002c8d0831300fe0894174848680070954626800d232a089417582ed0476088400140b1806e030402f81cd098e02c411b82fa8183))) (q (ReplayFast.packedGroup 6 0x2ebc80680d70e3900fe0038eb70d1e4044388820d0d9a0a4c449847b130a2f6c01c885b12be40343518a13007e07145f2400787ba403c00d88e700d600647868435000d00ae1ee8001005601ba01dc0b31572206401d85c509a6122a015c02b2086012c1ee904504821552025c3dd1d7e00ac8218bff208a058c120904f1f4e001456490490976072a015c48d0056397403c8ebf001e01d4013804b002101e62aa8075891a00ac04e8191059639748198027001e0e64789402b80ea08a40154075a0860f748058045004e095403b82250446465405b82f90c7601748ea823b065a032c819405d8992046c227404b9e26012c7d385d31d7d007e2b6801f00b900ce0a48032805b0304498802d118e13ac50f80f30e2202c4234874b08961a9c25c823d01421c7a001c003001901c609b900c809b0134006400384aa088c8c58225016a08ec03880bd000501c615482ab025901ae2e98f9e80cb28243b64057858e080a001c00300ad0176001818c8043000c0104031800600c202ac00302fd00fe001803e806b000c191403380061062013c0031675006600190e4801b000c006400b81360062003c2892019000e0018693000e009c0009016800f000401380350066002c00380d300e2405201ac0270002015480840278d2e000e01a800300aa411a001c001006a002c0198531000e04a40358749004e011400140278066002c003806b01a600d4825806500ba001c000803502521794013902280e3001c0058579006603242a680dc80cb00cc003806b0672032c17c806480bb00d402e80070252002c298800120520114019806b01a642ac013cac7004d01be022900a80d700d48268001006a30a202ec05d00d601bc0058531008a00d40198065018a0be4450846313e501be01a904880d7002c298805d008a183c1d98035208600d40058bff02c50196113822504ee01ea02ec001006a402a02cc00f0a31015600580070152013e34780010d22402a01ac0070152002a019c00b006603ec81980010a2100ce0548006801703f4005808e8047004c31f400b8d22417434b9045008a008c11e82250d2a001c0058115089a11a402d90dd0226418a013c03b0b7d008e022800b004611a4236844d1cc204546294023808a03ec81b80070d2a418c1e080db20be418400fc5e503590076120900c800f03dc00e8007053e3db2003cf6b003e1a5c7b483dd0016001c7b680e51ee9007e0008f5e803b002c311400780021a547af400586e20014045801d003e00048068023000e030c8054007800e001404580012011008e0028ac90031007e00080050116007c2f29014803f007c003800501160dc4806801d07ba008c80d9031018a22845fa8f631266025a011c00501160dc48068097000a022c1b8900d138e026200fc00501161144035401d800a022c3498ac900023c341b8900d026e00aa00bc0a91ebd00161ee800106e205a400b900d000a007c011801d202204dc78689b90002396405480928047033c453822a803b005c000801d0ba63ae41b8813f004d007e00e801700020dc42e9813f201a007c4998023012e3ae4013c0411cad008e0008017003e24cc78681df003a00142f290150ba60dc480680a3086e08f42c9802308d204dc81080d9204d007e2f7801f04c600cc1138643064a065c013812c806717bc143824d032e009e3ed87a6803f17bc334866b003a00142e980f9002e122c226854d004e01740f08199034204741d58227043e48540008065003e031a013c01d002e00042e98371201a3c3404a81370a02013a00fc4dd01dd007600280170002179480a80cf0ba60dc4806800700da1a4c00e8ac901fe3adc098801f037a077c78685d3027e00d406680c122ca13a4057401f80aa000400b83711592403401383a5006604b400f8731097205c47864033804e03e418f80910065009e000801715923c3406780ff003a04c407380070bca1a4c1b8806d000a40542e980f903420164287918f00ea08f4013844b0dd2190202cc0ff003a039c07c819b00aa000400b8ac91e1a001c2f2869306e201b400290150ba6081c126835f022e0474111814b089a08f4013c469004e00d202ac0cf01fe007409880e706e2001c0368005002e108421183ab0fb601c410382730f4604741078222800b1a3c002404f9d72162472b40058002005c07c80790176033c00285ef017201bc0f192011e1a05141b885d3027e403404a804f089a03542348eb9015a395a027c01700f202ec05c806f019e00143ed81e301f217bc9008371056e194c2b780011e1a02540a280710346174c2a6811d044e09dc0278d25201d013e75c8e570a021f0a01ace551c76398473480d31cc5009e0a3807f01b23b1200bc3b30d2a0dc43488697004e108421183ab01d600d407c91f300b20adc00b804f01da016c060813710d2440c27489730b921e9c3e7840b017e119482590470ee24132027c3b30d2a314c08088a7022e05940738054802f1a4401383ab006a031488c805b21ba1a5c1b88c592086415c8288575179e1e1c2a68ac9009d001e08280172342067c0038044802f2504902837f075a041407a87bf002e041c34c80050bde040a083c941240a0eb407a80170f7e0dfc082801d01fe039c09881038f4e101402a840b0c920d9408b852c81ff11d430f401780020eb434992050ece) (q (ReplayFast.packedGroup 5 0x38c0658f6d065a028c01b823a80130f7400180051fae001e000900f0d2a418c348905d0d2e00ac1d9801920be00b478b40038016001c0158001000600247868071000e00ac00980010012008c80480011e1a02a4062801b00a63d7c80b80771d6e178432b8e53222a32b4051815d046e015412f859320321f5402b80868013004c003802b0d3600340048011026e030400a8f1b1d1a440c3de40118ba604dc1208ef6801b00ec00f4009800e00ac00480a900b6437400680e91e2a1e1c62c400d80ee3daa004c0132306003405b82610632089c019828b01060024018400d8026460c34d82130026001c01580a900b6006c86e8011002e2e34029856f001a00bc2008e9a801b003402484011d823b2c1ae835b00ca00d200bc05305e1004612a8c531a82028c31d8f6b00ba00a2001c013000e00ac04d801100322b240138303003a3b04054801b1ed6100400b825502ba000c021401d803a2b2401380190606037a00ec01300220064564809b000e00ac75180a900363d2c06880ab04aa00840ae804280230004003802b0072403405482410049001e1ee80050022001a00bce2d004e397a008c0110d2e00047868027159200648068f9f1d6e08fc02c8e5280231a5c00b800d06ba012400080111ca60b2c03640118022003c2d240178d2e00047cf80510136003400b8eb700c600440078e5308f6207c233856f00e5005e00082890039002e00580012022005c78c86970d2a00ac83580f10f0d005e56480271f5a0904829400b87ba1a44002802300161a3c0158001014a3c3400b806707660ffc7298eb7027e027a00bc001202600ac01e84cf002d00f61ee9009000a029475b80691ca6003c01c803d032611fc012403980be32c40708f5e8017013c0058077026e00f2005c0050016000404d80471ca63adc2f08040804b02647cf40238596004e1ee8005000f0004052400587ba08340228001000e008c0448d75004a404c0029019018a016c88c90dd002600e48068061007e0544015403f800e404c0448d75004a008c0029019002600e48068061010900e6062911909ce198403e8cff0c1a18d428485a3117a23ac90d80108027008c00980490112006c01180072026001404280810055008e1ee900f007240347cf8007202615a404e80231d6d00e6106848d04820232009d00d0ba61ac2003c3dd00264034003802b201e00fc00d8f5f11ce1ef418d8eb71ac63e7a009c07707ba1b3405390091d6e004c44980070056403c01c801b0436234c17c80a91ebe043c65890170f0e3c3201fc3dd0152403a003c0071d6e1a3c808820d0d9a0a4c4498711007e394c13782490c7a) (ReplayFast.packedGroup 1 0x9a0f7400180051fae0004730800f000e3b0a000c3dd000600147eb8001201e095462982f90d2a418c00480b7206e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40589 : (runProg 6 (evenMask 217) (s40589,get4 s40589 0) p40589).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h34 h50 h51 h55 h57 h67 h74 h85 h98 h115 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have good : Claims4 f s40589 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3322,Z7552,(R u1 Z4 1)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4705,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1603 96),Z5541,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2346,Z6644,Z2346,Z2346⟩⟩,⟨⟨Z276,Z3500,Z7702,Z276⟩,⟨(R Z1119 u21 21),Z4911,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u98 Z1856 98),Z5801,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u112 Z2485 112),Z6867,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u65 Z446 65),Z3716,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1325,Z5110,Z1325,Z1325⟩,⟨(R Z2026 u119 119),Z6080,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u55 Z2801 55),Z7084,(R u55 Z2801 55),(R u55 Z2801 55)⟩⟩,⟨⟨Z646,Z3881,Z646,Z646⟩,⟨(R u96 Z1444 96),Z5267,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2219,Z6420,Z2219,Z2219⟩,⟨Z3099,Z7362,Z3099,Z3099⟩⟩⟩,⟨⟨⟨Z157,Z3355,Z7599,Z157⟩,⟨(R (R Z931 u81 81) u114 114),Z4744,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1644 96),Z5583,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2385 112),Z6712,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z309,Z3559,Z7779,Z309⟩,⟨(R u55 Z1158 55),Z4935,(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨Z1894,Z5852,Z1894,Z1894⟩,⟨Z2647,Z6933,Z2647,Z2647⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3793,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1348,Z5147,Z1348,Z1348⟩,⟨(R u112 Z2064 112),Z6142,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2890 u119 119),(R (R Z7117 u21 21) u85 85),(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z670,Z4117,Z670,Z670⟩,⟨Z1498,Z5303,Z1498,Z1498⟩,⟨Z2241,(R (R Z6461 u21 21) u85 85),Z2241,Z2241⟩,⟨(R (R Z3153 u117 117) u121 121),Z7414,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3399,(R (R Z7642 u21 21) u85 85),(R (R Z190 u66 66) u67 67)⟩,⟨Z991,Z4778,Z991,Z991⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5679,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2429 112),Z6780,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R Z347 u67 67),Z3616,Z7822,(R Z347 u67 67)⟩,⟨(R u32 Z1215 32),Z5044,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z1950 u34 34),Z5956,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u55 (R u49 Z2682 49) 55),(R (R Z6974 u21 21) u85 85),(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩⟩,⟨⟨Z542,Z3830,Z542,Z542⟩,⟨Z1388,Z5202,Z1388,Z1388⟩,⟨Z2122,Z6272,Z2122,Z2122⟩,⟨(R (R Z2994 u114 114) u121 121),Z7155,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z736,Z4303,Z736,Z736⟩,⟨(R u32 Z1523 32),Z5368,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2281 112),(R (R Z6484 u21 21) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3193,Z7467,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3451,(R (R Z7670 u21 21) u85 85),(R u65 Z238 65)⟩,⟨Z1028,Z4854,Z1028,Z1028⟩,⟨(R u115 Z1797 115),Z5730,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u48 Z2466 48),(R (R Z6822 u21 21) u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z380,Z3663,Z380,Z380⟩,⟨Z1255,Z5067,Z1255,Z1255⟩,⟨Z1988,Z6020,Z1988,Z1988⟩,⟨(R Z2759 u50 50),Z7016,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R u74 Z595 74),Z3862,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨Z1409,Z5242,Z1409,Z1409⟩,⟨(R u74 Z2172 74),Z6342,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u115 Z3034 115),Z7323,(R u115 Z3034 115),(R u115 Z3034 115)⟩⟩,⟨⟨Z765,Z4557,Z765,Z765⟩,⟨(R u96 Z1561 96),Z5484,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2326,Z6570,Z2326,Z2326⟩,⟨(R Z3261 u119 119),(R (R Z7511 u21 21) u85 85),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3326,(R (R Z7567 u21 21) u85 85),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4717,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1607 96),Z5558,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2351 48),Z6656,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z283,Z3506,Z7709,Z283⟩,⟨Z1138,Z4916,Z1138,Z1138⟩,⟨(R u98 Z1860 98),Z5824,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u49 Z2504 49),Z6887,(R u49 Z2504 49),(R u49 Z2504 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3759,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1331 u10 10),Z5127,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u48 Z2032 48),Z6106,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u55 (R Z2809 u51 51) 55),Z7090,(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩⟩,⟨⟨Z653,Z3973,Z653,Z653⟩,⟨(R u96 Z1451 96),Z5279,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2226,Z6440,Z2226,Z2226⟩,⟨Z3104,Z7370,Z3104,Z3104⟩⟩⟩,⟨⟨⟨Z161,Z3375,Z7604,Z161⟩,⟨Z936,Z4751,Z936,Z936⟩,⟨(R u96 Z1648 96),Z5603,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2389 112),Z6724,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z316,Z3566,Z7794,Z316⟩,⟨Z1180,Z4971,Z1180,Z1180⟩,⟨Z1901,Z5862,Z1901,Z1901⟩,⟨(R (R Z2651 u50 50) u51 51),Z6945,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z512,Z3810,Z512,Z512⟩,⟨(R u74 Z1353 74),Z5164,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2071 112),Z6152,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2958,Z7126,Z2958,Z2958⟩⟩,⟨⟨(R Z694 u10 10),Z4173,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1505,Z5309,Z1505,Z1505⟩,⟨(R u48 Z2249 48),(R (R Z6465 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3158,(R (R Z7426 u21 21) u85 85),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z194,Z3428,(R (R Z7655 u21 21) u85 85),Z194⟩,⟨Z1005,Z4805,Z1005,Z1005⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5694,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u112 Z2433 112),Z6795,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R Z352 u67 67),Z3620,Z7832,(R Z352 u67 67)⟩,⟨(R u32 Z1221 32),Z5055,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u98 Z1956 98),(R (R Z5981 u21 21) u85 85),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u55 (R u49 Z2693 49) 55),(R (R Z6979 u21 21) u85 85),(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩⟩,⟨⟨Z557,Z3847,Z557,Z557⟩,⟨Z1396,Z5216,Z1396,Z1396⟩,⟨(R (R Z2134 u97 97) u121 121),Z6288,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z2999,Z7172,Z2999,Z2999⟩⟩,⟨⟨Z740,Z4405,Z740,Z740⟩,⟨(R u32 Z1533 32),Z5414,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2295,(R (R Z6489 u21 21) u85 85),Z2295,Z2295⟩,⟨Z3207,Z7492,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z260,Z3456,(R (R Z7675 u21 21) u85 85),Z260⟩,⟨Z1034,Z4870,Z1034,Z1034⟩,⟨Z1818,Z5744,Z1818,Z1818⟩,⟨(R u112 Z2473 112),(R (R Z6827 u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z392,Z3670,Z392,Z392⟩,⟨Z1281,Z5071,Z1281,Z1281⟩,⟨(R u55 Z1993 55),Z6040,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2780,Z7053,Z2780,Z2780⟩⟩,⟨⟨Z618,Z3867,Z618,Z618⟩,⟨Z1413,Z5253,Z1413,Z1413⟩,⟨(R u98 Z2179 98),(R (R Z6354 u21 21) u85 85),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3044,(R (R Z7334 u21 21) u85 85),Z3044,Z3044⟩⟩,⟨⟨Z769,Z4619,Z769,Z769⟩,⟨(R u32 Z1575 32),Z5507,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2332,Z6582,Z2332,Z2332⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7516,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3333,(R (R Z7572 u21 21) u85 85),(R u1 Z38 1)⟩,⟨Z895,Z4731,Z895,Z895⟩,⟨(R u32 Z1629 32),Z5563,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2361 48),Z6670,(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z293,Z3512,Z7721,Z293⟩,⟨(R Z1143 u85 85),Z4926,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1879,Z5829,Z1879,Z1879⟩,⟨(R u115 (R u113 Z2605 113) 115),Z6892,(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩⟩,⟨⟨(R u74 Z491 74),Z3763,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1337,Z5138,Z1337,Z1337⟩,⟨(R u48 Z2041 48),(R (R Z6121 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u55 Z2841 55),(R (R Z7107 u21 21) u85 85),(R u55 Z2841 55),(R u55 Z2841 55)⟩⟩,⟨⟨Z660,Z4009,Z660,Z660⟩,⟨(R u96 Z1458 96),Z5287,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2233,Z6448,Z2233,Z2233⟩,⟨Z3115,Z7376,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3385,Z7616,(R Z165 u3 3)⟩,⟨(R (R Z962 u3 3) u51 51),Z4760,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u96 Z1652 96),Z5652,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2404 48),Z6739,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R Z323 u3 3),Z3577,Z7800,(R Z323 u3 3)⟩,⟨(R (R Z1197 u85 85) u119 119),Z4999,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R Z1919 u97 97),Z5871,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u115 Z2661 115),Z6951,(R u115 Z2661 115),(R u115 Z2661 115)⟩⟩,⟨⟨Z531,Z3821,Z531,Z531⟩,⟨Z1370,Z5183,Z1370,Z1370⟩,⟨Z2083,Z6168,Z2083,Z2083⟩,⟨(R (R Z2968 u50 50) u57 57),Z7139,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z703 74),Z4239,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R Z1514 u85 85),Z5332,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2260 48),(R (R Z6470 u21 21) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3179,(R (R Z7431 u21 21) u85 85),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3434,(R (R Z7660 u21 21) u85 85),(R u1 Z205 1)⟩,⟨Z1016,Z4817,Z1016,Z1016⟩,⟨Z1765,Z5702,Z1765,Z1765⟩,⟨(R u112 Z2437 112),Z6800,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z357,Z3647,Z357,Z357⟩,⟨(R u96 Z1236 96),Z5059,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u98 Z1962 98),Z5994,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2738,Z6984,Z2738,Z2738⟩⟩,⟨⟨(R Z563 u67 67),Z3854,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1400,Z5225,Z1400,Z1400⟩,⟨(R Z2159 u10 10),(R (R Z6304 u21 21) u85 85),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3018,Z7305,Z3018,Z3018⟩⟩,⟨⟨Z744,Z4417,Z744,Z744⟩,⟨(R u96 Z1547 96),Z5429,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2307,Z6498,Z2307,Z2307⟩,⟨(R u55 Z3222 55),(R (R Z7501 u21 21) u85 85),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩⟩,⟨⟨⟨Z265,Z3465,(R (R Z7680 u21 21) u85 85),Z265⟩,⟨Z1039,Z4880,Z1039,Z1039⟩,⟨Z1843,Z5751,Z1843,Z1843⟩,⟨(R u112 Z2477 112),Z6832,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z403,Z3699,Z403,Z403⟩,⟨(R (R Z1302 u81 81) u121 121),Z5091,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2007,(R (R Z6053 u21 21) u85 85),Z2007,Z2007⟩,⟨(R (R Z2785 u114 114) u117 117),Z7061,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z628,Z3873,Z628,Z628⟩,⟨(R u32 Z1420 32),Z5259,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2191,(R (R Z6401 u21 21) u85 85),Z2191,Z2191⟩,⟨Z3054,(R (R Z7338 u21 21) u85 85),Z3054,Z3054⟩⟩,⟨⟨Z774,Z4635,Z774,Z774⟩,⟨(R u32 Z1579 32),Z5524,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2338,Z6600,Z2338,Z2338⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7537,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨Z153,Z3341,(R (R Z7577 u21 21) u85 85),Z153⟩,⟨(R Z907 u50 50),Z4738,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u32 Z1636 32),Z5574,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2375 112),Z6686,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨(R Z299 u66 66),Z3533,Z7774,(R Z299 u66 66)⟩,⟨Z1147,Z4931,Z1147,Z1147⟩,⟨Z1887,Z5834,Z1887,Z1887⟩,⟨(R (R u115 Z2626 115) u119 119),Z6900,(R (R u115 Z2626 115) u119 119),(R (R u115 Z2626 115) u119 119)⟩⟩,⟨⟨(R u74 Z498 74),Z3769,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u74 Z1341 74),Z5143,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u48 Z2048 48),Z6134,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2878,(R (R Z7112 u21 21) u85 85),Z2878,Z2878⟩⟩,⟨⟨Z666,Z4041,Z666,Z666⟩,⟨Z1482,Z5298,Z1482,Z1482⟩,⟨Z2237,(R (R Z6452 u21 21) u85 85),Z2237,Z2237⟩,⟨(R Z3130 u57 57),Z7404,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩⟩,⟨⟨⟨Z186,Z3393,(R (R Z7637 u21 21) u85 85),Z186⟩,⟨(R u115 Z980 115),Z4769,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R u96 Z1656 96),Z5666,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2408 48),Z6747,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z334,Z3594,Z7805,Z334⟩,⟨(R u32 Z1203 32),Z5028,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1924,Z5942,Z1924,Z1924⟩,⟨Z2672,Z6962,Z2672,Z2672⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3826,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1376,Z5189,Z1376,Z1376⟩,⟨(R (R Z2108 u9 9) u57 57),(R (R Z6248 u21 21) u85 85),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2985,Z7149,Z2985,Z2985⟩⟩,⟨⟨(R u74 Z715 74),Z4275,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R Z1518 u85 85),Z5357,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u112 Z2274 112),(R (R Z6475 u21 21) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3184,Z7454,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3443,(R (R Z7665 u21 21) u85 85),(R u65 Z225 65)⟩,⟨Z1021,Z4822,Z1021,Z1021⟩,⟨(R (R Z1788 u3 3) u51 51),Z5712,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2458 48),Z6811,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z372,Z3654,Z372,Z372⟩,⟨(R u96 Z1244 96),Z5063,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u98 Z1969 98),Z6006,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2754,Z7010,Z2754,Z2754⟩⟩,⟨⟨Z590,Z3858,Z590,Z590⟩,⟨Z1405,Z5230,Z1405,Z1405⟩,⟨(R u98 Z2167 98),Z6320,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R u115 Z3030 115),Z7314,(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨Z749,Z4483,Z749,Z749⟩,⟨(R u96 Z1557 96),Z5459,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2314,Z6512,Z2314,Z2314⟩,⟨Z3250,(R (R Z7506 u21 21) u85 85),Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z270,Z3493,(R (R Z7687 u21 21) u85 85),Z270⟩,⟨Z1108,Z4904,Z1108,Z1108⟩,⟨(R u98 Z1847 98),Z5785,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u112 Z2481 112),Z6856,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3706,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1307,Z5101,Z1307,Z1307⟩,⟨Z2018,Z6066,Z2018,Z2018⟩,⟨(R u55 Z2791 55),Z7071,(R u55 Z2791 55),(R u55 Z2791 55)⟩⟩,⟨⟨Z638,Z3877,Z638,Z638⟩,⟨(R u32 Z1430 32),Z5263,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2205,Z6408,Z2205,Z2205⟩,⟨Z3078,Z7344,Z3078,Z3078⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4645,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1599 96),Z5534,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2342,Z6608,Z2342,Z2342⟩,⟨Z3318,Z7544,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3323,Z7555,(R u1 Z6 1)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4709,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1604 96),Z5543,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2347,Z6646,Z2347,Z2347⟩⟩,⟨⟨Z277,Z3501,Z7705,Z277⟩,⟨Z1121,Z4912,Z1121,Z1121⟩,⟨(R u98 Z1857 98),Z5813,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u112 Z2487 112),Z6868,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u65 Z447 65),Z3733,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1328 u10 10),Z5114,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R Z2027 u119 119),Z6084,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u55 Z2802 55),Z7086,(R u55 Z2802 55),(R u55 Z2802 55)⟩⟩,⟨⟨Z647,Z3883,Z647,Z647⟩,⟨(R u96 Z1445 96),Z5269,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2223,Z6422,Z2223,Z2223⟩,⟨Z3100,Z7363,Z3100,Z3100⟩⟩⟩,⟨⟨⟨Z158,Z3357,Z7600,Z158⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4745,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1645 96),Z5585,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2386 112),(R (R Z6719 u21 21) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z310,Z3560,Z7780,Z310⟩,⟨Z1165,Z4936,Z1165,Z1165⟩,⟨Z1896,Z5857,Z1896,Z1896⟩,⟨Z2648,(R (R Z6934 u21 21) u85 85),Z2648,Z2648⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z3794,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u74 Z1349 74),Z5152,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u112 Z2065 112),Z6146,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2891 u119 119),Z7119,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z671,Z4123,Z671,Z671⟩,⟨Z1499,Z5304,Z1499,Z1499⟩,⟨(R u48 Z2243 48),(R (R Z6462 u21 21) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3155 u117 117),Z7421,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3424,(R (R Z7652 u21 21) u85 85),(R (R Z191 u66 66) u67 67)⟩,⟨Z992,Z4779,Z992,Z992⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5681,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2430 112),(R (R Z6781 u21 21) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R Z348 u67 67),Z3617,Z7825,(R Z348 u67 67)⟩,⟨(R u32 Z1216 32),Z5046,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u98 Z1951 98),Z5958,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u49 Z2686 49),(R (R Z6975 u21 21) u85 85),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z544,Z3831,Z544,Z544⟩,⟨Z1389,Z5203,Z1389,Z1389⟩,⟨(R (R Z2130 u97 97) u121 121),Z6274,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R (R Z2996 u114 114) u121 121),Z7156,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z737,Z4367,Z737,Z737⟩,⟨(R u32 Z1530 32),Z5381,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2285 112),(R (R Z6485 u21 21) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3202,Z7477,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3452,(R (R Z7671 u21 21) u85 85),(R Z244 u85 85)⟩,⟨Z1029,Z4860,Z1029,Z1029⟩,⟨(R u115 Z1799 115),Z5731,(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u48 Z2468 48),(R (R Z6823 u21 21) u85 85),(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z385,Z3665,Z385,Z385⟩,⟨(R (R Z1278 u9 9) u57 57),Z5068,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u55 Z1989 55),Z6022,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z2774,Z7017,Z2774,Z2774⟩⟩,⟨⟨(R u74 Z605 74),Z3863,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1410,Z5247,Z1410,Z1410⟩,⟨(R u98 Z2176 98),Z6344,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3035,Z7325,Z3035,Z3035⟩⟩,⟨⟨Z766,Z4573,Z766,Z766⟩,⟨Z1570,Z5487,Z1570,Z1570⟩,⟨Z2327,Z6572,Z2327,Z2327⟩,⟨(R Z3262 u119 119),Z7513,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3327,(R (R Z7569 u21 21) u85 85),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4719,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1608 96),Z5560,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2352 48),Z6664,(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨Z287,Z3508,Z7710,Z287⟩,⟨Z1139,Z4919,Z1139,Z1139⟩,⟨Z1869,Z5825,Z1869,Z1869⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z6888,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z486 74),Z3760,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R Z1333 u10 10),Z5132,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2035 48),Z6108,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u55 (R Z2810 u51 51) 55),Z7093,(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩⟩,⟨⟨Z657,Z3985,Z657,Z657⟩,⟨(R u96 Z1452 96),Z5280,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2228,Z6442,Z2228,Z2228⟩,⟨Z3105,Z7371,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3378,Z7605,(R Z162 u3 3)⟩,⟨Z941,Z4754,Z941,Z941⟩,⟨(R u96 Z1649 96),Z5624,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2390 112),Z6732,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z320,Z3569,Z7795,Z320⟩,⟨Z1191,Z4973,Z1191,Z1191⟩,⟨Z1906,Z5865,Z1906,Z1906⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6947 u21 21) u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z518,Z3813,Z518,Z518⟩,⟨Z1355,Z5167,Z1355,Z1355⟩,⟨(R u112 Z2073 112),Z6158,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2959,Z7127,Z2959,Z2959⟩⟩,⟨⟨Z695,Z4205,Z695,Z695⟩,⟨Z1508,Z5311,Z1508,Z1508⟩,⟨(R u48 Z2254 48),(R (R Z6466 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3163,(R (R Z7427 u21 21) u85 85),Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3430,(R (R Z7657 u21 21) u85 85),(R u1 Z195 1)⟩,⟨Z1010,Z4807,Z1010,Z1010⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5695,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2434 112),Z6797,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z353,Z3642,Z353,Z353⟩,⟨(R u96 Z1229 96),Z5056,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u98 Z1957 98),(R (R Z5982 u21 21) u85 85),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u49 Z2698 49),(R (R Z6980 u21 21) u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R Z559 u67 67),Z3848,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1397,Z5217,Z1397,Z1397⟩,⟨(R (R Z2135 u97 97) u121 121),Z6292,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3005,(R (R Z7295 u21 21) u85 85),Z3005,Z3005⟩⟩,⟨⟨Z741,Z4407,Z741,Z741⟩,⟨(R u32 Z1534 32),Z5417,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2302,(R (R Z6490 u21 21) u85 85),Z2302,Z2302⟩,⟨Z3208,Z7495,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z261,Z3460,(R (R Z7676 u21 21) u85 85),Z261⟩,⟨Z1036,Z4875,Z1036,Z1036⟩,⟨Z1827,Z5745,Z1827,Z1827⟩,⟨(R u112 Z2474 112),(R (R Z6828 u21 21) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z398,Z3672,Z398,Z398⟩,⟨Z1283,Z5072,Z1283,Z1283⟩,⟨(R u55 Z1996 55),Z6044,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z7056 u21 21) u85 85),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z621,Z3868,Z621,Z621⟩,⟨(R u32 Z1414 32),Z5254,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u98 (R u74 Z2180 74) 98),(R (R Z6355 u21 21) u85 85),(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,⟨(R u115 Z3045 115),(R (R Z7335 u21 21) u85 85),(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨Z771,Z4627,Z771,Z771⟩,⟨(R u32 Z1576 32),Z5508,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2333,Z6592,Z2333,Z2333⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7520,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3335,(R (R Z7573 u21 21) u85 85),(R u1 Z41 1)⟩,⟨Z897,Z4733,Z897,Z897⟩,⟨(R u32 Z1632 32),Z5564,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2362 48),Z6672,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨(R Z294 u66 66),Z3515,Z7726,(R Z294 u66 66)⟩,⟨(R Z1144 u85 85),Z4927,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1881,Z5830,Z1881,Z1881⟩,⟨(R u115 (R u113 Z2615 113) 115),Z6893,(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩⟩,⟨⟨(R u74 Z492 74),Z3764,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1338,Z5139,Z1338,Z1338⟩,⟨(R u48 Z2044 48),(R (R Z6122 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u55 Z2847 55),(R (R Z7109 u21 21) u85 85),(R u55 Z2847 55),(R u55 Z2847 55)⟩⟩,⟨⟨Z663,Z4017,Z663,Z663⟩,⟨Z1466,Z5288,Z1466,Z1466⟩,⟨Z2234,(R (R Z6449 u21 21) u85 85),Z2234,Z2234⟩,⟨Z3120,Z7391,Z3120,Z3120⟩⟩⟩,⟨⟨⟨(R Z166 u3 3),Z3386,(R (R Z7634 u21 21) u85 85),(R Z166 u3 3)⟩,⟨Z967,Z4762,Z967,Z967⟩,⟨(R u96 Z1653 96),Z5658,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2405 48),Z6740,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R Z326 u3 3),Z3579,Z7801,(R Z326 u3 3)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5001,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R (R Z1920 u97 97) u117 117),Z5872,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u115 Z2662 115),Z6952,(R u115 Z2662 115),(R u115 Z2662 115)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3823,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1371,Z5184,Z1371,Z1371⟩,⟨Z2084,Z6244,Z2084,Z2084⟩,⟨(R (R Z2970 u50 50) u57 57),Z7143,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z704 74),Z4241,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1515,Z5336,Z1515,Z1515⟩,⟨(R u48 Z2261 48),(R (R Z6472 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3180,(R (R Z7432 u21 21) u85 85),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3436,(R (R Z7661 u21 21) u85 85),(R u1 Z207 1)⟩,⟨Z1017,Z4818,Z1017,Z1017⟩,⟨Z1770,Z5704,Z1770,Z1770⟩,⟨Z2453,(R (R Z6806 u21 21) u85 85),Z2453,Z2453⟩⟩,⟨⟨Z359,Z3649,Z359,Z359⟩,⟨(R u96 Z1238 96),Z5060,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u98 Z1963 98),Z5998,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2748,Z7002,Z2748,Z2748⟩⟩,⟨⟨(R Z564 u67 67),Z3855,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1401,Z5226,Z1401,Z1401⟩,⟨(R (R Z2162 u10 10) u34 34),Z6308,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7308 u21 21) u85 85),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z746,Z4419,Z746,Z746⟩,⟨(R u96 Z1548 96),Z5430,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2311,Z6502,Z2311,Z2311⟩,⟨(R u55 Z3228 55),(R (R Z7503 u21 21) u85 85),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩⟩,⟨⟨⟨Z267,Z3488,(R (R Z7681 u21 21) u85 85),Z267⟩,⟨Z1040,Z4900,Z1040,Z1040⟩,⟨(R Z1844 u34 34),Z5760,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u112 Z2478 112),Z6837,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z404,Z3701,Z404,Z404⟩,⟨(R (R Z1304 u81 81) u121 121),Z5094,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨Z2010,(R (R Z6054 u21 21) u85 85),Z2010,Z2010⟩,⟨(R Z2786 u114 114),Z7062,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z632,Z3874,Z632,Z632⟩,⟨(R u32 Z1424 32),Z5260,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2200,(R (R Z6402 u21 21) u85 85),Z2200,Z2200⟩,⟨Z3055,(R (R Z7340 u21 21) u85 85),Z3055,Z3055⟩⟩,⟨⟨Z775,Z4637,Z775,Z775⟩,⟨(R u32 Z1580 32),Z5526,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2339,Z6602,Z2339,Z2339⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7539,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨Z154,Z3351,Z7581,Z154⟩,⟨(R Z908 u50 50),Z4739,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u32 Z1638 32),Z5576,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2376 112),Z6704,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z300,Z3553,Z7775,Z300⟩,⟨Z1148,Z4932,Z1148,Z1148⟩,⟨Z1891,Z5836,Z1891,Z1891⟩,⟨Z2628,(R (R Z6920 u21 21) u85 85),Z2628,Z2628⟩⟩,⟨⟨(R u74 Z501 74),Z3771,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1342,Z5144,Z1342,Z1342⟩,⟨(R u48 Z2050 48),Z6136,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2879,(R (R Z7113 u21 21) u85 85),Z2879,Z2879⟩⟩,⟨⟨Z667,Z4047,Z667,Z667⟩,⟨Z1485,Z5299,Z1485,Z1485⟩,⟨Z2238,(R (R Z6457 u21 21) u85 85),Z2238,Z2238⟩,⟨(R Z3131 u57 57),Z7405,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩⟩,⟨⟨⟨Z187,Z3394,(R (R Z7638 u21 21) u85 85),Z187⟩,⟨(R (R Z983 u67 67) u81 81),Z4773,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1657 96),Z5668,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2410 48),Z6766,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z335,Z3613,Z7811,Z335⟩,⟨(R u32 Z1209 32),Z5030,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1934,Z5943,Z1934,Z1934⟩,⟨Z2673,Z6964,Z2673,Z2673⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3827,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1380,Z5191,Z1380,Z1380⟩,⟨(R (R Z2109 u9 9) u57 57),Z6252,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2988,Z7151,Z2988,Z2988⟩⟩,⟨⟨Z721,Z4281,Z721,Z721⟩,⟨(R u32 Z1520 32),Z5359,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2275 112),(R (R Z6476 u21 21) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3189,Z7459,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3445,(R (R Z7666 u21 21) u85 85),(R u65 Z227 65)⟩,⟨Z1023,Z4841,Z1023,Z1023⟩,⟨(R (R Z1789 u3 3) u51 51),Z5720,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2461 48),(R (R Z6818 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z377,Z3656,Z377,Z377⟩,⟨(R u96 Z1245 96),Z5064,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1974,Z6008,Z1974,Z1974⟩,⟨(R Z2755 u50 50),Z7011,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨(R Z591 u10 10),Z3859,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1406,Z5231,Z1406,Z1406⟩,⟨(R u74 Z2169 74),Z6328,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3031,Z7315,Z3031,Z3031⟩⟩,⟨⟨Z761,Z4497,Z761,Z761⟩,⟨(R u96 Z1558 96),Z5469,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2315,Z6526,Z2315,Z2315⟩,⟨Z3253,(R (R Z7507 u21 21) u85 85),Z3253,Z3253⟩⟩⟩,⟨⟨⟨Z272,Z3495,Z7697,Z272⟩,⟨Z1113,Z4906,Z1113,Z1113⟩,⟨(R u98 Z1848 98),Z5788,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u112 Z2482 112),Z6857,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3708,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1309,Z5104,Z1309,Z1309⟩,⟨Z2021,Z6070,Z2021,Z2021⟩,⟨(R u55 Z2795 55),Z7073,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨(R Z639 u9 9),Z3878,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1431 32),Z5264,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2208,Z6414,Z2208,Z2208⟩,⟨Z3080,Z7345,Z3080,Z3080⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4647,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1600 96),Z5537,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2343,Z6620,Z2343,Z2343⟩,⟨Z3319,Z7545,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3324,Z7556,(R u1 Z13 1)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4711,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1605 96),Z5545,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2349 48),Z6648,(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨Z281,Z3503,Z7706,Z281⟩,⟨Z1133,Z4913,Z1133,Z1133⟩,⟨(R u98 Z1858 98),Z5815,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u49 Z2500 49),Z6883,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3756,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1329,Z5116,Z1329,Z1329⟩,⟨(R Z2028 u119 119),Z6092,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u55 Z2807 55),Z7088,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z650,Z3885,Z650,Z650⟩,⟨(R u96 Z1446 96),Z5272,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2224,Z6424,Z2224,Z2224⟩,⟨Z3101,Z7364,Z3101,Z3101⟩⟩⟩,⟨⟨⟨Z159,Z3372,Z7602,Z159⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4746,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1646 96),Z5586,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2387 112),Z6720,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z314,Z3561,Z7781,Z314⟩,⟨(R u55 Z1167 55),Z4940,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z1897,Z5859,Z1897,Z1897⟩,⟨(R (R Z2649 u50 50) u51 51),Z6937,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z3799,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u74 Z1350 74),Z5157,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2067 112),Z6148,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2892,Z7120,Z2892,Z2892⟩⟩,⟨⟨Z679,Z4147,Z679,Z679⟩,⟨Z1502,Z5305,Z1502,Z1502⟩,⟨(R u48 Z2247 48),(R (R Z6463 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z7423 u21 21) u85 85),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3425,(R (R Z7653 u21 21) u85 85),(R Z192 u67 67)⟩,⟨Z993,Z4787,Z993,Z993⟩,⟨(R u98 Z1749 98),Z5683,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2431 112),Z6792,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R Z349 u67 67),Z3618,Z7826,(R Z349 u67 67)⟩,⟨(R u32 Z1218 32),Z5048,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1953,Z5966,Z1953,Z1953⟩,⟨(R u49 Z2687 49),(R (R Z6976 u21 21) u85 85),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z545,Z3832,Z545,Z545⟩,⟨Z1390,Z5211,Z1390,Z1390⟩,⟨(R Z2131 u97 97),Z6282,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R (R Z2997 u114 114) u121 121),Z7157,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z738,Z4389,Z738,Z738⟩,⟨(R u32 Z1531 32),Z5389,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2286 112),(R (R Z6486 u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3205,(R (R Z7489 u21 21) u85 85),Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z247,Z3454,(R (R Z7672 u21 21) u85 85),Z247⟩,⟨Z1030,Z4863,Z1030,Z1030⟩,⟨(R u115 Z1808 115),Z5733,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u48 Z2471 48),(R (R Z6824 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z386,Z3666,Z386,Z386⟩,⟨(R (R Z1279 u9 9) u57 57),Z5069,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z1990,Z6026,Z1990,Z1990⟩,⟨Z2775,Z7020,Z2775,Z2775⟩⟩,⟨⟨(R u74 Z606 74),Z3864,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1411,Z5250,Z1411,Z1411⟩,⟨(R u98 (R u74 Z2177 74) 98),Z6348,(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,⟨(R u115 Z3042 115),Z7330,(R u115 Z3042 115),(R u115 Z3042 115)⟩⟩,⟨⟨Z767,Z4575,Z767,Z767⟩,⟨(R u32 Z1573 32),Z5503,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2329,Z6574,Z2329,Z2329⟩,⟨Z3264,Z7514,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z3328,(R (R Z7570 u21 21) u85 85),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨Z883,Z4723,Z883,Z883⟩,⟨Z1624,Z5561,Z1624,Z1624⟩,⟨(R u48 Z2359 48),Z6666,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨Z288,Z3509,Z7712,Z288⟩,⟨Z1140,Z4923,Z1140,Z1140⟩,⟨Z1871,Z5827,Z1871,Z1871⟩,⟨(R u115 (R u113 Z2603 113) 115),(R (R Z6889 u21 21) u85 85),(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩⟩,⟨⟨(R u74 Z488 74),Z3761,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1335,Z5133,Z1335,Z1335⟩,⟨(R u48 Z2038 48),Z6110,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u55 (R Z2813 u51 51) 55),(R (R Z7095 u21 21) u85 85),(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩⟩,⟨⟨Z658,Z3987,Z658,Z658⟩,⟨(R u96 Z1456 96),Z5284,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2230,Z6444,Z2230,Z2230⟩,⟨Z3108,Z7372,Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3382,Z7613,(R Z163 u3 3)⟩,⟨(R (R Z959 u3 3) u51 51),Z4757,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u96 Z1650 96),Z5649,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2402 48),(R (R Z6736 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R Z321 u3 3),Z3572,Z7797,(R Z321 u3 3)⟩,⟨(R Z1195 u85 85),Z4996,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1912,Z5867,Z1912,Z1912⟩,⟨(R u115 Z2659 115),Z6948,(R u115 Z2659 115),(R u115 Z2659 115)⟩⟩,⟨⟨Z519,Z3817,Z519,Z519⟩,⟨Z1360,Z5173,Z1360,Z1360⟩,⟨(R u112 Z2074 112),Z6160,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2962,Z7137,Z2962,Z2962⟩⟩,⟨⟨(R Z697 u10 10),Z4211,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1511,Z5312,Z1511,Z1511⟩,⟨(R u48 Z2255 48),(R (R Z6468 u21 21) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3175,(R (R Z7428 u21 21) u85 85),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3432,(R (R Z7658 u21 21) u85 85),(R u1 Z199 1)⟩,⟨Z1014,Z4812,Z1014,Z1014⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5697,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2435 112),Z6798,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z354,Z3644,Z354,Z354⟩,⟨(R u96 Z1232 96),Z5057,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1959,(R (R Z5984 u21 21) u85 85),Z1959,Z1959⟩,⟨Z2734,(R (R Z6981 u21 21) u85 85),Z2734,Z2734⟩⟩,⟨⟨(R Z560 u67 67),Z3849,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1398,Z5223,Z1398,Z1398⟩,⟨Z2136,(R (R Z6301 u21 21) u85 85),Z2136,Z2136⟩,⟨Z3006,Z7298,Z3006,Z3006⟩⟩,⟨⟨Z742,Z4409,Z742,Z742⟩,⟨(R u32 Z1535 32),Z5422,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2304,(R (R Z6491 u21 21) u85 85),Z2304,Z2304⟩,⟨Z3210,Z7496,Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z262,Z3462,(R (R Z7677 u21 21) u85 85),Z262⟩,⟨Z1037,Z4878,Z1037,Z1037⟩,⟨Z1828,Z5746,Z1828,Z1828⟩,⟨(R u112 Z2475 112),Z6830,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z400,Z3675,Z400,Z400⟩,⟨Z1286,Z5077,Z1286,Z1286⟩,⟨(R u55 Z1997 55),Z6046,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R (R Z2782 u114 114) u117 117),Z7059,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z622,Z3869,Z622,Z622⟩,⟨(R u32 Z1418 32),Z5257,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u98 (R u74 Z2182 74) 98),(R (R Z6356 u21 21) u85 85),(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,⟨(R Z3048 u121 121),(R (R Z7336 u21 21) u85 85),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z772,Z4631,Z772,Z772⟩,⟨(R u32 Z1577 32),Z5513,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2335,Z6594,Z2335,Z2335⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7532,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3337,(R (R Z7575 u21 21) u85 85),Z141⟩,⟨(R Z905 u50 50),Z4734,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u32 Z1633 32),Z5565,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2363 48),Z6680,(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨(R Z295 u66 66),Z3528,Z7769,(R Z295 u66 66)⟩,⟨(R Z1145 u85 85),Z4929,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1885,Z5831,Z1885,Z1885⟩,⟨(R u115 (R u113 Z2616 113) 115),Z6895,(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩⟩,⟨⟨(R u74 Z495 74),Z3765,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u74 Z1339 74),Z5141,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u48 Z2045 48),(R (R Z6124 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2853,(R (R Z7110 u21 21) u85 85),Z2853,Z2853⟩⟩,⟨⟨Z664,Z4033,Z664,Z664⟩,⟨Z1472,Z5289,Z1472,Z1472⟩,⟨Z2235,(R (R Z6450 u21 21) u85 85),Z2235,Z2235⟩,⟨Z3121,(R (R Z7399 u21 21) u85 85),Z3121,Z3121⟩⟩⟩,⟨⟨⟨Z184,Z3388,(R (R Z7635 u21 21) u85 85),Z184⟩,⟨(R u115 Z969 115),Z4763,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨(R u96 Z1654 96),Z5659,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2406 48),Z6741,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z328,Z3589,Z7802,Z328⟩,⟨(R Z1199 u119 119),Z5007,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R Z1922 u97 97) u117 117),Z5879,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u115 Z2664 115),Z6953,(R u115 Z2664 115),(R u115 Z2664 115)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3824,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1374,Z5185,Z1374,Z1374⟩,⟨(R Z2105 u9 9),(R (R Z6245 u21 21) u85 85),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7145,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z706,Z4249,Z706,Z706⟩,⟨(R Z1516 u85 85),Z5352,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2269 112),(R (R Z6473 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3181,(R (R Z7433 u21 21) u85 85),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3437,(R (R Z7662 u21 21) u85 85),(R u1 Z212 1)⟩,⟨Z1018,Z4820,Z1018,Z1018⟩,⟨(R Z1786 u51 51),Z5706,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u48 Z2456 48),Z6807,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z360,Z3651,Z360,Z360⟩,⟨(R u96 Z1241 96),Z5061,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u98 Z1967 98),Z6002,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2749,Z7007,Z2749,Z2749⟩⟩,⟨⟨Z565,Z3856,Z565,Z565⟩,⟨Z1402,Z5227,Z1402,Z1402⟩,⟨(R u98 Z2164 98),Z6314,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7309,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z747,Z4445,Z747,Z747⟩,⟨(R u96 Z1549 96),Z5448,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2312,Z6506,Z2312,Z2312⟩,⟨Z3234,(R (R Z7504 u21 21) u85 85),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z268,Z3489,(R (R Z7685 u21 21) u85 85),Z268⟩,⟨Z1041,Z4902,Z1041,Z1041⟩,⟨(R u98 Z1845 98),Z5762,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u112 Z2479 112),Z6849,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z405,Z3703,Z405,Z405⟩,⟨(R (R Z1305 u81 81) u121 121),Z5097,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨Z2014,(R (R Z6056 u21 21) u85 85),Z2014,Z2014⟩,⟨(R u55 Z2789 55),Z7069,(R u55 Z2789 55),(R u55 Z2789 55)⟩⟩,⟨⟨Z633,Z3875,Z633,Z633⟩,⟨(R u32 Z1425 32),Z5261,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2203,(R (R Z6403 u21 21) u85 85),Z2203,Z2203⟩,⟨Z3075,(R (R Z7341 u21 21) u85 85),Z3075,Z3075⟩⟩,⟨⟨Z777,Z4639,Z777,Z777⟩,⟨(R u32 Z1581 32),Z5529,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2340,Z6604,Z2340,Z2340⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7540,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨Z155,Z3352,Z7597,Z155⟩,⟨Z920,Z4742,Z920,Z920⟩,⟨(R u32 Z1642 32),Z5580,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2377 112),Z6708,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z304,Z3555,Z7776,Z304⟩,⟨Z1154,Z4933,Z1154,Z1154⟩,⟨Z1892,Z5837,Z1892,Z1892⟩,⟨Z2645,Z6924,Z2645,Z2645⟩⟩,⟨⟨(R u74 Z504 74),Z3773,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u74 Z1343 74),Z5145,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u112 Z2058 112),Z6138,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2887 u119 119),(R (R Z7115 u21 21) u85 85),(R Z2887 u119 119),(R Z2887 u119 119)⟩⟩,⟨⟨Z668,Z4067,Z668,Z668⟩,⟨(R Z1487 u21 21),Z5300,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨Z2239,(R (R Z6458 u21 21) u85 85),Z2239,Z2239⟩,⟨Z3141,Z7410,Z3141,Z3141⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3395,(R (R Z7640 u21 21) u85 85),(R (R Z188 u66 66) u67 67)⟩,⟨Z989,Z4774,Z989,Z989⟩,⟨(R u96 Z1658 96),Z5669,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2411 48),(R (R Z6767 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z340,Z3614,Z7815,Z340⟩,⟨(R u32 Z1210 32),Z5036,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z1945 u34 34),Z5951,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2674,(R (R Z6971 u21 21) u85 85),Z2674,Z2674⟩⟩,⟨⟨Z539,Z3828,Z539,Z539⟩,⟨Z1381,Z5192,Z1381,Z1381⟩,⟨Z2110,Z6262,Z2110,Z2110⟩,⟨Z2991,Z7152,Z2991,Z2991⟩⟩,⟨⟨Z724,Z4299,Z724,Z724⟩,⟨(R u32 Z1521 32),Z5360,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2279 112),(R (R Z6481 u21 21) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3191,Z7460,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3446,(R (R Z7667 u21 21) u85 85),(R u65 Z231 65)⟩,⟨Z1025,Z4843,Z1025,Z1025⟩,⟨(R (R Z1791 u3 3) u51 51),Z5727,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2462 48),(R (R Z6820 u21 21) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z378,Z3658,Z378,Z378⟩,⟨(R u96 Z1247 96),Z5065,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1977,Z6012,Z1977,Z1977⟩,⟨(R Z2756 u50 50),Z7014,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R u74 Z593 74),Z3860,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1407,Z5236,Z1407,Z1407⟩,⟨(R u98 Z2170 98),Z6330,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3032,Z7318,Z3032,Z3032⟩⟩,⟨⟨Z762,Z4501,Z762,Z762⟩,⟨(R u96 Z1559 96),Z5473,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2316,Z6528,Z2316,Z2316⟩,⟨(R Z3258 u119 119),(R (R Z7509 u21 21) u85 85),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨Z273,Z3496,Z7698,Z273⟩,⟨Z1114,Z4909,Z1114,Z1114⟩,⟨Z1851,Z5792,Z1851,Z1851⟩,⟨(R u112 Z2483 112),Z6863,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3710,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1312,Z5106,Z1312,Z1312⟩,⟨(R Z2024 u119 119),Z6074,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u55 Z2796 55),Z7080,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨(R Z640 u9 9),Z3879,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1432 32),Z5265,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2209,Z6416,Z2209,Z2209⟩,⟨Z3081,Z7346,Z3081,Z3081⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4681,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1601 96),Z5538,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2344,Z6622,Z2344,Z2344⟩,⟨Z3320,Z7546,Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3325,Z7560,(R u1 Z14 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4715,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1606 96),Z5555,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2350 48),Z6650,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z282,Z3505,Z7707,Z282⟩,⟨Z1134,Z4915,Z1134,Z1134⟩,⟨(R u98 Z1859 98),Z5816,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u49 Z2501 49),Z6885,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3758,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1330 u10 10),Z5122,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2029 u119 119),Z6094,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u55 (R Z2808 u51 51) 55),Z7089,(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩⟩,⟨⟨Z652,Z3886,Z652,Z652⟩,⟨(R u96 Z1450 96),Z5277,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2225,Z6428,Z2225,Z2225⟩,⟨Z3103,Z7365,Z3103,Z3103⟩⟩⟩,⟨⟨⟨Z160,Z3373,Z7603,Z160⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4748,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1647 96),Z5597,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2388 112),Z6722,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z315,Z3564,Z7789,Z315⟩,⟨(R u55 Z1168 55),Z4957,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨Z1899,Z5861,Z1899,Z1899⟩,⟨(R (R Z2650 u50 50) u51 51),Z6939,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3800,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u74 Z1352 74),Z5160,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2070 112),Z6150,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2946,Z7121,Z2946,Z2946⟩⟩,⟨⟨Z680,Z4171,Z680,Z680⟩,⟨Z1504,Z5306,Z1504,Z1504⟩,⟨(R u48 Z2248 48),(R (R Z6464 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R Z7425 u21 21) u85 85),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3427,(R (R Z7654 u21 21) u85 85),(R Z193 u66 66)⟩,⟨Z999,Z4799,Z999,Z999⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5692,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2432 112),(R (R Z6794 u21 21) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R Z351 u67 67),Z3619,Z7831,(R Z351 u67 67)⟩,⟨(R u32 Z1219 32),Z5053,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u98 Z1955 98),Z5974,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u55 (R u49 Z2692 49) 55),(R (R Z6977 u21 21) u85 85),(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩⟩,⟨⟨Z548,Z3842,Z548,Z548⟩,⟨Z1394,Z5213,Z1394,Z1394⟩,⟨(R (R Z2133 u97 97) u121 121),Z6284,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨(R Z2998 u114 114),Z7158,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z739,Z4391,Z739,Z739⟩,⟨(R u32 Z1532 32),Z5407,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2287 112),(R (R Z6488 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3206,Z7490,Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z258,Z3455,(R (R Z7673 u21 21) u85 85),Z258⟩,⟨Z1031,Z4868,Z1031,Z1031⟩,⟨(R (R Z1813 u67 67) u97 97),Z5743,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2472 112),(R (R Z6826 u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z391,Z3668,Z391,Z391⟩,⟨(R (R Z1280 u9 9) u57 57),Z5070,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z1992,Z6032,Z1992,Z1992⟩,⟨Z2776,Z7021,Z2776,Z2776⟩⟩,⟨⟨Z616,Z3866,Z616,Z616⟩,⟨Z1412,Z5252,Z1412,Z1412⟩,⟨(R u74 Z2178 74),(R (R Z6353 u21 21) u85 85),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R u115 Z3043 115),(R (R Z7332 u21 21) u85 85),(R u115 Z3043 115),(R u115 Z3043 115)⟩⟩,⟨⟨Z768,Z4579,Z768,Z768⟩,⟨(R u32 Z1574 32),Z5505,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2331,Z6580,Z2331,Z2331⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7515,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3331,(R (R Z7571 u21 21) u85 85),(R u1 Z36 1)⟩,⟨Z894,Z4725,Z894,Z894⟩,⟨(R u32 Z1628 32),Z5562,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2360 48),Z6668,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z289,Z3510,Z7713,Z289⟩,⟨(R Z1142 u85 85),Z4924,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1873,Z5828,Z1873,Z1873⟩,⟨(R u115 (R u113 Z2604 113) 115),Z6890,(R u115 (R u113 Z2604 113) 115),(R u115 (R u113 Z2604 113) 115)⟩⟩,⟨⟨(R u74 Z489 74),Z3762,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u74 Z1336 74),Z5137,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u48 Z2039 48),Z6120,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2840,Z7100,Z2840,Z2840⟩⟩,⟨⟨Z659,Z3995,Z659,Z659⟩,⟨(R u96 Z1457 96),Z5286,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2232,Z6446,Z2232,Z2232⟩,⟨Z3109,Z7375,Z3109,Z3109⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3384,Z7615,(R Z164 u3 3)⟩,⟨(R (R Z960 u3 3) u51 51),Z4758,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u96 Z1651 96),Z5651,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2403 48),Z6737,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R Z322 u3 3),Z3574,Z7798,(R Z322 u3 3)⟩,⟨(R (R Z1196 u85 85) u119 119),Z4998,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R (R Z1918 u97 97) u117 117),Z5870,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u115 Z2660 115),Z6950,(R u115 Z2660 115),(R u115 Z2660 115)⟩⟩,⟨⟨Z522,Z3820,Z522,Z522⟩,⟨Z1362,Z5178,Z1362,Z1362⟩,⟨(R u112 Z2076 112),Z6162,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2965,Z7138,Z2965,Z2965⟩⟩,⟨⟨(R u74 Z702 74),Z4237,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R Z1513 u85 85),Z5323,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u48 Z2259 48),(R (R Z6469 u21 21) u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3176,(R (R Z7429 u21 21) u85 85),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3433,(R (R Z7659 u21 21) u85 85),(R u1 Z201 1)⟩,⟨Z1015,Z4816,Z1015,Z1015⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5701,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2436 112),Z6799,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z356,Z3645,Z356,Z356⟩,⟨(R u96 Z1235 96),Z5058,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1960,Z5986,Z1960,Z1960⟩,⟨Z2736,Z6983,Z2736,Z2736⟩⟩,⟨⟨(R Z562 u67 67),Z3852,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1399,Z5224,Z1399,Z1399⟩,⟨(R (R Z2158 u10 10) u34 34),(R (R Z6302 u21 21) u85 85),(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨Z3009,Z7299,Z3009,Z3009⟩⟩,⟨⟨Z743,Z4411,Z743,Z743⟩,⟨(R u96 Z1546 96),Z5427,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2305,(R (R Z6492 u21 21) u85 85),Z2305,Z2305⟩,⟨Z3211,Z7499,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z263,Z3463,(R (R Z7679 u21 21) u85 85),Z263⟩,⟨Z1038,Z4879,Z1038,Z1038⟩,⟨(R Z1839 u34 34),Z5749,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u112 Z2476 112),Z6831,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z401,Z3677,Z401,Z401⟩,⟨(R Z1301 u81 81),Z5083,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2004,Z6050,Z2004,Z2004⟩,⟨(R (R Z2783 u114 114) u117 117),Z7060,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z627,Z3870,Z627,Z627⟩,⟨(R u32 Z1419 32),Z5258,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2189,Z6380,Z2189,Z2189⟩,⟨Z3052,(R (R Z7337 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z773,Z4633,Z773,Z773⟩,⟨(R u32 Z1578 32),Z5521,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2337,Z6598,Z2337,Z2337⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7533,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3339,(R (R Z7576 u21 21) u85 85),Z152⟩,⟨(R Z906 u50 50),Z4736,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u32 Z1634 32),Z5573,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2364 48),Z6682,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨(R Z298 u66 66),Z3531,Z7770,(R Z298 u66 66)⟩,⟨(R Z1146 u85 85),Z4930,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1886,Z5833,Z1886,Z1886⟩,⟨(R u115 (R u113 Z2617 113) 115),Z6899,(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩⟩,⟨⟨(R u74 Z497 74),Z3767,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1340,Z5142,Z1340,Z1340⟩,⟨(R u48 Z2047 48),Z6126,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2866,(R (R Z7111 u21 21) u85 85),Z2866,Z2866⟩⟩,⟨⟨Z665,Z4035,Z665,Z665⟩,⟨Z1476,Z5293,Z1476,Z1476⟩,⟨Z2236,(R (R Z6451 u21 21) u85 85),Z2236,Z2236⟩,⟨(R Z3126 u57 57),Z7403,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩⟩,⟨⟨⟨Z185,Z3392,(R (R Z7636 u21 21) u85 85),Z185⟩,⟨(R u115 Z971 115),Z4767,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R u96 Z1655 96),Z5660,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2407 48),Z6742,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z329,Z3591,Z7803,Z329⟩,⟨(R (R Z1200 u85 85) u119 119),Z5023,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R (R Z1923 u97 97) u117 117),Z5930,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z2671,(R (R Z6959 u21 21) u85 85),Z2671,Z2671⟩⟩,⟨⟨(R Z535 u9 9),Z3825,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨Z1375,Z5186,Z1375,Z1375⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z6246 u21 21) u85 85),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2984,Z7146,Z2984,Z2984⟩⟩,⟨⟨(R u74 Z714 74),Z4259,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R Z1517 u85 85),Z5353,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u112 Z2273 112),(R (R Z6474 u21 21) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3182,Z7453,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3439,(R (R Z7664 u21 21) u85 85),(R u65 Z221 65)⟩,⟨Z1019,Z4821,Z1019,Z1019⟩,⟨(R Z1787 u3 3),Z5707,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2457 48),Z6809,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z366,Z3653,Z366,Z366⟩,⟨(R u96 Z1242 96),Z5062,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u98 Z1968 98),Z6004,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2750,Z7009,Z2750,Z2750⟩⟩,⟨⟨(R Z588 u10 10),Z3857,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1403,Z5229,Z1403,Z1403⟩,⟨(R u74 Z2166 74),Z6318,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7311,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z748,Z4457,Z748,Z748⟩,⟨(R u96 Z1556 96),Z5453,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2313,Z6510,Z2313,Z2313⟩,⟨Z3249,(R (R Z7505 u21 21) u85 85),Z3249,Z3249⟩⟩⟩,⟨⟨⟨Z269,Z3491,(R (R Z7686 u21 21) u85 85),Z269⟩,⟨Z1095,Z4903,Z1095,Z1095⟩,⟨(R u98 Z1846 98),Z5767,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u112 Z2480 112),Z6853,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3704,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R (R Z1306 u81 81) u121 121),Z5100,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨Z2016,Z6058,Z2016,Z2016⟩,⟨(R u55 Z2790 55),(R (R Z7070 u21 21) u85 85),(R u55 Z2790 55),(R u55 Z2790 55)⟩⟩,⟨⟨Z634,Z3876,Z634,Z634⟩,⟨(R u32 Z1426 32),Z5262,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2204,(R (R Z6404 u21 21) u85 85),Z2204,Z2204⟩,⟨Z3077,(R (R Z7342 u21 21) u85 85),Z3077,Z3077⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4643,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1582 32),Z5531,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2341,Z6606,Z2341,Z2341⟩,⟨Z3317,Z7541,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨Z156,Z3353,Z7598,Z156⟩,⟨(R (R Z930 u66 66) u81 81),Z4743,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1643 96),Z5582,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2378 112),Z6710,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z308,Z3557,Z7777,Z308⟩,⟨(R u55 Z1155 55),Z4934,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨Z1893,Z5849,Z1893,Z1893⟩,⟨Z2646,Z6930,Z2646,Z2646⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3774,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u74 Z1347 74),Z5146,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2061 112),Z6140,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2888 u119 119),(R (R Z7116 u21 21) u85 85),(R Z2888 u119 119),(R Z2888 u119 119)⟩⟩,⟨⟨Z669,Z4109,Z669,Z669⟩,⟨(R Z1490 u21 21),Z5302,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2240,(R (R Z6460 u21 21) u85 85),Z2240,Z2240⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z7411 u21 21) u85 85),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3397,(R (R Z7641 u21 21) u85 85),(R (R Z189 u66 66) u67 67)⟩,⟨Z990,Z4775,Z990,Z990⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5671,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2428 112),Z6771,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z341,Z3615,Z7821,Z341⟩,⟨(R u32 Z1212 32),Z5043,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1948,Z5954,Z1948,Z1948⟩,⟨(R Z2680 u114 114),(R (R Z6973 u21 21) u85 85),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z541,Z3829,Z541,Z541⟩,⟨Z1385,Z5197,Z1385,Z1385⟩,⟨Z2113,Z6270,Z2113,Z2113⟩,⟨(R (R Z2993 u114 114) u121 121),Z7153,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z735,Z4301,Z735,Z735⟩,⟨(R u32 Z1522 32),Z5362,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2280 112),(R (R Z6482 u21 21) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3192,Z7463,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3447,(R (R Z7668 u21 21) u85 85),(R u65 Z233 65)⟩,⟨Z1027,Z4848,Z1027,Z1027⟩,⟨Z1796,Z5728,Z1796,Z1796⟩,⟨(R u48 Z2465 48),(R (R Z6821 u21 21) u85 85),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z379,Z3660,Z379,Z379⟩,⟨Z1254,Z5066,Z1254,Z1254⟩,⟨Z1978,Z6018,Z1978,Z1978⟩,⟨(R Z2757 u50 50),Z7015,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R u74 Z594 74),Z3861,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1408,Z5241,Z1408,Z1408⟩,⟨(R u98 (R u74 Z2171 74) 98),Z6340,(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,⟨(R u115 Z3033 115),(R (R Z7320 u21 21) u85 85),(R u115 Z3033 115),(R u115 Z3033 115)⟩⟩,⟨⟨Z763,Z4509,Z763,Z763⟩,⟨(R u96 Z1560 96),Z5480,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2319,Z6532,Z2319,Z2319⟩,⟨Z3260,(R (R Z7510 u21 21) u85 85),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z275,Z3498,Z7700,Z275⟩,⟨(R Z1116 u21 21),Z4910,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1853,Z5794,Z1853,Z1853⟩,⟨(R u112 Z2484 112),Z6864,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u65 Z443 65),Z3715,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1316,Z5107,Z1316,Z1316⟩,⟨Z2025,Z6076,Z2025,Z2025⟩,⟨(R u55 Z2797 55),(R (R Z7083 u21 21) u85 85),(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨(R Z644 u9 9),Z3880,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1440 96),Z5266,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2214,Z6418,Z2214,Z2214⟩,⟨Z3092,Z7351,Z3092,Z3092⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4695,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1602 96),Z5540,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2345,Z6632,Z2345,Z2345⟩,⟨Z3321,Z7551,Z3321,Z3321⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40589 ok40589)
