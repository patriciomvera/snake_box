import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s40484 : Store4 := (node (node (node (node (node (node (lf 141841429446666) (lf 3490135) (lf 108861986488346) (lf 141841429446666)) (node (lf 828759099802173576) (lf 7822122127965194256400) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 130306155323595) (lf 88520081440780) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727597867061) (lf 9224065668171392303116) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 25840603766799) (lf 3506559) (lf 1108015258624950308) (lf 25840603766799)) (node (lf 64324987412517) (lf 9297870667660967264284) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309248147) (lf 1098966829831716886) (lf 16309248147) (lf 16309248147)) (node (lf 140204713140467) (lf 1071934784022020110) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 100066162573463) (lf 837756396606275614) (lf 135256305746036) (lf 100066162573463)) (node (lf 137451705696443) (lf 837756397881344030) (lf 137451705696443) (lf 137451705696443)) (node (lf 8389369885) (lf 111061479538756) (lf 8389369885) (lf 8389369885)) (node (lf 3260675) (lf 84664811470868) (lf 3260675) (lf 3260675))) (node (node (lf 52228882915351) (lf 954863187500105782) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105533) (lf 1135006070466068532) (lf 2105533) (lf 2105533)) (node (lf 8255266891) (lf 74771354386440) (lf 8255266891) (lf 8255266891)) (node (lf 3162407) (lf 8781343815899115896854) (lf 3162407) (lf 3162407)))) (node (node (node (lf 92918464454789) (lf 3309923) (lf 9002902905366661087258) (lf 92918464454789)) (node (lf 26941189316623) (lf 8855355968876922372112) (lf 26941189316623) (lf 26941189316623)) (node (lf 100948774286038799349235726) (lf 9529729038) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 134705544077493) (lf 135249326424076) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 113261375783055) (lf 1080953530431176720) (lf 891803990382493734) (lf 113261375783055)) (node (lf 65424633258007) (lf 8043591149838238384156) (lf 65424633258007) (lf 65424633258007)) (node (lf 52232641372183) (lf 141300800765988) (lf 52232641372183) (lf 52232641372183)) (node (lf 68727329366077) (lf 129751902421006) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 972878685320454294) (lf 837761900606865448) (lf 1107996566926999602) (lf 972878685320454294)) (node (lf 12685107373) (lf 9371927861033094037534) (lf 12685107373) (lf 12685107373)) (node (lf 14966972575) (lf 1157560357721391178) (lf 14966972575) (lf 14966972575)) (node (lf 3244301) (lf 11140382740) (lf 3244301) (lf 3244301))) (node (node (lf 122606218043535) (lf 1135009371618508858) (lf 122606218043535) (lf 122606218043535)) (node (lf 1630279) (lf 8855355999663247949896) (lf 1630279) (lf 1630279)) (node (lf 132507057627309) (lf 130851011411976) (lf 132507057627309) (lf 132507057627309)) (node (lf 3326259) (lf 9076545764274534137878) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1812062219) (lf 3178869) (lf 557092) (lf 1812062219)) (node (lf 1071961176664227982) (lf 7379454317788934766616) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122609439662223) (lf 1157559254183215118) (lf 122609439662223) (lf 122609439662223)) (node (lf 1144050661371822262) (lf 747675606019375118) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 114910844559503) (lf 927831143637172248) (lf 13288128562) (lf 114910844559503)) (node (lf 3825655861) (lf 8043681221830785957916) (lf 3825655861) (lf 3825655861)) (node (lf 14564368585) (lf 1318962) (lf 14564368585) (lf 14564368585)) (node (lf 115457138711704186634747998) (lf 1071934784022282254) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 10404369013426366930954) (lf 1080958479508570156) (lf 1108019656671526980) (lf 10404369013426366930954)) (node (lf 4228309023) (lf 9150503889449974857772) (lf 4228309023) (lf 4228309023)) (node (lf 2105561) (lf 78074452492296) (lf 2105561) (lf 2105561)) (node (lf 3211543) (lf 16778215444) (lf 3211543) (lf 3211543))) (node (node (lf 1335331) (lf 1135019267223158860) (lf 1335331) (lf 1335331)) (node (lf 114912455614601) (lf 1135039055815114838) (lf 114912455614601) (lf 114912455614601)) (node (lf 13503521126143666798638) (lf 8781541966586139164680) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3227973) (lf 1107967979624480790) (lf 3227973) (lf 3227973)))) (node (node (node (lf 112709673787525) (lf 3219847) (lf 111055641018404) (lf 112709673787525)) (node (lf 11879686313) (lf 9298077831044803428376) (lf 11879686313) (lf 11879686313)) (node (lf 5436448785) (lf 111061479538708) (lf 5436448785) (lf 5436448785)) (node (lf 16712114393) (lf 7305586271203111387150) (lf 16712114393) (lf 16712114393))) (node (node (lf 1243039680132513813) (lf 918823944650850332) (lf 130855172161606) (lf 1243039680132513813)) (node (lf 16711622837) (lf 7379481342685233922078) (lf 16711622837) (lf 16711622837)) (node (lf 138003676356811) (lf 17248927854) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445881518900173848766) (lf 9224434964440348983310) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1286173) (lf 819754099167117364) (lf 9224471046013926146158) (lf 1286173)) (node (lf 516153) (lf 9372026949020989390894) (lf 516153) (lf 516153)) (node (lf 16711983273) (lf 82472499068936) (lf 16711983273) (lf 16711983273)) (node (lf 3391773) (lf 1098987168514752532) (lf 3391773) (lf 3391773))) (node (node (lf 100617059377319) (lf 139648916504662) (lf 100617059377319) (lf 100617059377319)) (node (lf 99740291179273090748661770) (lf 88519813136392) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13577380161132323012656) (lf 5682236762817187397644) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3244363) (lf 9224470997635414523926) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 10872832132) (lf 3318163) (lf 134150754304026) (lf 10872832132)) (node (lf 59927477723173) (lf 7379409277394614468624) (lf 59927477723173) (lf 59927477723173)) (node (lf 129756332400842) (lf 88520081833996) (lf 129756332400842) (lf 129756332400842)) (node (lf 1675407239156768820) (lf 1098955282677268492) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 43432789794827) (lf 734173610343907344) (lf 1126030756914511908) (lf 43432789794827)) (node (lf 64324987297813) (lf 8043537106642709839900) (lf 64324987297813) (lf 64324987297813)) (node (lf 133055538430098) (lf 747686059164614682) (lf 133055538430098) (lf 133055538430098)) (node (lf 140204578660539) (lf 91268994875406) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 31337759301653) (lf 954852741804097566) (lf 130849266237490) (lf 31337759301653)) (node (lf 1548349) (lf 9297996769550045495326) (lf 1548349) (lf 1548349)) (node (lf 8523604059) (lf 141303753916484) (lf 8523604059) (lf 8523604059)) (node (lf 3326211) (lf 909811792090447892) (lf 3326211) (lf 3326211))) (node (node (lf 86440483642843358226989070) (lf 1135007172595253302) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1450145) (lf 9371783759039157452854) (lf 1450145) (lf 1450145)) (node (lf 68726792478765) (lf 1107960283042971656) (lf 68726792478765) (lf 68726792478765)) (node (lf 3309863) (lf 82466727821334) (lf 3309863) (lf 3309863)))) (node (node (node (lf 92919001391241) (lf 3211631) (lf 9003074042152501477402) (lf 92919001391241)) (node (lf 97318524477583) (lf 6862891440528599253016) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967755) (lf 78068681285646) (lf 131405666967755) (lf 131405666967755)) (node (lf 2023543) (lf 1071933684510507020) (lf 2023543) (lf 2023543))) (node (node (lf 9346855575561) (lf 734172511369134104) (lf 1098969576328544294) (lf 9346855575561)) (node (lf 135802102669479) (lf 819740899860201500) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104419557713690646) (lf 141303753916452) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 114852675792889672121417788) (lf 137448483930126) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 17044376608779) (lf 92369916182568) (lf 1108016358136594482) (lf 17044376608779)) (node (lf 12685058205) (lf 8855355982071061905448) (lf 12685058205) (lf 12685058205)) (node (lf 778321) (lf 1157562559026380908) (lf 778321) (lf 778321)) (node (lf 3244303) (lf 1062940778772611092) (lf 3244303) (lf 3244303))) (node (node (lf 8191210140627843104918) (lf 927851485340483656) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1468220762757849154) (lf 9298086866831360507980) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 139104127393965) (lf 74771354501128) (lf 139104127393965) (lf 139104127393965)) (node (lf 3506491) (lf 111060741341206) (lf 3506491) (lf 3506491)))) (node (node (node (lf 15944059559947) (lf 3211639) (lf 15972810788) (lf 15944059559947)) (node (lf 3288719377) (lf 7600842268271616311320) (lf 3288719377) (lf 3288719377)) (node (lf 8191291231262545068174) (lf 10804822036) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2039929) (lf 909805195020632078) (lf 2039929) (lf 2039929))) (node (node (lf 7674638256168252850312) (lf 1116982327987077144) (lf 16375513138) (lf 7674638256168252850312)) (node (lf 3825639465) (lf 8043708243428550230044) (lf 3825639465) (lf 3825639465)) (node (lf 14564270233) (lf 2105412) (lf 14564270233) (lf 14564270233)) (node (lf 115457138711701987074490430) (lf 8707754993589701623822) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 120407194837147) (lf 810743601377476654) (lf 9076861042636729712710) (lf 120407194837147)) (node (lf 8523341855) (lf 9298086849239174463532) (lf 8523341855) (lf 8523341855)) (node (lf 1153043564894748832) (lf 9002650693891923230728) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3375385) (lf 129749620244500) (lf 3375385) (lf 3375385))) (node (node (lf 1368227) (lf 1080977171206242382) (lf 1368227) (lf 1368227)) (node (lf 14564270217) (lf 9372063014101892137072) (lf 14564270217) (lf 14564270217)) (node (lf 140203907735727) (lf 9002920909869565952008) (lf 140203907735727) (lf 140203907735727)) (node (lf 3162439) (lf 1125982378402545686) (lf 3162439) (lf 3162439)))) (node (node (node (lf 95118293049477) (lf 3342715) (lf 137447141310500) (lf 95118293049477)) (node (lf 16174686377) (lf 6346391615862070296604) (lf 16174686377) (lf 16174686377)) (node (lf 14027448525) (lf 137449758998548) (lf 14027448525) (lf 14027448525)) (node (lf 9445854497302812229816) (lf 9002686725987477143566) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 47832447000599) (lf 981874339434151964) (lf 129755928952906) (lf 47832447000599)) (node (lf 1531963) (lf 7379508364282998194206) (lf 1531963) (lf 1531963)) (node (lf 16846119067) (lf 16510099574) (lf 16846119067) (lf 16846119067)) (node (lf 1056889) (lf 9076897040647423164430) (lf 1056889) (lf 1056889))) (node (node (lf 51129237069837) (lf 918833290969448500) (lf 51129237069837) (lf 51129237069837)) (node (lf 466993) (lf 819754093999734836) (lf 466993) (lf 466993)) (node (lf 16174882985) (lf 8707538817509052563464) (lf 16174882985) (lf 16174882985)) (node (lf 3359007) (lf 1098989367538040852) (lf 3359007) (lf 3359007))) (node (node (lf 100067236438178) (lf 1144046257687216240) (lf 100067236438178) (lf 100067236438178)) (node (lf 13826097355) (lf 9127862280) (lf 13826097355) (lf 13826097355)) (node (lf 16175194321) (lf 8781289767206029213708) (lf 16175194321) (lf 16175194321)) (node (lf 3391821) (lf 909811792090529818) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 22541666230281) (lf 3473761) (lf 891797393312727066) (lf 22541666230281)) (node (lf 130304007577741) (lf 7379481334988652527632) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 1098966829160628236) (lf 1695823) (lf 1695823)) (node (lf 139104664576181) (lf 9076545758776975998988) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9961593105863934074890) (lf 810737552788455440) (lf 108862791794726) (lf 9961593105863934074890)) (node (lf 16376070325) (lf 8043555121041219354652) (lf 16376070325) (lf 16376070325)) (node (lf 51132995510293) (lf 88521021358106) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135045111048782010) (lf 8781397854696597929998) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 84628054252200188107210772) (lf 1080953531370700830) (lf 909835981346619442) (lf 84628054252200188107210772)) (node (lf 8389107771) (lf 8043699237328807100446) (lf 8389107771) (lf 8389107771)) (node (lf 6376054815) (lf 1071965570347876385) (lf 6376054815) (lf 6376054815)) (node (lf 3514795) (lf 91262015537172) (lf 3514795) (lf 3514795))) (node (node (lf 86441664369572614550765582) (lf 927843788759089210) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 565315) (lf 8043708259921224646714) (lf 565315) (lf 565315)) (node (lf 62129722466349) (lf 7305658325498614562824) (lf 62129722466349) (lf 62129722466349)) (node (lf 3522857) (lf 1071939182068531222) (lf 3522857) (lf 3522857)))) (node (node (node (lf 756688309946753156) (lf 3342703) (lf 9224443978236673507354) (lf 756688309946753156)) (node (lf 131404458746023) (lf 9297861658262689251352) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405666967695) (lf 141296774184974) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826975031351) (lf 8781541968785162420236) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 82209907356971112272592904) (lf 783715955561054232) (lf 8781559997477323096102) (lf 82209907356971112272592904)) (node (lf 135802505322647) (lf 7600896313666168111132) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973401673) (lf 11141390374) (lf 5973401673) (lf 5973401673)) (node (lf 139105067180221) (lf 1062927584633176078) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 50029725442059) (lf 783720904101576748) (lf 1126035154961088562) (lf 50029725442059)) (node (lf 16980091037) (lf 8855220876281263800364) (lf 16980091037) (lf 16980091037)) (node (lf 1056857) (lf 1157562559697469558) (lf 1056857) (lf 1056857)) (node (lf 3457297) (lf 409620) (lf 3457297) (lf 3457297))) (node (node (lf 270367) (lf 1135017068199903304) (lf 270367) (lf 270367)) (node (lf 1687751) (lf 9298239989218691383372) (lf 1687751) (lf 1687751)) (node (lf 1135039063399170220) (lf 1107960283043086344) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3408193) (lf 135249997512726) (lf 3408193) (lf 3408193)))) (node (node (node (lf 24740957921293) (lf 3375481) (lf 4563812388) (lf 24740957921293)) (node (lf 7583703085) (lf 810731501582188568) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092016033906830) (lf 1318932) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13872528070710259515448) (lf 1107963581577723918) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1269907) (lf 756694358065217564) (lf 13556596804) (lf 1269907)) (node (lf 8120639529) (lf 9150566931048665137180) (lf 8120639529) (lf 8120639529)) (node (lf 67626206978075) (lf 13556596769) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204578824383) (lf 8707773007988211138574) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 102815008776339) (lf 918829992434565166) (lf 9224444004624952574026) (lf 102815008776339)) (node (lf 17114325179) (lf 9372080991117006307372) (lf 17114325179) (lf 17114325179)) (node (lf 1990819) (lf 747672307484491784) (lf 1990819) (lf 1990819)) (node (lf 3490073) (lf 111055641018388) (lf 3490073) (lf 3490073))) (node (node (lf 1315079681179164706) (lf 116559171993684) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 58829174317131) (lf 88520082333708) (lf 58829174317131) (lf 58829174317131)) (node (lf 139654084812974) (lf 9003074032256896827400) (lf 139654084812974) (lf 139654084812974)) (node (lf 3293511) (lf 9076707893861119770646) (lf 3293511) (lf 3293511)))) (node (node (node (lf 774704907479523460) (lf 3441021) (lf 1098987168514752548) (lf 774704907479523460)) (node (lf 1378131176279400482) (lf 7379409283991684235292) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 14027432137) (lf 1157516373765963798) (lf 14027432137) (lf 14027432137)) (node (lf 68727732002875) (lf 84671925010446) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1252047979033067543) (lf 1134996726765027356) (lf 137452510462026) (lf 1252047979033067543)) (node (lf 67624193450035) (lf 9297969747952281223198) (lf 67624193450035) (lf 67624193450035)) (node (lf 6241869901) (lf 16778272890) (lf 6241869901) (lf 6241869901)) (node (lf 2105593) (lf 747680004065902612) (lf 2105593) (lf 2105593))) (node (node (lf 103914386186381) (lf 1080962877555081268) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564861) (lf 9298077846437966217268) (lf 1564861) (lf 1564861)) (node (lf 131956697792680) (lf 693629111821877256) (lf 131956697792680) (lf 131956697792680)) (node (lf 3490079) (lf 1126030756914511892) (lf 3490079) (lf 3490079))) (node (node (lf 10920724719606218145800) (lf 5829855753602429288464) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 51132458688581) (lf 141296371531784) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577896691) (lf 76969169551372) (lf 16577896691) (lf 16577896691)) (node (lf 3440975) (lf 91269800181786) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1188989885655154697) (lf 3162467) (lf 1125984577425653786) (lf 1188989885655154697)) (node (lf 129754184654988) (lf 7600959357463881646096) (lf 129754184654988) (lf 129754184654988)) (node (lf 52232104534031) (lf 725162012908371982) (lf 52232104534031) (lf 52232104534031)) (node (lf 136905641205973) (lf 111060070252556) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 113811198713999) (lf 918823943845543952) (lf 134151559610406) (lf 113811198713999)) (node (lf 31339772796967) (lf 8043564128240474112028) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443449557) (lf 2105380) (lf 16443449557) (lf 16443449557)) (node (lf 68727732084829) (lf 9529868302) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 119307280507017) (lf 774711505823563816) (lf 1107994367903711282) (lf 119307280507017)) (node (lf 4094009373) (lf 981871586225864734) (lf 4094009373) (lf 4094009373)) (node (lf 14967070927) (lf 1157554860163170378) (lf 14967070927) (lf 14967070927)) (node (lf 3227913) (lf 108856349065236) (lf 3227913) (lf 3227913))) (node (node (lf 105014032031887) (lf 981886979388497978) (lf 105014032031887) (lf 105014032031887)) (node (lf 11953868503918762827842) (lf 9150566947541339553850) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 13429788191944845393964) (lf 9127362568) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3162419) (lf 91269531746326) (lf 3162419) (lf 3162419)))) (node (node (node (lf 900812294652559497) (lf 3457393) (lf 91264028819492) (lf 900812294652559497)) (node (lf 1071961176731410598) (lf 7379409281792660979736) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 131406606491851) (lf 1071945231530573838) (lf 131406606491851) (lf 131406606491851)) (node (lf 140204444672243) (lf 9076870017950147264524) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 79724190736521) (lf 837759151089598488) (lf 9076870032243798425638) (lf 79724190736521)) (node (lf 1107989974287310998) (lf 8855274910680699322396) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 5973385241) (lf 891803996489564198) (lf 5973385241) (lf 5973385241)) (node (lf 1153060609204256956) (lf 1125977980355887118) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 50031738740763) (lf 900814494413422636) (lf 1126029657402867780) (lf 50031738740763)) (node (lf 4228341807) (lf 8043618180232095678508) (lf 4228341807) (lf 4228341807)) (node (lf 1827025) (lf 8707493781512778776584) (lf 1827025) (lf 1827025)) (node (lf 3195157) (lf 15838576660) (lf 3195157) (lf 3195157))) (node (node (lf 1319071) (lf 981896879892283468) (lf 1319071) (lf 1319071)) (node (lf 40136939708425) (lf 9372081008709192351820) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826572574767) (lf 1098953083654275080) (lf 69826572574767) (lf 69826572574767)) (node (lf 3522881) (lf 909809593067388950) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9887797112474236461066) (lf 3473785) (lf 130849266090020) (lf 9887797112474236461066)) (node (lf 11879702701) (lf 7379535382582227583000) (lf 11879702701) (lf 11879702701)) (node (lf 7583965263) (lf 17247387668) (lf 7583965263) (lf 7583965263)) (node (lf 16712130805) (lf 6124994650483552600078) (lf 16712130805) (lf 16712130805))) (node (node (lf 46732801187861) (lf 819744752848519196) (lf 16509747268) (lf 46732801187861)) (node (lf 12416639129) (lf 6862945487022662680606) (lf 12416639129) (lf 12416639129)) (node (lf 104576584825608357357895706) (lf 15838576673) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445881521099734106334) (lf 9224281842053018107918) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 981871590655615122) (lf 1080959579020197934) (lf 9076897092324469669996) (lf 981871590655615122)) (node (lf 12819226783) (lf 9371783754641110941742) (lf 12819226783) (lf 12819226783)) (node (lf 16443613413) (lf 909801896485748744) (lf 16443613413) (lf 16443613413)) (node (lf 3244315) (lf 135247849619476) (lf 3244315) (lf 3244315))) (node (node (lf 10846928735012546469922) (lf 119857706909782) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 50033081278475) (lf 137449759055994) (lf 50033081278475) (lf 50033081278475)) (node (lf 1974385) (lf 9224443968341068857352) (lf 1974385) (lf 1974385)) (node (lf 3490121) (lf 9224434968838395494422) (lf 3490121) (lf 3490121)))) (node (node (node (lf 918828892453707908) (lf 3359103) (lf 1107996566926999588) (lf 918828892453707908)) (node (lf 31339638579237) (lf 711654508803112988) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027399313) (lf 17248206870) (lf 14027399313) (lf 14027399313)) (node (lf 13946306041455445885018) (lf 78068681310222) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 100615985488019) (lf 783715955963707422) (lf 137454792163436) (lf 100615985488019)) (node (lf 11585104751533025091610) (lf 7379535385880762466334) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8389369941) (lf 141303619682354) (lf 8389369941) (lf 8389369941)) (node (lf 3195139) (lf 909809593067159572) (lf 3195139) (lf 3195139))) (node (node (lf 103364831715468) (lf 837769597188259894) (lf 103364831715468) (lf 103364831715468)) (node (lf 2105535) (lf 9371873829932193398836) (lf 2105535) (lf 2105535)) (node (lf 8255283307) (lf 8781343808202534502408) (lf 8255283307) (lf 8255283307)) (node (lf 3227941) (lf 84672461881366) (lf 3227941) (lf 3227941))) (node (node (lf 12416524455) (lf 7600743184681767469072) (lf 12416524455) (lf 12416524455)) (node (lf 59928820162629) (lf 1157559253780561928) (lf 59928820162629) (lf 59928820162629)) (node (lf 2023667) (lf 693631310845132812) (lf 2023667) (lf 2023667)) (node (lf 3539285) (lf 8781397861293667696666) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 1204357) (lf 3539287) (lf 111061009776666) (lf 1204357)) (node (lf 1417261) (lf 8043483056850111528976) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 9395511308) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528305913909) (lf 9395535884) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 43432789811215) (lf 3539327) (lf 1126029657402867748) (lf 43432789811215)) (node (lf 64324987412501) (lf 9371657643955939688476) (lf 64324987412501) (lf 64324987412501)) (node (lf 16242131156) (lf 1157559254720086038) (lf 16242131156) (lf 16242131156)) (node (lf 140204713140443) (lf 1098956382188896270) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 100066162565266) (lf 900809546275553310) (lf 137455329034356) (lf 100066162565266)) (node (lf 1126004373065261210) (lf 8043618172535514284062) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1826911) (lf 141300800766020) (lf 1826911) (lf 1826911)) (node (lf 3285391) (lf 747682203089190932) (lf 3285391) (lf 3285391))) (node (node (lf 34636696870927) (lf 100066497577014) (lf 34636696870927) (lf 34636696870927)) (node (lf 1515697) (lf 9372026952319524274228) (lf 1515697) (lf 1515697)) (node (lf 1941613) (lf 1062924286098178056) (lf 1941613) (lf 1941613)) (node (lf 3211559) (lf 9076491721079005593622) (lf 3211559) (lf 3211559)))) (node (node (node (lf 92919001325701) (lf 3342691) (lf 8707773014585280905242) (lf 92919001325701)) (node (lf 61026049777679) (lf 9298077826646756917264) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929465358) (lf 10805690382) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298276040563618513108) (lf 137448349712396) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 927837191354318991) (lf 1116982327450206224) (lf 909818389160411174) (lf 927837191354318991)) (node (lf 65424633159703) (lf 8855247889082935050268) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 141303082745892) (lf 65426780905495) (lf 65426780905495)) (node (lf 114852675792889672658419804) (lf 130851414065166) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 7969822190145161576584) (lf 900812295390167080) (lf 1126010965704917042) (lf 7969822190145161576584)) (node (lf 12685107357) (lf 9372080983420424912926) (lf 12685107357) (lf 12685107357)) (node (lf 17114587295) (lf 1157562556744679498) (lf 17114587295) (lf 17114587295)) (node (lf 3293453) (lf 91262820859924) (lf 3293453) (lf 3293453))) (node (node (lf 122608365592719) (lf 1135009369000796218) (lf 122608365592719) (lf 122608365592719)) (node (lf 47834058006599) (lf 9298077857433082495048) (lf 47834058006599) (lf 47834058006599)) (node (lf 139104127590605) (lf 134149546344456) (lf 139104127590605) (lf 139104127590605)) (node (lf 3522871) (lf 10066739222) (lf 3522871) (lf 3522871)))) (node (node (node (lf 5033287691) (lf 3277173) (lf 13288128548) (lf 5033287691)) (node (lf 1450033) (lf 7379472332187444281368) (lf 1450033) (lf 1450033)) (node (lf 131405532684431) (lf 1107974028549603342) (lf 131405532684431) (lf 131405532684431)) (node (lf 136356019716278) (lf 9529622542) (lf 136356019716278) (lf 136356019716278))) (node (node (lf 114908697043081) (lf 954852741401444376) (lf 13556596786) (lf 114908697043081)) (node (lf 3825655849) (lf 918820091662532636) (lf 3825655849) (lf 3825655849)) (node (lf 16711885013) (lf 2105394) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711704186634747966) (lf 1107963581578117134) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10404369013426501148682) (lf 1116987276527599660) (lf 1126034055449444420) (lf 10404369013426501148682)) (node (lf 8523341879) (lf 9298077842039919706156) (lf 8523341879) (lf 8523341879)) (node (lf 1777825) (lf 639585917232857096) (lf 1777825) (lf 1777825)) (node (lf 3277079) (lf 4563812372) (lf 3277079) (lf 3277079))) (node (node (lf 303139) (lf 1135019264605519939) (lf 303139) (lf 303139)) (node (lf 14564270279) (lf 1144052852273938518) (lf 14564270279) (lf 14564270279)) (node (lf 13503584177088541343790) (lf 9002902895471056437256) (lf 13503584177088541343790) (lf 13503584177088541343790)) (node (lf 3260741) (lf 1125982378402398230) (lf 3260741) (lf 3260741)))) (node (node (node (lf 95118293082253) (lf 3244411) (lf 129749620391972) (lf 95118293082253)) (node (lf 11879686289) (lf 9298239960631389061144) (lf 11879686289) (lf 11879686289)) (node (lf 7583965257) (lf 141300800765972) (lf 7583965257) (lf 7583965257)) (node (lf 16712114361) (lf 7453160223793056235534) (lf 16712114361) (lf 16712114361))) (node (node (lf 1237015) (lf 927831143905607708) (lf 134153707094086) (lf 1237015)) (node (lf 12416524441) (lf 8043564129339985739806) (lf 12416524441) (lf 12416524441)) (node (lf 122610245001371) (lf 16375881844) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105473) (lf 9003083042754686468110) (lf 2105473) (lf 2105473))) (node (node (lf 15944730714125) (lf 837768497676632116) (lf 9224480053213180903534) (lf 15944730714125)) (node (lf 516145) (lf 9372080992216517935150) (lf 516145) (lf 516145)) (node (lf 15369576617) (lf 675614714251886600) (lf 15369576617) (lf 15369576617)) (node (lf 3440925) (lf 1107994367903711252) (lf 3440925) (lf 3440925))) (node (node (lf 819750800968704162) (lf 1080983768276009050) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 99740291233316286277107722) (lf 747686057956655112) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13577380161132188794928) (lf 78074720927756) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3260747) (lf 10335059994) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 9463472261) (lf 3375457) (lf 135250265948186) (lf 9463472261)) (node (lf 59926403915789) (lf 8043492064049366286352) (lf 59926403915789) (lf 59926403915789)) (node (lf 114362968260748) (lf 141296639967244) (lf 114362968260748) (lf 114362968260748)) (node (lf 1675405039931916340) (lf 1107962482066227212) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 43433863536651) (lf 756694357259911184) (lf 1126035154961088548) (lf 43433863536651)) (node (lf 12617973941) (lf 6862963500321660567580) (lf 12617973941) (lf 12617973941)) (node (lf 16242131090) (lf 10335035418) (lf 16242131090) (lf 16242131090)) (node (lf 1144052860663513306) (lf 747675606824828942) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 48929945346069) (lf 89620801568798) (lf 134148203774002) (lf 48929945346069)) (node (lf 4094124085) (lf 9371783745845017919518) (lf 4094124085) (lf 4094124085)) (node (lf 6376087583) (lf 137449758998596) (lf 6376087583) (lf 6376087583)) (node (lf 3350935) (lf 1062934181702746132) (lf 3350935) (lf 3350935))) (node (node (lf 86441664234464075638292494) (lf 1144014371850010678) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 2105521) (lf 9298077847537477845046) (lf 2105521) (lf 2105521)) (node (lf 59930564993069) (lf 1125974681820889096) (lf 59930564993069) (lf 59930564993069)) (node (lf 3326247) (lf 82467935780886) (lf 3326247) (lf 3326247)))) (node (node (node (lf 110511187435657) (lf 3244399) (lf 9224434971037418749978) (lf 110511187435657)) (node (lf 131403519221927) (lf 7379400274593406222360) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858300559) (lf 88520215904270) (lf 114912858300559) (lf 114912858300559)) (node (lf 69827109511255) (lf 1098955282677383180) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 44531361882121) (lf 734173610880778264) (lf 1107976775717503014) (lf 44531361882121)) (node (lf 135802102669463) (lf 8043600157037493141532) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215052822) (lf 137449758998564) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852675792886373586534460) (lf 78069889384462) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 32437673631771) (lf 1080956280485314600) (lf 1126030756914511922) (lf 32437673631771)) (node (lf 16980091061) (lf 9298077839840896450600) (lf 16980091061) (lf 16980091061)) (node (lf 761945) (lf 1157560360539963508) (lf 761945) (lf 761945)) (node (lf 3375377) (lf 1071947978161569812) (lf 3375377) (lf 3375377))) (node (node (lf 8191210140627843104910) (lf 109962102227016) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13826064583) (lf 1080976068271849548) (lf 13826064583) (lf 13826064583)) (node (lf 1135039063399366860) (lf 1062924286098292744) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3522875) (lf 129752439291926) (lf 3522875) (lf 3522875)))) (node (node (node (lf 24740152582155) (lf 3252619) (lf 16375513124) (lf 24740152582155)) (node (lf 7583703087) (lf 6715425574329711493144) (lf 7583703087) (lf 7583703087)) (node (lf 8781587041621250719886) (lf 17247272980) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 66528440393817) (lf 1062927584632930318) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 7674638256168252833928) (lf 1134996726496591896) (lf 16509747250) (lf 7674638256168252833928)) (node (lf 3825639449) (lf 8043735265026314502172) (lf 3825639449) (lf 3825639449)) (node (lf 16711884953) (lf 13288128545) (lf 16711884953) (lf 16711884953)) (node (lf 140204578889967) (lf 8781541969884674048014) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 102814874558611) (lf 819750800632234030) (lf 9076870049835984470086) (lf 102814874558611)) (node (lf 12819325111) (lf 9298140892434703007788) (lf 12819325111) (lf 12819325111)) (node (lf 194620672196642) (lf 9076437670186895654920) (lf 194620672196642) (lf 194620672196642)) (node (lf 3408153) (lf 134148203626516) (lf 3408153) (lf 3408153))) (node (node (lf 29140078370853) (lf 1117005968225271886) (lf 29140078370853) (lf 29140078370853)) (node (lf 972891882211819656) (lf 9372081028500401651824) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 132507191861423) (lf 9076707886164538376200) (lf 132507191861423) (lf 132507191861423)) (node (lf 3211591) (lf 9076689879462610255894) (lf 3211591) (lf 3211591)))) (node (node (node (lf 112710479093893) (lf 3375485) (lf 909835981346619428) (lf 112710479093893)) (node (lf 16174686353) (lf 6420178592157042720796) (lf 16174686353) (lf 16174686353)) (node (lf 14027448521) (lf 141304022384660) (lf 14027448521) (lf 14027448521)) (node (lf 2056315) (lf 9076473702282449567758) (lf 2056315) (lf 2056315))) (node (node (lf 47832447049751) (lf 981870486714081308) (lf 130855440597066) (lf 47832447049751)) (node (lf 33539064487963) (lf 7822230222052832739358) (lf 33539064487963) (lf 33539064487963)) (node (lf 138003407790235) (lf 17248993398) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056881) (lf 9224470993237368012814) (lf 1056881) (lf 1056881))) (node (node (lf 85835946946058649289785356) (lf 927840490224205876) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1056825) (lf 9371765743541136310324) (lf 1056825) (lf 1056825)) (node (lf 16711753897) (lf 8781325793804024987656) (lf 16711753897) (lf 16711753897)) (node (lf 3408159) (lf 1099008059235991572) (lf 3408159) (lf 3408159))) (node (node (lf 1384489) (lf 1135043456478969976) (lf 1384489) (lf 1384489)) (node (lf 14631403723) (lf 17248092168) (lf 14631403723) (lf 14631403723)) (node (lf 16175177937) (lf 9076437672385918910476) (lf 16175177937) (lf 16175177937)) (node (lf 3457357) (lf 1062934181702828058) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 40133852274697) (lf 3490145) (lf 1062934181702942746) (lf 40133852274697)) (node (lf 130304812884109) (lf 6715425569931664982032) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523139655) (lf 1157559254048997388) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104933028069) (lf 9395650572) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9961593105864873598986) (lf 819744752043212816) (lf 111061815083046) (lf 9961593105864873598986)) (node (lf 16376103093) (lf 9297933718055750565916) (lf 16376103093) (lf 16376103093)) (node (lf 64327135043605) (lf 1071945232335880218) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144052310303523002) (lf 9002758783581515202574) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 84628054252200188107210760) (lf 1116982328389730334) (lf 1062958370958917682) (lf 84628054252200188107210760)) (node (lf 4094074925) (lf 9298077834343338311710) (lf 4094074925) (lf 4094074925)) (node (lf 8523604047) (lf 1071965573770756166) (lf 8523604047) (lf 8523604047)) (node (lf 3547567) (lf 294932) (lf 3547567) (lf 3547567))) (node (node (lf 87421577519247) (lf 954865386523361338) (lf 87421577519247) (lf 87421577519247)) (node (lf 581699) (lf 8043735281518988918842) (lf 581699) (lf 581699)) (node (lf 68726792233005) (lf 8781397851398063046664) (lf 68726792233005) (lf 68726792233005)) (node (lf 3391789) (lf 1098960780235407382) (lf 3391789) (lf 3391789)))) (node (node (node (lf 900803498022609028) (lf 3375473) (lf 9224480007033692536858) (lf 900803498022609028)) (node (lf 131403384938639) (lf 6420178589958019465240) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609439695047) (lf 1062927584633036814) (lf 122609439695047) (lf 122609439695047)) (node (lf 1684415537923153974) (lf 9076689873965052117004) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 82209907429036952849072140) (lf 810737553325326360) (lf 9002920926362240368678) (lf 82209907429036952849072140)) (node (lf 135801968320663) (lf 7822257242551085383708) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901719) (lf 17248337958) (lf 8120901719) (lf 8120901719)) (node (lf 1153060609606975724) (lf 1071934784022134798) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 50031738724379) (lf 810742501865848876) (lf 1098989367538040900) (lf 50031738724379)) (node (lf 9298010295745849426076) (lf 9297942734051098345516) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1056849) (lf 630578715964833800) (lf 1056849) (lf 1056849)) (node (lf 3490065) (lf 557076) (lf 3490065) (lf 3490065))) (node (node (lf 270365) (lf 1144024267454660680) (lf 270365) (lf 270365)) (node (lf 1646665) (lf 9372026965513663807564) (lf 1646665) (lf 1646665)) (node (lf 1135037413527748780) (lf 891787497708224520) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3440961) (lf 137449020801046) (lf 3440961) (lf 3440961)))) (node (node (node (lf 42333143965709) (lf 3408249) (lf 108856349179940) (lf 42333143965709)) (node (lf 3288670225) (lf 8855247886883911794712) (lf 3288670225) (lf 3288670225)) (node (lf 1712209) (lf 1056788) (lf 1712209) (lf 1712209)) (node (lf 113643749955258445950812216) (lf 1125977980355641358) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 29139004497941) (lf 774708756574732316) (lf 15838576708) (lf 29139004497941)) (node (lf 8120639513) (lf 9298140883638609985564) (lf 8120639513) (lf 8120639513)) (node (lf 67626341195803) (lf 13557309514) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204310388959) (lf 8781559984283183562766) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 120407194820755) (lf 927837191689322542) (lf 9076897073632771997770) (lf 120407194820755)) (node (lf 12819292335) (lf 7379508373079091216430) (lf 12819292335) (lf 12819292335)) (node (lf 16242213026) (lf 9126969352) (lf 16242213026) (lf 16242213026)) (node (lf 3522841) (lf 129749620391956) (lf 3522841) (lf 3522841))) (node (node (lf 1315079681447600162) (lf 1080980469741125716) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 43435877294091) (lf 88520216551438) (lf 43435877294091) (lf 43435877294091)) (node (lf 131957436039342) (lf 9076861008551869251592) (lf 131957436039342) (lf 131957436039342)) (node (lf 3342663) (lf 9224281846451064619030) (lf 3342663) (lf 3342663)))) (node (node (node (lf 918820095555379332) (lf 3473789) (lf 1107994367903711268) (lf 918820095555379332)) (node (lf 1378133375302656034) (lf 7526983236581629083676) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 16174948557) (lf 10066599958) (lf 16174948557) (lf 16174948557)) (node (lf 68727731871803) (lf 9002704740385986658318) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1252047979033116695) (lf 1144003926019784732) (lf 130857722298476) (lf 1252047979033116695)) (node (lf 67624193450011) (lf 6863008537417445982238) (lf 67624193450011) (lf 67624193450011)) (node (lf 8389369947) (lf 17249026170) (lf 8389369947) (lf 8389369947)) (node (lf 2105585) (lf 10066509844) (lf 2105585) (lf 2105585))) (node (node (lf 87971467575436) (lf 1116991674574110772) (lf 87971467575436) (lf 87971467575436)) (node (lf 1564857) (lf 9371864822732938641460) (lf 1564857) (lf 1564857)) (node (lf 136354744303784) (lf 84671522357256) (lf 136354744303784) (lf 136354744303784)) (node (lf 3522847) (lf 1108019656671526932) (lf 3522847) (lf 3522847))) (node (node (lf 10920724719606218129416) (lf 6420151563962208682000) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 59928551710789) (lf 891801246032773128) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846332147) (lf 1098955282677137420) (lf 16846332147) (lf 16846332147)) (node (lf 3457359) (lf 747682203894595610) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1188989886728896521) (lf 3195235) (lf 1062934181703090202) (lf 1188989886728896521)) (node (lf 129754989961356) (lf 7822320286348798918672) (lf 129754989961356) (lf 129754989961356)) (node (lf 61028197556239) (lf 88520215789582) (lf 61028197556239) (lf 61028197556239)) (node (lf 136905641074869) (lf 129751768203276) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 113811198828687) (lf 927831143100301328) (lf 135251071254566) (lf 113811198828687)) (node (lf 34638307680295) (lf 6862999529118679597084) (lf 34638307680295) (lf 34638307680295)) (node (lf 16376332501) (lf 17247387684) (lf 16376332501) (lf 16376332501)) (node (lf 68727732019293) (lf 9530015758) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 119309428007063) (lf 783718705078321192) (lf 1062960569982206002) (lf 119309428007063)) (node (lf 8389107757) (lf 8855419026968287068190) (lf 8389107757) (lf 8389107757)) (node (lf 17114587355) (lf 1157555959674814538) (lf 17114587355) (lf 17114587355)) (node (lf 3293449) (lf 129749620129812) (lf 3293449) (lf 3293449))) (node (node (lf 122606218076303) (lf 1080966176089964602) (lf 122606218076303) (lf 122606218076303)) (node (lf 1459208065542299714) (lf 9298140900131284402234) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 139104396091621) (lf 108860778528776) (lf 139104396091621) (lf 139104396091621)) (node (lf 3195187) (lf 7453232285785140805654) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1006739467) (lf 3482023) (lf 909818389160312868) (lf 1006739467)) (node (lf 1071953480082833550) (lf 7600770210677578252312) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 122609439694991) (lf 1071934785297694734) (lf 122609439694991) (lf 122609439694991)) (node (lf 136905775538359) (lf 675618010907705358) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 97316511015053) (lf 900809545872900120) (lf 9224443984833743274022) (lf 97316511015053)) (node (lf 1107986675685179542) (lf 9150422815860589019164) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8120901705) (lf 1157560355305472038) (lf 8120901705) (lf 8120901705)) (node (lf 2089087) (lf 891790796243107854) (lf 2089087) (lf 2089087))) (node (node (lf 50031738707979) (lf 918828892922937388) (lf 1099009158747635780) (lf 50031738707979)) (node (lf 4228341791) (lf 9371783753541599313964) (lf 4228341791) (lf 4228341791)) (node (lf 2105567) (lf 639585915219591176) (lf 2105567) (lf 2105567)) (node (lf 3277077) (lf 15972810772) (lf 3277077) (lf 3277077))) (node (node (lf 1319069) (lf 1080976071694614604) (lf 1319069) (lf 1319069)) (node (lf 12101460473106039095304) (lf 9298239990318203011150) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 62129856700463) (lf 1107960283043233800) (lf 62129856700463) (lf 62129856700463)) (node (lf 3547567) (lf 1062931982679687190) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9887797121270329483274) (lf 3506553) (lf 134148203626532) (lf 9887797121270329483274)) (node (lf 11879702697) (lf 8043618169236979400728) (lf 11879702697) (lf 11879702697)) (node (lf 5436465169) (lf 10805084180) (lf 5436465169) (lf 5436465169)) (node (lf 136905775554777) (lf 82472901722126) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1243022086335823893) (lf 837759151358033948) (lf 16778215492) (lf 1243022086335823893)) (node (lf 16711622839) (lf 8043537107742221467678) (lf 16711622839) (lf 16711622839)) (node (lf 14967070923) (lf 15839010924) (lf 14967070923) (lf 14967070923)) (node (lf 9445881521099734106302) (lf 8781713106670514438158) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 981886983952629915) (lf 1116988376039227438) (lf 9224471044914414518380) (lf 981886983952629915)) (node (lf 17114325167) (lf 7600959373956556062766) (lf 17114325167) (lf 17114325167)) (node (lf 16175112393) (lf 1062924286098046984) (lf 16175112393) (lf 16175112393)) (node (lf 3277083) (lf 909835981346619412) (lf 3277083) (lf 3277083))) (node (node (lf 1324083581899038754) (lf 131952334995542) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 58829174300683) (lf 725156514947497992) (lf 58829174300683) (lf 58829174300683)) (node (lf 62129856946225) (lf 9076897037348888281096) (lf 62129856946225) (lf 62129856946225)) (node (lf 3539273) (lf 9076870023447705403414) (lf 3539273) (lf 3539273)))) (node (node (node (lf 1171471) (lf 3383707) (lf 1126010965704917028) (lf 1171471)) (node (lf 33538661834789) (lf 8043492070646436053020) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948497) (lf 141297310908438) (lf 16174948497) (lf 16174948497)) (node (lf 13946306041455445884986) (lf 78069889269774) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 819742003801809042) (lf 810737553727979550) (lf 134156391448686) (lf 819742003801809042)) (node (lf 138001394393243) (lf 7527109338470707314718) (lf 138001394393243) (lf 138001394393243)) (node (lf 6241820701) (lf 141303753916466) (lf 6241820701) (lf 6241820701)) (node (lf 3219847) (lf 1071939182068416532) (lf 3219847) (lf 3219847))) (node (node (lf 1302559) (lf 900819991971561526) (lf 1302559) (lf 1302559)) (node (lf 1548473) (lf 954862082821095476) (lf 1548473) (lf 1548473)) (node (lf 7315742795) (lf 9002704737087451774984) (lf 7315742795) (lf 7315742795)) (node (lf 3260709) (lf 693636809342795798) (lf 3260709) (lf 3260709))) (node (node (lf 11342766217) (lf 5829873768000938803216) (lf 11342766217) (lf 11342766217)) (node (lf 59929625468997) (lf 1107974028146950152) (lf 59929625468997) (lf 59929625468997)) (node (lf 2056435) (lf 84671790792716) (lf 2056435) (lf 2056435)) (node (lf 3359063) (lf 9076545766473557393434) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 1335429) (lf 3359067) (lf 129752707727386) (lf 1335429)) (node (lf 26941055082509) (lf 6715326490739862650896) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871693) (lf 10805673996) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727329169461) (lf 76969169682444) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 43433863553039) (lf 734170311808974864) (lf 1099009158747635748) (lf 43433863553039)) (node (lf 64325255864357) (lf 6862945485923151052828) (lf 64325255864357) (lf 64325255864357)) (node (lf 14631469202) (lf 1157560354231730198) (lf 14631469202) (lf 14631469202)) (node (lf 140204713140411) (lf 1107963581577854990) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1253401) (lf 918823944785068062) (lf 137455463252086) (lf 1253401)) (node (lf 137451571470490) (lf 8855274911780210950174) (lf 137451571470490) (lf 137451571470490)) (node (lf 6376087639) (lf 141303082745924) (lf 6376087639) (lf 6376087639)) (node (lf 3293443) (lf 10334978068) (lf 3293443) (lf 3293443))) (node (node (lf 52228882915343) (lf 1080963977066709046) (lf 52228882915343) (lf 52228882915343)) (node (lf 1515681) (lf 9372080995515052818484) (lf 1515681) (lf 1515681)) (node (lf 62129722712109) (lf 1071931485487136776) (lf 62129722712109) (lf 62129722712109)) (node (lf 3227943) (lf 9224065673668950442006) (lf 3227943) (lf 3227943)))) (node (node (node (lf 110511187370117) (lf 3178861) (lf 9002920919765170602010) (lf 110511187370117)) (node (lf 11142328850567662002190) (lf 9372080975723843518480) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 100949364644900102929432590) (lf 9530515470) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9298276040563618513076) (lf 909804095509250060) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 113261375897743) (lf 1134996725959720976) (lf 1062940778772709414) (lf 113261375897743)) (node (lf 93696104730989123407757334) (lf 6863008536317934354460) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12617996333166656798742) (lf 134151224066084) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 114852675792889672658419772) (lf 134149948997646) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 972878685320454280) (lf 918826693899681832) (lf 1099008059235991602) (lf 972878685320454280)) (node (lf 16980091067) (lf 7379508369780556333096) (lf 16980091067) (lf 16980091067)) (node (lf 1144036915530023070) (lf 1157559260491448428) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3326221) (lf 91264028819476) (lf 3326221) (lf 3326221))) (node (node (lf 7010483411371519295630) (lf 1144016570873266234) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1468216364308684866) (lf 9372081006510169096264) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 139104127590573) (lf 135249057988616) (lf 139104127590573) (lf 139104127590573)) (node (lf 3359035) (lf 10066886678) (lf 3359035) (lf 3359035)))) (node (node (node (lf 5033385995) (lf 3309941) (lf 13556596772) (lf 5033385995)) (node (lf 3288719405) (lf 7527046284777389129752) (lf 3288719405) (lf 3288719405)) (node (lf 131406606491791) (lf 1125988427059118094) (lf 131406606491791) (lf 131406606491791)) (node (lf 139654621749430) (lf 78068681179150) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 114910844559497) (lf 89620398915608) (lf 15838576690) (lf 114910844559497)) (node (lf 3825655833) (lf 8043699236229295472668) (lf 3825655833) (lf 3825655833)) (node (lf 14564368537) (lf 557089) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711704186634616894) (lf 1125977980356034574) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 87421711769747) (lf 1135001675037114412) (lf 9002920943954426413126) (lf 87421711769747)) (node (lf 4228243487) (lf 9371864818334892130348) (lf 4228243487) (lf 4228243487)) (node (lf 2105553) (lf 8707502788712033533960) (lf 2105553) (lf 2105553)) (node (lf 3293463) (lf 108856349179924) (lf 3293463) (lf 3293463))) (node (node (lf 319523) (lf 1144026466477916236) (lf 319523) (lf 319523)) (node (lf 13490512009) (lf 9372081016405773746266) (lf 13490512009) (lf 13490512009)) (node (lf 13503584176538449985582) (lf 8707773004689676255240) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3293509) (lf 909809593067536406) (lf 3293509) (lf 3293509)))) (node (node (node (lf 112710479126669) (lf 3277179) (lf 130849266237476) (lf 112710479126669)) (node (lf 16174686381) (lf 9372080980121890029592) (lf 16174686381) (lf 16174686381)) (node (lf 5436416017) (lf 141303082745876) (lf 5436416017) (lf 5436416017)) (node (lf 136905641107641) (lf 8707538820807587446798) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 30238650343447) (lf 954852741669879836) (lf 135253218738246) (lf 30238650343447)) (node (lf 16711622825) (lf 6715425577628246376478) (lf 16711622825) (lf 16711622825)) (node (lf 16846119115) (lf 17248977012) (lf 16846119115) (lf 16846119115)) (node (lf 1056895) (lf 9076870019049658892302) (lf 1056895) (lf 1056895))) (node (node (lf 51129237069845) (lf 900818892459933748) (lf 51129237069845) (lf 51129237069845)) (node (lf 499769) (lf 6863008549512073887796) (lf 499769) (lf 499769)) (node (lf 16712081609) (lf 7305586267904576503816) (lf 16712081609) (lf 16712081609)) (node (lf 3473693) (lf 1126008766681628692) (lf 3473693) (lf 3473693))) (node (node (lf 95668787273890) (lf 1117024659922944112) (lf 95668787273890) (lf 95668787273890)) (node (lf 99740291233317385788735498) (lf 9127075848) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194349) (lf 7453124193896525578252) (lf 16175194349) (lf 16175194349)) (node (lf 3293515) (lf 84665751076890) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 9396355205) (lf 3408225) (lf 137449289236506) (lf 9396355205)) (node (lf 59927477723149) (lf 9371657637358869921808) (lf 59927477723149) (lf 59927477723149)) (node (lf 1062963875027697804) (lf 891801246301208588) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1675407238955171892) (lf 91268860657676) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 43433863667727) (lf 774708755769425936) (lf 11140481062) (lf 43433863667727)) (node (lf 134153036562613) (lf 7527046286976412385308) (lf 134153036562613) (lf 134153036562613)) (node (lf 1744981) (lf 10805788698) (lf 1744981) (lf 1744981)) (node (lf 1144052860663513274) (lf 7453232281387094294542) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 48929945329673) (lf 981874339568369694) (lf 135247849619506) (lf 48929945329673)) (node (lf 4094124077) (lf 7600959365160463040542) (lf 4094124077) (lf 4094124077)) (node (lf 6376054863) (lf 141304022384708) (lf 6376054863) (lf 6376054863)) (node (lf 3449251) (lf 1098962979258581012) (lf 3449251) (lf 3449251))) (node (node (lf 86441664369572614550798358) (lf 900822190994817082) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105505) (lf 8043681238323460374586) (lf 2105505) (lf 2105505)) (node (lf 68727060930637) (lf 91268592222216) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424553) (lf 909809593067274262) (lf 3424553) (lf 3424553)))) (node (node (node (lf 110512261177481) (lf 3285391) (lf 9003083049351756234778) (lf 110512261177481)) (node (lf 131403519221903) (lf 7526974227183351070744) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405666967751) (lf 78073983025166) (lf 131405666967751) (lf 131405666967751)) (node (lf 69827109511223) (lf 1107962482066341900) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 44533509398537) (lf 756694357796782104) (lf 1107976775717650470) (lf 44533509398537)) (node (lf 105015642742935) (lf 7379535384781250838556) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 141304022384676) (lf 1777753) (lf 1777753)) (node (lf 139105067245805) (lf 891790796242960398) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 50029859676187) (lf 1116985077504344104) (lf 1108019656671526962) (lf 50029859676187)) (node (lf 12684992669) (lf 9372080988917983051816) (lf 12684992669) (lf 12684992669)) (node (lf 761937) (lf 1157562559563251828) (lf 761937) (lf 761937)) (node (lf 3408145) (lf 1098969576328445972) (lf 3408145) (lf 3408145))) (node (node (lf 8191210140627843072142) (lf 1080973872671359048) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13826064583) (lf 1135019264605601868) (lf 13826064583) (lf 13826064583)) (node (lf 1135039063399366828) (lf 1071931485487251464) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3350935) (lf 130851950936086) (lf 3350935) (lf 3350935)))) (node (node (node (lf 42333143932939) (lf 3277175) (lf 16509747236) (lf 42333143932939)) (node (lf 3288703017) (lf 7379508360984463310872) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125297806) (lf 91270269943828) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528440393785) (lf 1071934784021889038) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10403111059) (lf 734173611149213724) (lf 16778215474) (lf 10403111059)) (node (lf 8120639541) (lf 981870486714236956) (lf 8120639541) (lf 8120639541)) (node (lf 1117012018828214424) (lf 13288874054) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 140204578889951) (lf 9002902898769591320590) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 120407060603027) (lf 837765199141748782) (lf 9076897071433748742214) (lf 120407060603027)) (node (lf 12819325103) (lf 9150666019036560490540) (lf 12819325103) (lf 12819325103)) (node (lf 1990885) (lf 675614712372822024) (lf 1990885) (lf 1990885)) (node (lf 3424537) (lf 135247849472020) (lf 3424537) (lf 3424537))) (node (node (lf 10773132750418941878306) (lf 1135020366734786638) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1663051) (lf 9372081032898448162936) (lf 1663051) (lf 1663051)) (node (lf 140203773255855) (lf 9224281838754483224584) (lf 140203773255855) (lf 140203773255855)) (node (lf 3227975) (lf 8781559988681230073878) (lf 3227975) (lf 3227975)))) (node (node (node (lf 112711552835717) (lf 3391869) (lf 1062958370958917668) (lf 112711552835717)) (node (lf 32439284441139) (lf 6641539521041959993372) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948559) (lf 88520752660502) (lf 16174948559) (lf 16174948559)) (node (lf 69827377979483) (lf 9224047654872394416142) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1252030385236410391) (lf 1080953531236483100) (lf 134153975529546) (lf 1252030385236410391)) (node (lf 67624059232307) (lf 810734800117071902) (lf 67624059232307) (lf 67624059232307)) (node (lf 1126021967331803290) (lf 16778215457) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2105599) (lf 9224480000436622770190) (lf 2105599) (lf 2105599))) (node (node (lf 85837127663781805736280076) (lf 954862087988478004) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1056817) (lf 8043618184630142189620) (lf 1056817) (lf 1056817)) (node (lf 136355549839560) (lf 9076473698983914684424) (lf 136355549839560) (lf 136355549839560)) (node (lf 3440927) (lf 1108015258624950292) (lf 3440927) (lf 3440927))) (node (node (lf 26940786663461) (lf 1144050655733727352) (lf 26940786663461) (lf 26940786663461)) (node (lf 14631420107) (lf 88519813251080) (lf 14631420107) (lf 14631420107)) (node (lf 16174948529) (lf 76968230027276) (lf 16174948529) (lf 16174948529)) (node (lf 3490125) (lf 1098962979258662938) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 40134926016521) (lf 3514795) (lf 1098962979258777626) (lf 40134926016521)) (node (lf 103365905588364) (lf 7379508356586416799760) (lf 103365905588364) (lf 103365905588364)) (node (lf 61028197556295) (lf 1157562552583929868) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104933028053) (lf 9395798028) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 96217938927759) (lf 837759150552727568) (lf 129753513033766) (lf 96217938927759)) (node (lf 134153036562613) (lf 6862972507520915324956) (lf 134153036562613) (lf 134153036562613)) (node (lf 12544308438262711230484) (lf 294945) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 2072701) (lf 9076545759876487626766) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252200188107194376) (lf 1134996726899245086) (lf 1071965570347876402) (lf 84628054252200188107194376)) (node (lf 4094074909) (lf 8043708244528061857822) (lf 4094074909) (lf 4094074909)) (node (lf 6375989279) (lf 1157555959406379078) (lf 6375989279) (lf 6375989279)) (node (lf 3178761) (lf 3355738132) (lf 3178761) (lf 3178761))) (node (node (lf 105014032031895) (lf 102265520832570) (lf 105014032031895) (lf 105014032031895)) (node (lf 614467) (lf 981886979388653626) (lf 614467) (lf 614467)) (node (lf 13429788193594314408012) (lf 9076545756577952743432) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3522861) (lf 1107967979624366102) (lf 3522861) (lf 3522861)))) (node (node (node (lf 900812294115631236) (lf 3408241) (lf 11140382756) (lf 900812294115631236)) (node (lf 131404458745999) (lf 6641539518842936737816) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405532717255) (lf 1062938032275816462) (lf 131405532717255) (lf 131405532717255)) (node (lf 1684412239320891446) (lf 8781713105571002810380) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 82209907429036952849072136) (lf 810731500307120152) (lf 9224281855247157641254) (lf 82209907429036952849072136)) (node (lf 855785096552431766) (lf 837755298369716252) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 5973401625) (lf 141298384650278) (lf 5973401625) (lf 5973401625)) (node (lf 1153060609606975676) (lf 1098956382189010958) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 32437673615371) (lf 819749701120606252) (lf 1071986461069115460) (lf 32437673615371)) (node (lf 1564735) (lf 7527082324569524437036) (lf 1564735) (lf 1564735)) (node (lf 106390194915959185433296928) (lf 76974940848136) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522833) (lf 13288128532) (lf 3522833) (lf 3522833))) (node (node (lf 270361) (lf 927853684363739212) (lf 270361) (lf 270361)) (node (lf 44535120453701) (lf 9298276018015710412876) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 909801896486141960) (lf 1957999) (lf 1957999)) (node (lf 3473729) (lf 82467935895574) (lf 3473729) (lf 3473729)))) (node (node (node (lf 42334217707533) (lf 3424633) (lf 111055640870948) (lf 42334217707533)) (node (lf 7583703081) (lf 9297969744653746339864) (lf 7583703081) (lf 7583703081)) (node (lf 5436465229) (lf 2105364) (lf 5436465229) (lf 5436465229)) (node (lf 13872528070710259286072) (lf 5682272792713718054926) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 46731190542357) (lf 783715955829489692) (lf 15972810820) (lf 46731190542357)) (node (lf 12416639157) (lf 9371927859933582409756) (lf 12416639157) (lf 12416639157)) (node (lf 67626072629275) (lf 13557047370) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204310388927) (lf 9002920913168100835342) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 120409073901723) (lf 954858789453594670) (lf 9224480033421971603530) (lf 120409073901723)) (node (lf 12819292319) (lf 8043618181331607306286) (lf 12819292319) (lf 12819292319)) (node (lf 1941733) (lf 74770146295816) (lf 1941733) (lf 1941733)) (node (lf 3162395) (lf 130849266237460) (lf 3162395) (lf 3162395))) (node (node (lf 1368103) (lf 1117009266760155220) (lf 1368103) (lf 1368103)) (node (lf 50032947060747) (lf 1319041) (lf 50032947060747) (lf 50032947060747)) (node (lf 1144046262788145326) (lf 9224434961141814099976) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3424585) (lf 8781713111068560949270) (lf 3424585) (lf 3424585)))) (node (node (node (lf 918828891648401540) (lf 3506557) (lf 1126008766681628708) (lf 918828891648401540)) (node (lf 1378133375436873762) (lf 7600770212876601507868) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 14027432081) (lf 10805755926) (lf 14027432081) (lf 14027432081)) (node (lf 69827243630651) (lf 747675606019506190) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 87421443301523) (lf 756694358199435294) (lf 134156257230956) (lf 87421443301523)) (node (lf 67623924949019) (lf 819741999371829278) (lf 67623924949019) (lf 67623924949019)) (node (lf 6241869853) (lf 10805084210) (lf 6241869853) (lf 6241869853)) (node (lf 3162371) (lf 82466727706644) (lf 3162371) (lf 3162371))) (node (node (lf 103364831715482) (lf 1135006073083625524) (lf 103364831715482) (lf 103364831715482)) (node (lf 1564849) (lf 7822347327737772490804) (lf 1564849) (lf 1564849)) (node (lf 136355549610152) (lf 7453178234893030866952) (lf 136355549610152) (lf 136355549610152)) (node (lf 3178789) (lf 693636808403271702) (lf 3178789) (lf 3178789))) (node (node (lf 11879653543) (lf 6715299469142098378768) (lf 11879653543) (lf 11879653543)) (node (lf 42336231399437) (lf 1071945231127920648) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007283) (lf 82472767504396) (lf 2007283) (lf 2007283)) (node (lf 3391829) (lf 747682205102555162) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1188989886728962057) (lf 3228003) (lf 1071941381092048922) (lf 1188989886728962057)) (node (lf 1062952877965025420) (lf 900799096083251216) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 61028197523471) (lf 78073982910478) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664461525) (lf 130851279847436) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 95668115996815) (lf 89619862044688) (lf 137450094542886) (lf 95668115996815)) (node (lf 30239992635415) (lf 7379508363183486566428) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254343) (lf 10805084196) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727732019261) (lf 108861181181966) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 828750302635278472) (lf 810740302842593320) (lf 1071967769371164722) (lf 828750302635278472)) (node (lf 8389107741) (lf 9150566932148176764958) (lf 8389107741) (lf 8389107741)) (node (lf 14967070879) (lf 1098989370558283850) (lf 14967070879) (lf 14967070879)) (node (lf 3326217) (lf 130849265975316) (lf 3326217) (lf 3326217))) (node (node (lf 122608365592731) (lf 1116994973108994106) (lf 122608365592731) (lf 122608365592731)) (node (lf 1459212463588810818) (lf 9371927876426256826426) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 139104396091597) (lf 111059801817096) (lf 139104396091597) (lf 139104396091597)) (node (lf 3277107) (lf 8781397859094644441110) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1812045835) (lf 3506545) (lf 1107976775717404708) (lf 1812045835)) (node (lf 1071961176731410574) (lf 8043492068447412797464) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131405532717199) (lf 1157555955648282638) (lf 131405532717199) (lf 131405532717199)) (node (lf 140204444672183) (lf 693632409685622798) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 114908697059469) (lf 900803493190197272) (lf 9076897053841562697766) (lf 114908697059469)) (node (lf 1107989974220062870) (lf 9297996768450533867548) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973286937) (lf 1125991177113255974) (lf 5973286937) (lf 5973286937)) (node (lf 69827243729007) (lf 909805195021025294) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 10404224882845128286218) (lf 927836092177694764) (lf 1108016358136594500) (lf 10404224882845128286218)) (node (lf 8523341883) (lf 7600977387255553949740) (lf 8523341883) (lf 8523341883)) (node (lf 1826977) (lf 5534662808028219293704) (lf 1826977) (lf 1826977)) (node (lf 3293461) (lf 16375513108) (lf 3293461) (lf 3293461))) (node (node (lf 1319065) (lf 1117004868713644108) (lf 1319065) (lf 1319065)) (node (lf 12101460473106039078920) (lf 9372081009808703979598) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 69826438094895) (lf 7453376393276635529224) (lf 69826438094895) (lf 69826438094895)) (node (lf 3178821) (lf 1071939182068645910) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9887797121271134789642) (lf 3539321) (lf 135247849472036) (lf 9887797121271134789642)) (node (lf 11879702673) (lf 7527172385566955733016) (lf 11879702673) (lf 11879702673)) (node (lf 5436448841) (lf 17247535124) (lf 5436448841) (lf 5436448841)) (node (lf 16712130777) (lf 675618012786769934) (lf 16712130777) (lf 16712130777))) (node (node (lf 1243039678521868309) (lf 837755297094647836) (lf 111063962566726) (lf 1243039678521868309)) (node (lf 12416622761) (lf 6862963501421172195358) (lf 12416622761) (lf 12416622761)) (node (lf 16846151899) (lf 17248911468) (lf 16846151899) (lf 16846151899)) (node (lf 9445881521099733975230) (lf 9003074035555431710734) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 981886983818403986) (lf 1135002774548742190) (lf 9224480052113669275756) (lf 981886983818403986)) (node (lf 17114325151) (lf 9298077843139431333934) (lf 17114325151) (lf 17114325151)) (node (lf 16175112361) (lf 1098953083653881864) (lf 16175112361) (lf 16175112361)) (node (lf 3293467) (lf 1062958370958917652) (lf 3293467) (lf 3293467))) (node (node (lf 1324087979945549858) (lf 136350381572182) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 99740291233317385855918146) (lf 88519813005320) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13577380161132323242064) (lf 9224470989938833129480) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3162443) (lf 9224443976037650251798) (lf 3162443) (lf 3162443)))) (node (node (node (lf 17043571204107) (lf 3441023) (lf 1071986461069115428) (lf 17043571204107)) (node (lf 33538661834773) (lf 8855148809891132719132) (lf 33538661834773) (lf 33538661834773)) (node (lf 8855378520966094717072) (lf 88520752922646) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13946297033705294348346) (lf 909805195020763150) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 86871620378770) (lf 819744752982736926) (lf 135255903092846) (lf 86871620378770)) (node (lf 138001528610971) (lf 7600896314765679738910) (lf 138001528610971) (lf 138001528610971)) (node (lf 8389369933) (lf 141304022384690) (lf 8389369933) (lf 8389369933)) (node (lf 3227907) (lf 1098960780235292692) (lf 3227907) (lf 3227907))) (node (node (lf 17044242358287) (lf 918834390481076278) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548465) (lf 8855392017465150701620) (lf 1548465) (lf 1548465)) (node (lf 8255299691) (lf 9127100424) (lf 8255299691) (lf 8255299691)) (node (lf 3309861) (lf 693636810550755350) (lf 3309861) (lf 3309861))) (node (node (lf 11879653513) (lf 6862891436130552741904) (lf 11879653513) (lf 11879653513)) (node (lf 59928551661581) (lf 1125988426656464904) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007157) (lf 8781343810401557757964) (lf 2007157) (lf 2007157)) (node (lf 3424599) (lf 10335174682) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 1335443) (lf 3391835) (lf 130852219371546) (lf 1335443)) (node (lf 33538124849165) (lf 6862900443329807499280) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323533) (lf 17248124940) (lf 130306155323533) (lf 130306155323533)) (node (lf 1675407239156768852) (lf 1062926485121433612) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 25840603750411) (lf 734172510832263184) (lf 1108016358136594468) (lf 25840603750411)) (node (lf 33538661720085) (lf 7379454319987958022172) (lf 33538661720085) (lf 33538661720085)) (node (lf 16242081938) (lf 1125988427595989014) (lf 16242081938) (lf 16242081938)) (node (lf 139105067032763) (lf 1125977980355772430) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 13745439023113) (lf 927831144039825438) (lf 129749620391986) (lf 13745439023113)) (node (lf 137451705688218) (lf 9150422816960100646942) (lf 137451705688218) (lf 137451705688218)) (node (lf 6376087631) (lf 141303619682372) (lf 6376087631) (lf 6376087631)) (node (lf 3318163) (lf 84665750994964) (lf 3318163) (lf 3318163))) (node (node (lf 52231030431771) (lf 1116992774085738550) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105529) (lf 8043618185729653817398) (lf 2105529) (lf 2105529)) (node (lf 68726792478797) (lf 1098953083654012936) (lf 68726792478797) (lf 68726792478797)) (node (lf 3260711) (lf 10066624534) (lf 3260711) (lf 3260711)))) (node (node (node (lf 110512261111941) (lf 3244397) (lf 9224281848650087874586) (lf 110512261111941)) (node (lf 91277957943850287122137102) (lf 5829873772398985314328) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858300615) (lf 17248141326) (lf 114912858300615) (lf 114912858300615)) (node (lf 9150688575524852891828) (lf 1062926485121548300) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1187857) (lf 1144003925214478352) (lf 1071947978161668134) (lf 1187857)) (node (lf 101717107859607) (lf 7379517370382741323804) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104422856315822102) (lf 141303619682340) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 114852675792889672658288700) (lf 135249460641806) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269787) (lf 927833893154439208) (lf 1126029657402867762) (lf 1269787)) (node (lf 12685058221) (lf 8043618178033072422952) (lf 12685058221) (lf 12685058221)) (node (lf 778333) (lf 1126029660020228204) (lf 778333) (lf 778333)) (node (lf 3211535) (lf 909818389160312852) (lf 3211535) (lf 3211535))) (node (node (lf 8191075032088930599054) (lf 918844286085726280) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1468220762355195970) (lf 8855365009061525962828) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 130307497500845) (lf 137448081276936) (lf 130307497500845) (lf 130307497500845)) (node (lf 3391803) (lf 108861718052886) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1155085) (lf 3342709) (lf 15838576676) (lf 1155085)) (node (lf 3288719401) (lf 9297933715856727310360) (lf 3288719401) (lf 3288719401)) (node (lf 8781650092566125297862) (lf 141297310679060) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139654554599606) (lf 78069889138702) (lf 139654554599606) (lf 139654554599606))) (node (node (lf 7674638256168252850316) (lf 1080953530968047640) (lf 15972810802) (lf 7674638256168252850316)) (node (lf 8120639543) (lf 9298077833243826683932) (lf 8120639543) (lf 8120639543)) (node (lf 16711885001) (lf 1318980) (lf 16711885001) (lf 16711885001)) (node (lf 115457138711704186097745982) (lf 7453376396575170412558) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 102815008792731) (lf 1144008874291871788) (lf 9076707920249398837318) (lf 102815008792731)) (node (lf 8523341871) (lf 8855364991469339918380) (lf 8523341871) (lf 8523341871)) (node (lf 1712289) (lf 8781289765007005958152) (lf 1712289) (lf 1712289)) (node (lf 3326231) (lf 111055640870932) (lf 3326231) (lf 3326231))) (node (node (lf 417827) (lf 113260637110350) (lf 417827) (lf 417827)) (node (lf 14027399305) (lf 9298276037806919712880) (lf 14027399305) (lf 14027399305)) (node (lf 140203907735759) (lf 8781559980984648679432) (lf 140203907735759) (lf 140203907735759)) (node (lf 3342661) (lf 1107967979624628246) (lf 3342661) (lf 3342661)))) (node (node (node (lf 112711552868493) (lf 3309947) (lf 134148203773988) (lf 112711552868493)) (node (lf 11879653521) (lf 6198817663272125448220) (lf 11879653521) (lf 11879653521)) (node (lf 7583965201) (lf 141303619682324) (lf 7583965201) (lf 7583965201)) (node (lf 16711884985) (lf 8781325797102559870990) (lf 16711884985) (lf 16711884985))) (node (node (lf 47830836387863) (lf 89620667351068) (lf 137452242026566) (lf 47830836387863)) (node (lf 16711622809) (lf 6862999530218191224862) (lf 16711622809) (lf 16711622809)) (node (lf 14698504347) (lf 16509747233) (lf 14698504347) (lf 14698504347)) (node (lf 1056893) (lf 9224443971639603740686) (lf 1056893) (lf 1056893))) (node (node (lf 33537051025421) (lf 900818886352986164) (lf 33537051025421) (lf 33537051025421)) (node (lf 499761) (lf 7822239241346715402292) (lf 499761) (lf 499761)) (node (lf 16712081577) (lf 7453160220494521352200) (lf 16712081577) (lf 16712081577)) (node (lf 3490077) (lf 1071967769371164692) (lf 3490077) (lf 3490077))) (node (node (lf 100066833784994) (lf 1135039058432458864) (lf 100066833784994) (lf 100066833784994)) (node (lf 120410416455883) (lf 10805641224) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507192107217) (lf 8707502790911056789516) (lf 132507192107217) (lf 132507192107217)) (node (lf 3342667) (lf 84666959036442) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1122313) (lf 3440993) (lf 84666959151130) (lf 1122313)) (node (lf 11068532865974057410572) (lf 7527046280379342618640) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 129756332400780) (lf 1157554856002420748) (lf 129756332400780) (lf 129756332400780)) (node (lf 139104664576213) (lf 8707610877302113878028) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9961593097067841052682) (lf 783715955024183312) (lf 11140628518) (lf 9961593097067841052682)) (node (lf 134153036562613) (lf 7822194192156302082076) (lf 134153036562613) (lf 134153036562613)) (node (lf 48933972254741) (lf 17248239642) (lf 48933972254741) (lf 48933972254741)) (node (lf 1144052860663316666) (lf 8707610878401625505806) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 84626873552489231146975240) (lf 981871586225709086) (lf 137447141310514) (lf 84626873552489231146975240)) (node (lf 4094124061) (lf 8043681222930297585694) (lf 4094124061) (lf 4094124061)) (node (lf 8523604055) (lf 1157536168196784198) (lf 8523604055) (lf 8523604055)) (node (lf 3482023) (lf 1125984577425457172) (lf 3482023) (lf 3482023))) (node (node (lf 86441664369572614550798350) (lf 918836589504331834) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 9445588753034933305504) (lf 8043699252721969889338) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 68727060930605) (lf 747672308289945608) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506473) (lf 1062931982679572502) (lf 3506473) (lf 3506473)))) (node (node (node (lf 110512261243017) (lf 3309935) (lf 9076870025646728658970) (lf 110512261243017)) (node (lf 105015105872015) (lf 8043483061248158040088) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858267791) (lf 88520216051726) (lf 114912858267791) (lf 114912858267791)) (node (lf 66528440148023) (lf 909804095509397516) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 82208726765350394861289480) (lf 774708756306296856) (lf 9076689888258703278118) (lf 82208726765350394861289480)) (node (lf 135802505322663) (lf 7527109337371195686940) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401685) (lf 11140382753) (lf 5973401685) (lf 5973401685)) (node (lf 139105067245757) (lf 909805195020877838) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 32437539397643) (lf 1144006675268616232) (lf 1126034055449444402) (lf 32437539397643)) (node (lf 16980091053) (lf 7527055302971760164908) (lf 16980091053) (lf 16980091053)) (node (lf 729169) (lf 1126035157578367094) (lf 729169) (lf 729169)) (node (lf 3440913) (lf 1107976775717404692) (lf 3440913) (lf 3440913))) (node (node (lf 1318945) (lf 1117002669690388552) (lf 1318945) (lf 1318945)) (node (lf 1638599) (lf 9150666036628746534988) (lf 1638599) (lf 1638599)) (node (lf 1080994217999302828) (lf 1098953083654127624) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3375425) (lf 134150485868566) (lf 3375425) (lf 3375425)))) (node (node (node (lf 42334217674763) (lf 3309943) (lf 16778215460) (lf 42334217674763)) (node (lf 3288702993) (lf 7822230218754297856024) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125265038) (lf 270356) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13872528070710259515480) (lf 1098956382188765198) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 1237139) (lf 711654507528044572) (lf 13288128580) (lf 1237139)) (node (lf 3825541145) (lf 8855419025868775440412) (lf 3825541145) (lf 3825541145)) (node (lf 1794139) (lf 17248600134) (lf 1794139) (lf 1794139)) (node (lf 140204578889919) (lf 9076689875064563744782) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 120409073885339) (lf 900815593925050414) (lf 9076870052035007725642) (lf 120409073885339)) (node (lf 12819325087) (lf 9298276000423524368428) (lf 12819325087) (lf 12819325087)) (node (lf 1876131) (lf 74769206771720) (lf 1876131) (lf 1876131)) (node (lf 3473689) (lf 137447141163028) (lf 3473689) (lf 3473689))) (node (node (lf 1315075283132653602) (lf 1144027565989544014) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 50033081294923) (lf 88519813898248) (lf 50033081294923) (lf 50033081294923)) (node (lf 139654084813006) (lf 8781713103371979554824) (lf 139654084813006) (lf 139654084813006)) (node (lf 3260743) (lf 9002920917566147346454) (lf 3260743) (lf 3260743)))) (node (node (node (lf 112711552966797) (lf 3416479) (lf 1071965570347876388) (lf 112711552966797)) (node (lf 11289668611578937106466) (lf 6862900449926877265948) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 14027448465) (lf 141297310793750) (lf 14027448465) (lf 14027448465)) (node (lf 69827377979451) (lf 6125012664882062114830) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1252047977422454807) (lf 1116982328255512604) (lf 135253487173706) (lf 1252047977422454807)) (node (lf 67624059232283) (lf 8043591150937750011934) (lf 67624059232283) (lf 67624059232283)) (node (lf 6241869909) (lf 16778535034) (lf 6241869909) (lf 6241869909)) (node (lf 2105597) (lf 82465788182548) (lf 2105597) (lf 2105597))) (node (node (lf 85837127663781805736230924) (lf 98966985949236) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 96718788214909369626001440) (lf 8855355988668131672116) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 136355549839528) (lf 9224047651573859532808) (lf 136355549839528) (lf 136355549839528)) (node (lf 3473695) (lf 1108016358136594452) (lf 3473695) (lf 3473695))) (node (node (lf 22542605918217) (lf 1144052854756982908) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 88519813398536) (lf 1679437) (lf 1679437)) (node (lf 9445818464107209818288) (lf 9395404812) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3359055) (lf 1107970178647621658) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 40134926082057) (lf 3539297) (lf 1107970178647736346) (lf 40134926082057)) (node (lf 129754989985965) (lf 8043618164838932889616) (lf 129754989985965) (lf 129754989985965)) (node (lf 43435743043599) (lf 88520215658510) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104933028021) (lf 108861046964236) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 113810124972175) (lf 900809545336029200) (lf 130853024677926) (lf 113810124972175)) (node (lf 1499191) (lf 7379481341585722294300) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400518164) (lf 1318948) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727732084845) (lf 9224119712466432475150) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 101715094462601) (lf 1144003926154002462) (lf 1098987168514752562) (lf 101715094462601)) (node (lf 8389107765) (lf 8043735266125826129950) (lf 8389107765) (lf 8389107765)) (node (lf 8523603999) (lf 1098987171535028294) (lf 8523603999) (lf 8523603999)) (node (lf 3211529) (lf 4563697684) (lf 3211529) (lf 3211529))) (node (node (lf 122606218076311) (lf 981886984287633466) (lf 122606218076311) (lf 122606218076311)) (node (lf 46734412161093) (lf 8855419042361449857082) (lf 46734412161093) (lf 46734412161093)) (node (lf 13429734148749316948012) (lf 9127215112) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3457327) (lf 1125982378402283542) (lf 3457327) (lf 3457327)))) (node (node (node (lf 900812294652502148) (lf 3441009) (lf 91262820859940) (lf 900812294652502148)) (node (lf 855780697969049742) (lf 6862900447727854010392) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 113813078204559) (lf 1062927586042937358) (lf 113813078204559) (lf 113813078204559)) (node (lf 1684415537855774774) (lf 9003074034455920082956) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 82209907429036952849055752) (lf 819744752580083736) (lf 9003083055948826001446) (lf 82209907429036952849055752)) (node (lf 1107989974287311014) (lf 8043618171436002656284) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8120901717) (lf 91270270189606) (lf 8120901717) (lf 8120901717)) (node (lf 1153060609606910140) (lf 1107963581577969678) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 50029859659787) (lf 837764099630121004) (lf 1099008059235991620) (lf 50029859659787)) (node (lf 4228341815) (lf 8855247897879028072492) (lf 4228341815) (lf 4228341815)) (node (lf 1827033) (lf 630578717978099720) (lf 1827033) (lf 1827033)) (node (lf 3178773) (lf 13556596756) (lf 3178773) (lf 3178773))) (node (node (lf 270353) (lf 112161125482572) (lf 270353) (lf 270353)) (node (lf 48933166964805) (lf 9372062994310682837068) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826572574799) (lf 1071931485487398920) (lf 69826572574799) (lf 69826572574799)) (node (lf 3506497) (lf 891795194289471510) (lf 3506497) (lf 3506497)))) (node (node (node (lf 42334217805837) (lf 3449251) (lf 129749620244516) (lf 42334217805837)) (node (lf 7583703057) (lf 819738700836945944) (lf 7583703057) (lf 7583703057)) (node (lf 5436465225) (lf 10804936724) (lf 5436465225) (lf 5436465225)) (node (lf 13872528070710125068344) (lf 675618011847245838) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 46732801155093) (lf 810737553593761820) (lf 16375513156) (lf 46732801155093)) (node (lf 12416639145) (lf 9372080982320913285148) (lf 12416639145) (lf 12416639145)) (node (lf 12765696389844770185290) (lf 17248632906) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 140204310257855) (lf 9076707889463073259534) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 837756402579759250) (lf 95668451065902) (lf 9076870070726705397868) (lf 837756402579759250)) (node (lf 17114325175) (lf 9297996778346138517550) (lf 17114325175) (lf 17114325175)) (node (lf 2007269) (lf 74771354255368) (lf 2007269) (lf 2007269)) (node (lf 3195163) (lf 134148203773972) (lf 3195163) (lf 3195163))) (node (node (lf 30239724216359) (lf 1135023665269669972) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829040082955) (lf 134151224172660) (lf 58829040082955) (lf 58829040082955)) (node (lf 139654017433774) (lf 9003083039456151584776) (lf 139654017433774) (lf 139654017433774)) (node (lf 3457353) (lf 9076861016248450646038) (lf 3457353) (lf 3457353)))) (node (node (node (lf 918828892453732493) (lf 3539325) (lf 1071967769371164708) (lf 918828892453732493)) (node (lf 1482805) (lf 7822131141761518780444) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 10067386390) (lf 16174948553) (lf 16174948553)) (node (lf 69827243499579) (lf 9529753614) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 100615985504407) (lf 774708756708950046) (lf 135255768875116) (lf 100615985504407)) (node (lf 94905178124558541550665754) (lf 8043600158137004769310) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241820749) (lf 141303082745906) (lf 6241820749) (lf 6241820749)) (node (lf 3187075) (lf 82467935666196) (lf 3187075) (lf 3187075))) (node (node (lf 846764701413228684) (lf 1144013272338382900) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564833) (lf 927840485056823348) (lf 1564833) (lf 1564833)) (node (lf 7449976939) (lf 8707556831907562078216) (lf 7449976939) (lf 7449976939)) (node (lf 3195173) (lf 6125012669280108625942) (lf 3195173) (lf 3195173))) (node (node (lf 101716168335497) (lf 7379382255796850196496) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928551710733) (lf 1098966828892192776) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846348531) (lf 9076473701182937939980) (lf 16846348531) (lf 16846348531)) (node (lf 3424597) (lf 8707610884998695272474) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 84122371432581) (lf 3260771) (lf 1098962979258925082) (lf 84122371432581)) (node (lf 1433647) (lf 8043681215233716191248) (lf 1433647) (lf 1433647)) (node (lf 61029271330831) (lf 747686058359308302) (lf 61029271330831) (lf 61029271330831)) (node (lf 139104664330421) (lf 134149814779916) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 113260302041231) (lf 981874338628845584) (lf 91264028917798) (lf 113260302041231)) (node (lf 65424633258023) (lf 7527082315773431414812) (lf 65424633258023) (lf 65424633258023)) (node (lf 65427317907527) (lf 108862456250404) (lf 65427317907527) (lf 65427317907527)) (node (lf 68727329366109) (lf 111060204470286) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 972865490711134344) (lf 819747502097350696) (lf 1098989367538040882) (lf 972865490711134344)) (node (lf 12685107381) (lf 9298140884738121613342) (lf 12685107381) (lf 12685107381)) (node (lf 17114587343) (lf 1157559258209747018) (lf 17114587343) (lf 17114587343)) (node (lf 3178765) (lf 135247849357332) (lf 3178765) (lf 3178765))) (node (node (lf 105014031999119) (lf 1135009369000722467) (lf 105014031999119) (lf 105014031999119)) (node (lf 1459212463857246274) (lf 9372080998813587701818) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 139104396091565) (lf 129751499767816) (lf 139104396091565) (lf 139104396091565)) (node (lf 3309875) (lf 9002758787979561713686) (lf 3309875) (lf 3309875)))) (node (node (node (lf 5033271307) (lf 3539313) (lf 409636) (lf 5033271307)) (node (lf 8781505959783715618958) (lf 6641584554839210524696) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131406606491847) (lf 1098966829294845966) (lf 131406606491847) (lf 131406606491847)) (node (lf 139654621749490) (lf 78067741655054) (lf 139654621749490) (lf 139654621749490))) (node (node (lf 114908697059465) (lf 918823944382414872) (lf 557106) (lf 114908697059465)) (node (lf 1515577) (lf 9371783744745506291740) (lf 1515577) (lf 1515577)) (node (lf 8120901657) (lf 409633) (lf 8120901657) (lf 8120901657)) (node (lf 69826975227999) (lf 1062927584633323534) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10404368998033204142090) (lf 94568939438124) (lf 1126030756914511940) (lf 10404368998033204142090)) (node (lf 4228309039) (lf 8855355984270085161004) (lf 4228309039) (lf 4228309039)) (node (lf 1777873) (lf 6124958618387998687240) (lf 1777873) (lf 1777873)) (node (lf 3326229) (lf 16509747220) (lf 3326229) (lf 3326229))) (node (node (lf 1319057) (lf 1135019264605519907) (lf 1319057) (lf 1319057)) (node (lf 14027399367) (lf 9372081013107238862932) (lf 14027399367) (lf 14027399367)) (node (lf 13503584177088541573198) (lf 8707754990291166740488) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 3195205) (lf 1098960780235522070) (lf 3195205) (lf 3195205)))) (node (node (node (lf 86321394720901) (lf 3187075) (lf 108856349327396) (lf 86321394720901)) (node (lf 16174686383) (lf 8855355973274968883224) (lf 16174686383) (lf 16174686383)) (node (lf 7583965261) (lf 108862456250388) (lf 7583965261) (lf 7583965261)) (node (lf 16712130745) (lf 675618013994729486) (lf 16712130745) (lf 16712130745))) (node (node (lf 1243039680132481045) (lf 900809546141335580) (lf 129755660517446) (lf 1243039680132481045)) (node (lf 12416622745) (lf 8043555122140730982430) (lf 12416622745) (lf 12416622745)) (node (lf 14967070875) (lf 15972810785) (lf 14967070875) (lf 14967070875)) (node (lf 9445881521099197104318) (lf 9076861011850404134926) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 981886983952621714) (lf 1144009973803499566) (lf 9076897093423981297774) (lf 981886983952621714)) (node (lf 516157) (lf 9298239972726016966702) (lf 516157) (lf 516157)) (node (lf 16711983305) (lf 6124994647185017716744) (lf 16711983305) (lf 16711983305)) (node (lf 3375389) (lf 1071965570347876372) (lf 3375389) (lf 3375389))) (node (node (lf 1324087980348203042) (lf 138549404860502) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 99739700883462732043010058) (lf 141296371138568) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 111225898279995991998988336) (lf 639588114242846732) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3195211) (lf 9076897045045469675542) (lf 3195211) (lf 3195211)))) (node (node (node (lf 25839664226315) (lf 3473791) (lf 1099008059235991588) (lf 25839664226315)) (node (lf 29140480991253) (lf 9150296715071022415900) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698586259) (lf 1062938032812687382) (lf 14698586259) (lf 14698586259)) (node (lf 13946306040904549089338) (lf 1062927584633061390) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 100065759912082) (lf 837759151492251678) (lf 137454926381166) (lf 100065759912082)) (node (lf 104466222637210) (lf 7822257243650597011486) (lf 104466222637210) (lf 104466222637210)) (node (lf 6241755165) (lf 141300532297796) (lf 6241755165) (lf 6241755165)) (node (lf 3252619) (lf 1107967979624251412) (lf 3252619) (lf 3252619))) (node (node (lf 34636696870935) (lf 927841589735833654) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548449) (lf 9298113875234985246772) (lf 1548449) (lf 1548449)) (node (lf 7449960523) (lf 74770146426888) (lf 7449960523) (lf 7449960523)) (node (lf 3326245) (lf 8707556839604143472662) (lf 3326245) (lf 3326245))) (node (node (lf 12416524425) (lf 7379400270195359711248) (lf 12416524425) (lf 12416524425)) (node (lf 100344827939109294114947084) (lf 1157562552315494408) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727597867093) (lf 9002704739286475030540) (lf 68727597867093) (lf 68727597867093)) (node (lf 3473751) (lf 10335322138) (lf 3473751) (lf 3473751)))))))
set_option maxRecDepth 524288 in
private def p40484 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bcc5b185d5010a30f293fc83d24fb2054399527b84ae119c05952758dde1bb493a9245170949e61fe840f177149de16882d3165a00bc53252758aae09dc9255273840601e2938c5f124db155c2a952578a02495c56a86aa973b06d416984bf0222496c32b4ad590ea1d9e40a8766957f17c42a94a83973a2b5455f813915052e769368b0b025a2e72937c0cf198717d42454773991e33cc17a8cc28e271c4c3b94c0f981e0fd468251d3a3a6178a936c13302562c82935c149013d49a60da850101a6495a67dc1b519f533e61b781130f661d3642b874c979715141c6838b013203225e4c28b24952e0e37986ed0dde2f2c3788bc9070e0e041458b830c02499467c52678f660dba0a2c38d070205140ba52658de21bbc2fa85570c49482e905836ea3f31bcc376854523f21752931c1b5022a02dc3d1c74d10ae1cba152c85d054a1c4c3d152618a820e341c3800b0249497e1c683870a820482409c81302d949761698653022a496e42d9259902a1d4292bc31d02dd48be300922ea4ab0b3432b52538de61bc40f58574a34714d4398c74d10ae203a387c70f0e6134864198d0990f61da267dc1150ec205ba67bc6370f362126430884899770bd48c74c9b8386071c64d4ca39a120fcc6904bb78dde1bb43798bcb0a8a0e341c58381019608745128b5100aa16446074bb399f6468c65d4b738de61bc42a28541079615b25a2cbb70dda1bcc5d986ef17722dcc2c7923f16892dce5db8cf719461bb49228b7304fe3192928c39f24520742927c6f30de207ec2b7524d8e261cd2925c6f10dde17d4312524990b2195a923c7bd073d206640c854aa32b152c8ca83e0976f2edc67286f30dde15642d55245870e0e041454bb78de21bb45db86ef17720e1c1c085fd0c020a545b947618ec221bc3a552438e1e20e2920c00b043948fe1c58381042d1f5e42c883b0fad48f62aa856ca477002c00452398faa215c41b47918e261e4291bc557093548d60668008a46746043e4523184ae119c2f1522f862e1aaa916c31d0a02195c355922b90a621b6437886ca4531df43e2c8090f89489e2ac92258bea154a911c7130ea5009e0138008a443180467ccca718ce09fc67c521f87361ef62a587bd10be206290ec38d070205e290dc39500860f8290cc6ef0b55485e180815ea42b064c0ac51bd80361e0438ac85f0e29077e3c181de8f171e2c8de83a6a427034400452118512074a907c6ed0a3e15228fed1fb23f92a4e9078311061a2a4a907ca8b06362af2906c36f0caa482e38687b2a41311c41e551f98a761bb48fc520782960022902c329240706ec0ba51ff8a6a47fc36252018a6a47648ffd1ef1015459e0dd814d02e930260dd8c0890f321e443d886a989306ec191834b071d302e1c1837322cd28ce04280831465302628c854896b73024605838e9493312c624838e947728ec0408a488f631ec41b74b0d890a121c2fd84ec95c32c34042808315c12c36586808116b547f60f48200a3e347c41b751fb839208028fcc5d1089d3cbe14e8f2ea3ef17dc31f51f58e26205a42ac1e105691c363868854902714d43b0886f10191e4e437879280df06ec03781768feb21bc3fa47118e22204c29a47ed902a1fb28f9c36f23b247c63d791ef90f621e23a0c8610e811d664258758995732ac656838ea3db17dc2a951eb864e0a328f4c5550aa5479e1938261071d04760de811c834b06e40d251e5998633041c751e3996232cc1c751e186960bfa8efc57b1e7131566288c55071d048e0de812290cf202443351dd8f0a476e42587288d931b9428786c88f4b21ec3d251d98dca1b228ebc86f0ec1475637585e123a70dbc41c883b0f69474642588628ff721ec3fd51cf90661fbe43d87ee904b217c41251cd8f06076a8e5c81b0a95472607691c78f0e1d0e416874296631bbc5988b5ca38b002c20751c38f3a0e923e8c8090fa1470637e87588e171c2c3c551bf8f160ea48dec70b0fa51d5e0be814301261d5c393c8610e4d46960e2829f234a46828ddc393038a1bcc378856d0ade0ecc0f583a503b61e763e888090f111c0e3ce87030e031c0400051b98de61bb42e747e190961f828dbc03d236b0e7c37bc7bd0dee1bd637a8000a34307148d051b38aee152a3bfc70b0efd46c61c38381051d45ee000917b03a51cde42f8736a35f07148d747838a961e0c430881aa35f088c0ef51ad8dde1bb42fd9189a3121a328d5c1c5053e463e2a5918f04e946a62a0849aa34f058c07051a583be45ac3cd51a3853a32128d0c29f04e9207e40f854aa33f1e643bac85f0ee946768cc918f0a95466e1458624a3330a04139471f90be1c7a8cbc3950af61bfa8cad16f0fc1464e14191918a9609cc8c7c81f231b20b43ce46fd90961bf28c5c0b901412d7e8c183e496631bcc3778b5f166146261c0837905fd461e40487e48dff0f8c3f086ff230b1bf40005183a2e61f828c0c85f0f7945fe37886ed0c7d45f61ca854a96bf1bcc37785910b262d7a599c1df0df71bec3c14b319666163459847078a962084382c7070e0a00028bdc77510be1bd28bcc16300b945de1d487cb0df71bec37cc6f9000145d643087caa2db45b466751738dfe45c640e854aa2df212c40e516d882a335a8b5c8610f0545a60e281de84df071c1374271838e09c28b3c1c9046d459623182550bc1) (ReplayFast.packedGroup 6 0xb748f540cb837e032a064c1bf0191031e0df80c682e706ec0b94177837605da0d6c1b9035906a60dc81a88bdf1bcc2f749ef8dd64592092c1bd0249047e0de811e824306f409041e58392079235cc6ef0d71079e0e481e683d307240f441e38392078a370c6ed0dc119a63788668834f06e40d341ab837206aa36fc6ed0dbd1b7637686dc8db71bb436d46d98dda1b6235bc6ef0d6d1ad637786b48d671bbc35947b3837e27ba037c32d00dd1e360f8836f0f66215c3c647b986de14d48fa87b88f5f1ebc1b74d1986de1eec3dc4d158326027a687c4430761341605c807499ff03340c9815e997716042bc90e8905715dc87c44518a9645bc415444b84464242120c4510a72112a11dc23b06ea090265ac3f3232d32ce2bf85771a312dce9278b7296a315f45a84867a2ea1dda3f2c67f10ce1f92431c57d0d7a218a641c00b246931ee8ba879a98e3128c1d446fd80821bf23ffc7f310761ffa637c4e707d9311e37786ed09ca1a2a426c82d1099074e0e181d290cb20b44324c41988e310468a4c659966088c6704c4b8d2e018a623c41b083a343a620c4171a3509d60e382748f9721843e583a587260e9261ec393072233fa5fcc1c324a12f7e2bb881e979b2ef43e6481d8afa1a5c8d9867d23a220725e2c393237e45a25dfc393238645a25dec84b1055206e40d91b290c719fc8b988629773071c8c74bb7a4c248720efc393038a077a5d9c1c719752e165c28c7117660a8465a4ba7819a064c0814ba5872645da5cfc02d013d2e165d9829f054631ea5b1c78303b92d4635e85c49697064c052482990c220a2411c8230a952cf659c866f16952cb640e917c964707148e64ad7810602145714a19968a1bcc3778ba70b6e2cf42c78ba88e532b8450c46fd82fa024c00086fd0e511d4e0d980d5059e04522d8c5b10ea52996009824f00a2498a512c60f0c3a154a4f7c47b04d6032241cc3310d6d1f6e23885488bc31bac2f0478b8c3e1ad23b4c6ef05c2185c3344179837605e23a8c31d0d511cd62b2856700691cce25a80e702211cc60db805309fe05ba1c6c1b3063201440b7417585020a247a241458002470409e406585a612fc29a87310221018e399875100c601ec37786ed13de2e0c1c683810e6a003c05c8009144a01940db825708ce02d456b872b02ea481c0a2814d10f6049c5cf8b23178a1da419d850b031d1cd693a838707021bb4377854109362efc3788bcd0e6a1bb4377838d070e15040928a6524ea126c5df875113de0e045fc8c6701aa041c56b8c83246a05d23a8c00b0ea11cce37786ed243a2b5c032d2750dde1bb42a083870702126c5df806501b21cca033c78b03b9018e93a8063188e3102031c06300ce0f143a8d2750dde1bb41c68541070e0e0414a8125188e126c5c28a6518ce035c5df406780ce2e0c37786ed174a118c3788bcd0976018c1d083bb0fb2205442d92750dc60e1c1c08295188e49545c240678dde1bb45d2838d0a8a0e2c00780c9144a02a403347358c061cce1478b848a5f17e48bf40678dda1bbc1c683870a82049453292750de22f345c180130e662fe461e8bde80c7019c03185450dde1bb45b98555081e2edc5dc40678dde1bb40338ad70a8a0e2c1c68063019214bc5124733897e119c12b81b7002602dc1de85d58e6a16c63dd87da8a5f1bb4377838d070e15040928a6524ea15141e5849b174a2efc00980d517bd019e37786ed13de019c004806b00d216c45a84067871a0e04068817480cb49d437786ed070e0e04633829518962e141408c5880c71bbc37686f1179a1d4493b8751249214bc37686ef00c628940db800f00ca205439980b5016e175441c883b10b21bc45e686e300ce2cb40178a65097e31ba2eac04717061bbc37686e30a8a17842f18bbd0b0649e467f406783d6011c37986f10dde1bb42a2838b070215bc2aa840f043a2ee402a8b5080cb1bb43778063144a1d442979249001e1bc45e68b830dc61e3c41e85e10b6a17540ea81fb165a0b440f840638ea2003c93a86ef0dda1bc45e6838d0a8a0e2c063802d0056011c5968a6505a212fc0328067177e16c45a8806315ae497c18a91b1170916c637686ef177249d45c186f3040616442d88d251a0a30f46324067a4ea46a2032c6ef0dda1bc45e684bf008e49d42a0806700ca2d4456b831916c6497e06a84fb19f514be00792750dde1bb43788bcd17060e342a28541071614bc296846708be28945dc80c7005a00ac0338065008e2cb45328b5115ae0b4418c8cfb01aa2d8a924cb830dde1bb412a8257165a00b45124bbd8dde1bb42a2853b0b6a10742278bbc987b49d437786ed0a82124c5b147518dda1bbc3a88a650de22f345d284bb1706118c93a86f30dc60e1c1c0857503f600a414a8a25170a095c16685d50b6a178441c883b188e49222eac5450a760e2c1bc85d48ea330f407186ef0dda1bc45e68ba50976003c37181b505a6044c3a8881510b631be32b8c47a4ea1bbc37686f1179a15041c38381052a126c5c28603177d30f637686ef24be299461e86ef0dda49d42a0838707020a545c28c4718ce035c5b14c3d8dda1bbc92f8a650a760de41c681ad164630f46374c478dde1bb429d8379071a06b45918289188e30f637786ed01ce2f0a5b1c49b177d1756227823f0dde1bb45de8b8316c616ec37786ed177a)) (q (ReplayFast.packedGroup 6 0x158c01953478af62cb29a2c6a10f711f2e20b87cb24352e8e1fb8c0697431bcc3778ba10b1e2e8a94fd29f00694d0e0e48552a68318a4362533f99ba32641058c06a67b1a3c679533ba4321514204533982f2055a691cd2307e63432409c1b30632015c40953378016484a99ac5f90aa54cce90c8cdca51b4a342cc523d87e6332290cd21907661bcc378923ca6630a240e85219a4320fbc2aa86f30de215bc0f586ef0b5a080c664932f857a326290cc6f30aaa486237fc3950dfd4cb62ac8552a6570e94667530ba616338298ac1c326294ca637986ed07160de411c8237087a173a623c5fb188d4c9e0be8092a64b126c2435323a452074a990c6f30dda10d42e7531f87de0e6a98ec8650cfd4c6e11181daa633010438253178afa208a98ac7bd07394c4e4af85b712b103e607c81a8a62321b43db530fa2e649fc8bb405f82ae017c04e530d853a2ee28e0c03b2381463e01d918ea61733cc35e8cea97930e1c1c08bc8a6131ddc8b581dc98cb1bec0ee4c41988231923e5c7cb0fbd319663291baa60f1c743e95305a48621fa981c40507d14c063f9887ea5ff46041cd8cc8a5fb48cc1d25285874a4a143e452fb8b9a1b8297cc1b7101a202c387874d016a0da408a52f783f2079a97ac25f0bdd4bce1ac81aa986300bc1718124875713041d54c2f985e30c42a452f18bf613a40688488a5df0ecc2b852ed86a64bae16c82b6a5d3097406546358c9218d28d9c21f23654b9e20a83e0a5cb147c22352e3833208bc05247258e4a1f9a94bc3f3252d4b8624684cf09114b7e14b81e6a5bb01743909184a5b7021405a52d9853e077296bc0cf1f794b561a782fea5a70a8c0ee52d1891a121a967c48d09054b3627480d125154b2e1518e5ca5930a8413a52bb89464aea956c39525594b1e21291cf0bc14b1614f8270a58707ac0ed52c1898a048295fc2650bdd4af635084f30f714aee1518636a57311b41d652b7878a48728f8d1f10d8d4ad63f083e2a567124c43d52b1891a21ea94ac3b1075e11ac94a52af8f8a0e7a94ad295075d4ab68c292830fc221ba955c6930d160c9435c52a989de0e7a953c00b006d4a9619586b8a54707942e58574a5430b6c334529ba53601ca216c42d077e0eb215ec39b2452073a15dc2bd06e60aea94fc1eb16454a761db849d074d4a6e1968216a533087c8b4529787c6133c244848d073d4a561e1928f251521be1d9886e9ac70a7c6b15293899e4a2a172c5710ada0b94334529183fe19a2947c4dd0a9102ee05d80a0a51b209440c528b8bf6122a944c0bb00e14a1e0fc81e4a50b46041cd52838dee0e6a153c1f9054e079a596c3e10fc22cb2940c46d0bdd08ae11581f583ea079293dc1590376152293cc5f324d949de1509230a4eb0b4c3dc525f83de073a92ec4150751495e1519168a4ab1dc41b75251882205ec052524f8fe620328cac39507e64652924c7a70f6148c61408270a45f0adc916c2d901f9487605c8034a4230a5c0f581e6a4131c14903c79f04e147d60f481e503320bf616b82b885f70bec17e51eb850609c217ec2fd071d479e3408552a39b214c43686a6a387203c3cc51c18152016a8dfc3b9074d21be43783aca3670a5c0f451b188220ec28ccc1eb03c9464e11981e4a31f02a48c2872100b545fe1408b9d84e2467c0e94a65909218d251dc7111101165634a85d90b2928ce3cb870890f70fcc1cf486f88220f82430c2750f421f9a42fc3f30735215e2ef8855a4862032425c1c72325210e2328a6480cb06d403248418366495a41dc6e7245920b6374925c904f12e492f4821946628ea3a9c4b90ea520563748b9c8e6706d439947518dce1d42404c6e9245d200616e91e68f770b5c42a439f87220e7a32bc6e90cad195637486548ca31ba4328464f8dd2193a0b6c1b302d905ae0d9816a82df06cc0b746c58dca1b12363c6e50d8d1b0637286c08d871b9436140af836e02ba058c1b701610e661c88398873b0e441ce439b87220e6a329c6e90ca51a9637386a4839f070c0e743a787260e9a0e8c1c303a107360e181cc816f06dc05b40b3836e02ca2eec6eb0bb9178e37585e2822b06d408a4111836a0442087c1b5021d044e0da81128d4f1b9c35346ab8dce1aaa351c6e70d451aa637386a887c30e541f043e3872a0f8a1efc39507bd0f761ca83dc87cb0e541f245df8dd6177a3d5c7bb0f551e563dd87948fb3205440047ad902a1f623b8c8150ee100063d680008f431eb43d047478f5a1d1a39fc7ad0e7d1c963d687248e3b1eb438e475d90121d723a2c8090e891cf6404873c8e472024391471b90121c6a3f9c83b0fe51fae41d87ea8f2f20ec3cb47fd90ae1ff23fbc8570fed1f5642b87d4900f21bc40347e990de1fa23d3c86f0f4d201643d8804902f20b4421475b905a1d6a39dc82d0e75204642588268e43212c390471790c21c5a407c85f1081152e410854a8a6b205c29a480d902214d2405c80f0a691ede40685348f6b202c29a436f8f6e0dba384c7b506dd00063848000831706c40c5418d836206320c7c1b1031d06260d88188816b06dc05a517d838e4662139c1c704e507760e281dc83b307140ec41db838a076a1d4c393075106460d88190905715f4415478b8dde1e2a41cc6ef107145de0db927aa2e71bac918516f838648428b2c4c124113d16238840a9a37) (q (ReplayFast.packedGroup 6 0x49c4d189bf008e05b43af87670fde21d435385fd0bfe1804071853b06f206b450783a12432151491b840900f61bcc2a08387070201dc04b849b052a2dd45be851308b216dc2124b2f8e1e1d924d1c54524324ccc20489a2965304243dc49a393462d124dfccc90de21bcc104856d2666151490c84090766335c2c083950dde0fcc59489be9657070c3de4b298de21bcc104856f19ae4ccc1f9869719ca07ac1ca86ef0bea49943118277091a2fe464c4b1385a612fc32a8a238bc2490c42c4a21838a2d8a4dfc9bf243d283e51183810716486410b8a2103aa082466b86f30de215141c3807b165215bc5898201001e102437185db267e2cbc5078b45167e092c2dc84670bc249fc05a4b299442087c59486ed144207541c5837904721bcc20885ce965308248dd8cce9627082437986f107160e1c2b7856d005a0802511ca2103aa08242a2853b089246e46678c41184d28861c5838707020de48f1820916e5019e0e284a30546019a50cc29d04e10c0e5cd812b15a50826181820919ad267e020932681231c9c0484783a432348c69442098f0633242a283032432102450c8cdd0de61bb410485d10b9e267c005926117962fac5898a230b1e297c510801300222e842b18b2894471bb437982090b9e17445e585450606486420486ef14c2288c00980111742158c5954b1397d60e041c59219042e283c522801300224cba4cfc99f0a9e484a4cfca19243233744cf8c8f19e6011426a8c990386465a50cd219247a33723c1d333180e0fdc1bc86ed0de608242e784110a9a1e0c1c0838707161bbc8f2868b038e4ccc2bd84cf072a460a4cfc6ed0dde15348c447838bb648641c0838b043a0c0c2a2840d0dda1bcc10485cf08221bc4377838706f21e0c4cf8d29195630542bd803f04160f845a18b411a561f724cfd21907020e2c10e933f060648642a2840d0dde267c5a147838f06160490c86ed0de608242e784110aae34946538d07182600fc10583e10fba1dd48c081cf07360ecc929499f8d2e33722edc38b070e0e041bc85db07ee2d6c1f985dba432303a104c5db0ac608222edc3030bb6335a371c00b1a09176e67083810716486410b93330a8a0c0c204855719920fcc50c83ad19ca0fcc1c0838b2432085c2a2830308120e5410481eb0de21bbc2ed8b431682267c64c45db8a8a0c0c29d844d243210245a283810716085c104854d0de21bbc3768379267e176c2dc86e30b1e2cc411c809b01320784589807700ea19045c58bb7000618b407d8a6101ca321250cc5450a76111c8b68a188bab17541dd45db8a8a0c0c90c84090aae0e1c1c082950bb5270e3ba81d0933f18042ff8bf88dc71bc43778bb50b1e2d022edc6f30de21bbc5d88baf0c022dba104d333041248f49998bab041216446709219060632cc65081c30aae340c68f839110461dfc8b78c62841333845a49219060632cc37986f10dde15141048ca1038615d42048d030766270c90f420999c22d240318bab0b724ccc2ed8b470606153437886ef0dda1b8c2a2853b072a2e0c5d48b5d16562ed44df844d01360b4431f8bad162618ac259850f03620d24654865510a221748f78d190d8a08244cf4bab8a9a1bc4376863f16924ccc37986ef17062ec437786f10de62f1c0318303194618ac5e04b8386064cea5a4cb472666338418192190de61bc42a284092696155c2ba8b49170614bc91e8baf175618ac6754b498766153437886ed0c7e163c2c68545060648642048b4519664d5497f8d2d1a1a2d2465652ff8a9a1bbc376868b099e0f7497f87dca6ab0e5490c830319661af43368ca91946070c8c1d18307b92d1e8d88b4697771c344054b498722070c41188190efe46040e9860507392d1e1818ce122da0e041c59219042e0c0c2a2853b088e4ccc37986ef168e2d245dd859108122ea25a3c3810716486410b83030a8a14ec223933319c22d1c2c99354968f0e041c59219042e0c0c2a2853b088e4ccc67086f3168e16349aac409143111462288b50a6a3207c9a6d18d04e14d2e1818cd6a47f1bcc37886ef07160e045da8baf0b1e085c5a05237a43248fa8fcc3ef00f134ae30091f89677459c00449a397061634031499f8aee206441285990aae1a5c69547838aae34b23b9c1c50f0646ba181d219060633723abc3930e0d0c0e2a792190a8a2cec0bd830309ce03449a98159081e01ac90943038eae2cec623838106f20c0c3b98cf3191e267c2ab8ce4933f0e0437786971346267c40e812d24062af23b9cc470ee547e63ba81d296772cec64791f9188e0e041bc84e701a2485a8fcd34b0a9a150429d83790352139c068923709112cee623934b06f2049c29d81a919e60de41c083030dde1dcc58485570d2e33923abcb3b26aa133c9a6935308224d2c623935100f6338421a91f9043e1dcc63c8c8f00821d5a9aad34d07d54d4e27383eaa69b2cec2a683e7269a0344245534d96760f9c9a58c470dde1bb429d838106f206a4181877326a233cc6478c7902fa4d32994d3290ba233829a8cce1167610f4613534f96022bcc0748a36a69b2c0c5848b0b8cda2c2a59dcc4707020de4637830318de311c3b9921916763372625ccf32616312c6724b3ba69a14bc6238ceb19e6486437686bd1706018c2c7923f16754d368dc8ce0a697155c067854d235346a424353498062) (ReplayFast.packedGroup 6 0x30ba54bc5570cb215ca543c003180a002c543801117cd2a1e5a98385037206ec1c481bd186229c45438201152e078407d8aa7153b039463a4a97837606e45388b53070a06fc1bf809d152e0204615828b04fe2a725a9c385037e06e40dd8389037a2f84083801118da03ec5a98a71150e08040f0809d18362a5a5a9c1bd03722f840838c6d01f600441c281bf0712034c6448b2515d208040f0809d16a6306e0408c1a99130e141bf828a990b1c0c13a4c5ba3021dd41ce80d703a130c606a80d307152906001838503720e240de8cb717de32741008c5b03de290408380fd18f907de0fb8c31007131e61c8870484370f141d6421984320df410d4c6b8afe4b9a633c25708ce1782632c3590a46172437047a385a612fc08987a30169318e169865298bb148c0d64c598a3a122a626c4c1075d1e2e195878a989710dc1f44c49887a0fa2623c493073a037c620c73f0f8d30f615681e898630b640f34c0f981e30c420d841d222130c688e84172229309e1ae8523035530561dc9284982718047df4c0f9d663ab420a8eae9813146c34486dc980f0d6c5d14bff8d1e2fc634985f30d712fae28f8bcb86ae1b725e4c6970c192f1e98886a697830fbc02c4bb787de2ea25dac23303d12ec61ce84931e61078e0f581e2975f070c0e3903e975b147c36f4bab8e3a1f1a5d4c3b907352e8e28f92fa9743041c00e4b8b899230c25c2c51909152e0e272928a96fb07ec0f24b758a42148c2eb4b7384c20c841824b7189260e725b7c1c719812d8e644816318992d7e1f7839e96bb0c040ab40678726019a5acc0f307521d1e3a387d296af1b2c31f4b4f80061c5c8b5801d03ba04145a6c29701fd2d262c084d507c92d1e1ca8b5e968b071414e8c648dc702e400586e3168701cc5a0c32d24052cfe2e780990ba12cee950863b23d12b7e2c78ade966f033c59ac5f9090d2cc63c9820e95ab140402b859302da2b543544b2b859a18043294adf84a2177a56ec4cb05ce0492563c4c901fd2b0e26581209547158c2a94a9f8d6e29a693c86b894c7153c2b74a6189ca0faa52fc5e5148e29261ad85ce948f17942e94a4580f201cc13180c8946317942d748018e4e46c404942a983f20aa40f3406380c64a523edc06324f51bde031928e85f7018c17d46f380c61f6a378c063181115260318800871f018c624430780c61522182c063071d0a4e1828371060d0a46149837b052101a637b839c80c701a46238062841346348be4063a432337464d820900d2018c9908c3c841333cc2bc82090de61bc42b683b3239645d4034806323721044990932a941f10441f649bf87de10441f4406380c617e490c8cdd00c617d462546ef86062c7a376c12d1579151601d870480c748640318cdc8a5f2d5c5ac866d16a90e063e2884480c7018c1c04387a60a17821c0c06904121bcc376855303924ca2031c5b519e61bc437683810d2e018c31f930a87030e0410486f10dde0e1c8cd8ce487170e741bcd22903a1052e1c8870680d32cc41048bc900d217ec0a54069a666335c90c838b07024cec034852f042e0de403c933f174624ea034c009019e31e499992190de61bc4377838b070201a42a289bf178e164410b8b4e937f4ccc2a2806924321bcc378838b070216342c982171699268e28b834923fd15162a29219081201a49999219247d1e0e595839e80d3335c999857b137e0e5410486f30de201a42fd8cfd038e152c3e2856d076634343c1839a80d301a4104875f800a154a0a5c003235101a6034814b166214ec8d645dba3de1b1a2a0cac5162204ac5c7453b81a213a40ac440d94d22b7c0998adc82972cc437786ed081a1a3c297814b001114be37786ed0aa21a2a0a5c3810296480a206c38116760de637786ed07020de42a8868d029e0bfa034c0e3137e1bbc376853b06f206a4034814702924cf20a8c0b9006501a60a8806901c614ec1bc81a924321514204840d01a248643778009246e251403c933e881b15041c380e30242151490c840900d21bbc2068a6104121bbc1c5838707020de42978a49248a492c5b88c590502319a297c6ef070e0e04069828b16e110362a0838701c604849998cd724321bcc377838b07020fcc2ed8c5d00162fc40838a630b22085c523415180d2038c29d837903524ccc4df8cd724321bbc2a28541070e23c42048ac70f060fcc2ed81510012048462e800b1462041c5f84069881a0c6c18e8a0f153e01a499d89bf24320e2c1c0852f0f06085c546452f84121bc4377838707021d7a206c9a304121bc4377838707021034507933b153e01a4297875f8be6466a297c9bf0a5e34c43c1862b158501a6071853b06f206a43af933b266626fc37986ef0dda0e045db8147029205e4347800b00d231ac3c18bff020e297c2c78a44953f038c29d837903521bbc3768b31153e051c0a4868e953f4cec91093330de60e1c1c082951546163454f4b31937e33ca507c0e30a760de406881a88ebf4ccc37986f10dda0e1c1bc8009246e07242a882b50c822e1449a858f1309054637786ed02a60544347440d81c614ec1bc81a90ebe48642a2840d0a02049c99989bf07160e0410e8a0f0d4e21d43b3816d19ae00fc999857b072a326c3834a0f8de60e1c1c085fd0c020a545078b370b262dba507c58d0b1e2cd23afc50102c2038c29d83790352)))) (q (q (ReplayFast.packedGroup 6 0x1a7c54c87110b96116c56446c38dce06ec0df8a03015a06e40d785470c521954428885d23de3464127824904ae2a4454c8acf257e17242da86c3150514be34a8a3d0a5e1a3c54e4d058c362b2a54ec0ad1a4e06ec0df8a0303722a74567858d0b1e15045488b9517fa004c0088ac10ad62a225cac1bf0a8e06f45ca856b238a00c25cac1bf06fe0e240de924100652a760dd81bf140606f42b3856515121a6e01c801117f914be34a85430a7a0e141bb852f0dba19a42f986908a5f06e40dd8a7b147a06f431e8aab02022a72056c53d037206ec1bb81bd0cd614bc36e869b0c7a04040568b95147a34140958acd155603ac63a4d05837206f40808af7163203a463a4b95837206f4080837f0cd61adc5818b9b172a2e1c0758c7f0d2e196464040ad8cd614f41bb86dd0c521b7c1bf86b7037206bc0de84d109a62cf467a86ed0dce02b40968afd269e2c0425a869d90161ff425340ad8dce06e40de8101037e06bc0dd8a6f13fa2a9455a80e5058a0d0425a84a718fe200c3fd869d24461ebc3da80ad02252cf60dc81bb1a091a6e297837f0cd61adc0dc81bb0d362cf4682c139026619cc5404b3d8cd614f41bb86dd0c521b7c0df81bb19fa2cf457e812d13fa119c22d8ab90b8e2ac259ecb3d19e9340e0df81b9140e095c5824cfd837206ec583812d15751bb60dc81bb0dd92bf60df81b9140e119c22d8b050b8e2bf267ac1b9037606f4514812d146d2cf626984d1035e2eea42cd17702c60442177c1bf035e06ec0de8ab715a62b445018a2f159e0bbc17986e705a612fc12b84671a32217441f86530d2e177a34dc66b0a7a0ddc29786dd0c521b7c1bf86b7037206ec59e82ef05e61a6c42c8cf395a204ac58e4859947a18a40d781bb0dd20b4c25f865510b221749218d1919e62eec67a812b0a222b3267ac5b5037e06e45058c6704922c6c2e48ae299e716d40df81b919e604ac5058c6708b62c6c2e38b1499e716d40df81bb1406319c22d8acf0b8e2b2234dc37f0cd61adc0dc81bb19d62b4c34d8cda99d704ac2808b1e947b06e40dd81bd147a04ac5174bbb8dd20b4c25f8bbb0ca92cf62da81bf037206bc0dd81bd1606285c5cd8ab714b62e64373850105a612fc32a885910b6490c6338b970b8e2e4428a845b0e2114be1bf866b0d6e06fc0dc81af0376151c0de8a830dca337466b8b03142e2e6c55b8a5b0a2e14046758cf3049e095c1298249167a2e5c593852f257e159c2b485cb17322e345c884bf00261194041880d25f21c3c0b180b099e706ec55b837f0cd61adc5cd8501063a06e45818517069206f452d81bf142e1b940d78cf31a32220c8ec8cf5172e33f45cc8565171a119425e87b899fb18ac5ca4cf5835e346441f81bf18ce285a679c1b91606145c0de8a5b037e285c37281af059e0b4c5938b990ace2e5c233856b0bc22e3441e84bd0e2133ae1bf866b0d6e06e40dd8a8319ba335c55b8b9b063a2c0c28b8349037e285c3728547071216d42f78b970b72095c233852f037a296c0df8a1703722c0c0d7838906ee08e411e807b19c22e1c0f08b2700220b3c672c0b50e1e1c22670c0e5058a49540c84cdd837206ec33b866f0ddd335e0dc81bb0cda1bb63768b088fcb15fc02282f509aa2d2435e87e4999f32843e983a49993033c00181fb03ce00dc2b982d9158532de2728483196731341834cad8eb204fa655c14902ed32a693c86dc994f031c95380c8994701040004ca1838a000264ec2b31769326e1d7846b076132660e1916f0512152c2c4c5890c1932462628482991f0c9c1454c898be24cb263ec32f18db096410a4c4b8bee1a4a618c3eb08d20fb2617c40126a530ae2f986ad0d21306e10c893a97df000c90a4b5d8a461b725a9c39b07a20e923c1c3910f052cbe0018072964b082c0e74ae98d96173a553c37f06ee0c02515c3b314552a1e2a385530aaa103a52ec1bf0372027a52cc1bf037210dc04f4a4d876600ca521c69709260a243064a4183de0af251fca3f184628542a181bf03760dfc2a3838909ce323401e8c05198e290410b840500e6312c00583cb0c4201a2520c1bf037206ec03b83e7013d28fe50a804109ce323251cc3b900d1285650a81b906ee06ec1bf80d10a762d7250ec27f147d286e0dc81bd019e03f250accd3008a32324ffc6590c4927de34b928c8c4333341dc8be680d3150c0df81bb037a000c03489ff13ee314406a80d31436285424d861b0c4206fc0dc8a09037a27dc0dd89ff01fa28740738c6d18fa30c4515c1eb0ae5259e3a69266917b145c1a4818e80d301a4628416d863a1a9a034ccc7192e30140058be7037a06e44b38a39037628ac6028069025201f41c2837f14b20e743df87c70e2e1cfc00e80df04a60c540e58a4300da297427f846102da2cbc05940698006002c52081bd037628ac45e8b6f149a03640344a4d870a0dfc0de8a4c948306f445e8b6f17de327452082e90e0a1e7c37a8715003a07ac0f78cb703ce0a5c67a827f04dd296606c8a4d85162932520c1bd037228e40dd8a2b02ae29640958c9092cf3014005800316a62a1c5f7810718fa29044b3827f19e9259e0de81b901f60a5c5b7838506fe33d414589672411290600181bd03722a1c602800b17de041c63e80fb00222d4c2a1853d070a06fc1bf8547148233d4145827f15d22c9403e81e1013a) (q (ReplayFast.packedGroup 6 0x150c1c281b9035e151c1c4828f157217bc56985c709f62a5455880a30d7e1bb4124808108b630d462286e70d9649e46218669187e33f4325864d26890a3e0dd8187025a236c67a80ad0a8614f41c281b906ee06f4534828f19fa34ac552810101ca321c3658b1c851f16d40df81bb025a27f423382570dd6142c67a81af097e1afc1474a69830e04b410e853d06ee1b843148a6919fa1afc0c38cf5097e0b4c0df81bb025a27f423382570dd6087428581af06fe0e243dc871110b6194c2fe86b9042e2a4a534c53d06ee1b840df81bb025a27f423382570dd6236c2858cf5037206bc1bf81bd1a562a940808ab501ca0b1463f84b50cb21ae464092bd0dd91afe0dd88db06fe13cc2778abd15660c0e51286b8851f1c4441e85e0843b06fc0dd8187025a27f446e88db026e33d40568b6f03720d8c1a4818302fe0d141a08a83152a2a945698d2b157233f423387a300221c14542878903c2076458b8cbd0d9634b20c3c1b903760a3c5818187172e08741a4834515062b4c5aa421d83760a3c55b81b91606265c2a38389030e2e5c2f784fb06060c7428085b5037a296c10e8b99097e0b4c35f81bf142e02b40d78a691506145c363888111061c4468c845b04922e442e58b5494d3151c1c485ef037e285c0dc8b03035e2b4c2e38b551722092428a845b0f7121668e6865689f70dfc54f4187837a0a3c52d821d173212fc16986bf03762adc0df8a1703722c0c0d7837f0712019418186b9030e059418c82171671061e4cb81b9160606ec1a4852f150505960c3846704ae1ee41b7816502d249f492c917702fa04420c3c257030d019612b84bf05a60c740328187830e06140c0836f24fa496442c4065863a14042338257097e0b4c3dc8535030605fc926917702c6019210ec6bf051e265c0de8a5b03762adc0df8a1703722c0c0568543070a06bc1bf8d1f043a0b3c16282cb164e2e1c5b685671a562e5c54184670a2e13ec35c86690ad60c0c3148b8d0a0212f44d144fb837a296c0dd8ab703722c0c0d785fd0c36185c5c9830309f612e45e346bf851e265c0dc8b03015a06ec1bf86e717b229a4181421d851e34bc68f86bf037a296c0dd8ab7037e285c0dc8b03015a06bc1bf838906de1ec493e925919ca21b45c68d0d164e00443a98b9319521ae418185650a021d445cb84670b1e02dc59c8047043934361478d2f1a3e1afc6864d2f932e06e458181bb06920d045418d2b170d347e0dd828f156e06e4581837f062a0c745b68d2f060534360de8a5b03762adc0df8a17035e0dbc672856b1719339692c927d097a3492654c5fd0c2a0c0c28086a68d7f06fc50b825304ae2c9c2b38b96851f06e451e828f02561afc5e9c4b516312c76654866895af06e448681bb066e0cf457b87319a562a0a35fc1b9051e04ac48681bf14160c3c51e80ad070a06bc0dd837f0d7e2b6c0088253059e1cc45418ad716361bac233869f066e2bdc6958b1d17a6498c05b80d30e5e2bbc38686570bfa0a525e9c1b903760dfc1c4804700a20874206469f859e094c008836f0d3e49f468f4ad7837e06e450581af0a8e0e242f785c715a62c540518ae308b62b5c19c8bd319c91cc651e82cf037e06e40958a0b04a6004418781af0a8e0e24372833d0d3e34641b78163110649f405b852908ce1b1c58d85b50bdd1afe0dc828f025624340df8a0b147a02b40d781bb06fe34343988361058a0b4c1658af7163a2bbc2b38b1b08ce34ac54186bf0c522c6428786c511021c446758d2f8c2e1ae235fc1b9037604ac4868d2b150606fc5058467061e150c0d78769254233ac58f868f0bfa34bc353887310ea490c38886bf18cd34ae2a1853d06ee18f465492a08e630a3c09581b9015a06ec3988339066e0cf45718af71506078458b8d2b1a5b0e141bb82b69a571b2c6774b1787120ddc11c4ad38a8e0e242e485ee8e630a3c0958d0d037e06e450580ad035e06ec1bf854707121cc4124825715c62c6c2f785690b6a172c2e48b0f162a2a0c5ff84650a261adc3638ceb14751cc6147812b03721cc45778a3d037e282c0d78d0d061e499c3a6836f24fa3494587856916361d9c68c87f910ee243c0978b6f06fe34ac35c85fd0c3e2c5c27d84968e6306bc147812b1a1a0c3c933874d147a034c5698114892f03543989283092d34ae147812b015a06e40dd837f071233ac58f87511a53163c10b840c9a4b004c2328d23822a347e0b180b69a1b06e437586e91636159c58e4ad383720a3c095890d06fe2b4c3738a9f163d2b4e14781b90256243c5b78a3d037e282c09780010f8e004c58780d3121a0c3c05681af03760dbc3b387310a822b4c1cc8d0b1a0f158c5f8c5fb0aa52b4e2a384fb02de2b46023840e8d3f0044129896702290a3e0dd828f0d3e2b4a54ecbf10d6d1a7e0dd837f0d6e1ae447492788a5f14f41bb927119510a3e0dc81bb14f60cec0df8a03147a151c34a83110a5e2b4416984bf0d3e1a3c147824f0492095c5488a99159e172495f428f897e0b4c37381bb070a06bc1bf8d1910ba195c2fe8601051e2a82361c5f70d211a7e0dd81b9015a14f41bb8d270d861b7454181b9037629ec28b86e7037e280c0d78a9d159e095c2338d190f72217434f8656953b06e40dd8a7b0a2e1b9c0df8a03035e151c1c485ef0b6a1b1c43e888111061c3468c86570492) (ReplayFast.packedGroup 6 0x73628086e702ce06fc50b81bd14b606e45818997015a028c2c181af037601942338abd1a5e45cc41e883f248649f468c8b1d058a2c9c552856b1a562e3454184bd0a2e20320b7c167037e285c0de8a5b0146167c2d48b97171e014c27f81cd0eca05bc14780d316d907360df8a1708ce095c05185830a7a151c38787eb248645dc1ff85df00f6106c1e685b5089a2e420b3c0ad03722c0c09481bf142e06f452d80a306ce0c640b38315063a2ce45b68b9b0b3e2e5c3088011039a2c9c2fe8d1a8c2306fc50b84670146160c05b927d107a178a0e6cb6d037e285c0de8a5b132e26645b7801100262c9c5c687050efa0734551861119492c26355846126212c0612b846723a52afe0dd81bf14062adc05680a3049e095c548859f159d183e0de81bb145e183c3088acb1542035c62b4a6d8a7a0ddc55f86dc90ab167466b47f988ce21548b947f588c2014c3f4c7b70fd20ffa055c1b9037602b40518c2b14da1a8c09688ff15a62a0c28486e5037e281c27a8cf50bfa06bc30a861715fe2b9c25c80d5059602aa351c0ad14da33d40518c2b0bfa160c0df81b9035e06ec46d89fd14de2b4c2858a830dca1a8c30a861715662a6c27784b90596035c055cc6909aa318424a86130ff21fd460092230f6e02ac08a46a3837206ec53783490a1606fc4fe8cf5037a1bb466b84f30d4621ac43991ef24861b1436386290b6a45cc55c85670aca2c245424a6d814630ac2fe80ad0b0606fc0dc81bb037a04cc09c89fb119a289c5698a830cee142419e8a6d15020c44352886b10e647bc92186c50d8e18a42da917314fa159c2b28b0914cd29b60dc81bd0376289c30a861714ee29b406b8c68959f06e40dd8acf02562c6a50fc1b9037602b429e83770dba2a0c51e80a3037e06f42f285670aca00e45908b010022005c50f4b21837206ec544812b15b52c2e55f8b0a963b004416780b702ce3462585c1bf142e06f452d80a30bca159c2b28b27161300e40088b0197fa2fec35e8bf495a714f41bb8c890db92af60568abd17311bbe05681b903761bba568d1a70e6e1bd255ec1b9037633ca552c0ad037206ec5c38af3025a2a9254fc80f0c192a7605186910d2607242d1c5a323cd29e6348868f0bee2e8a3d5c7ab10ed29a62f285d093ef17e42454901887a0fb242cc2570bbd215e12b846710ad1afe25f92748d431af431b4613880a0faa034c3cb00d117be2ab86590ad9125e2ab86590add0c0e2bc89f6830f0b4c25f920c82b7056c339866f1641056e5858b02815b06e40dd815b1919028e0dc81bb02b6323405685b50bde06ec0c380a3027206fc0dc813313f6125c53e84670dd623340d7837f0c96319c41e871109e613bc540830314ed02b630981bb030e028c09c81b902660dfc35c8a81062213cc2f781bf13f6125c53e84670dd602b40d783890c961edc4368d290d51192e0dd81b9037a192c51346138bde06ec0c380a3027206fc0dc813313f6125c53e84670dd606f451380ad035e17f43098a8109e60c4435388750e22192e25a8a788c270dfc35b85ef0376061c0518139037204cc24b8a7d17fe06ec0dc837f0d6e17cc0df89fb08ce06f451388cd0a7a06bc1bb86e10c52154c512861314ee29fc2778bba8bdf061c0518139037606e409984fb8a0a29e224bc187014604cc09c81b90376151c1c485ef092e14242838a830b8e29d224bc187014604e4099864b092e06e40dd88cd0a8e0e242f784fb15020c4427986e7037e27ec0de8a27015a150c1c281af0e2221d435385fd0d4229c400986bf14fe159c334803917fa1b2c34746bf8bfa06e40dd85430bfe126c53b46a18bfa06e40dd88cd09f62a041c2837f0aca29fc300869b852a29b2325c1b9037a06ec51384bd097e29c42b28a7e892f028c0dc8187027204cc0dd88cd0a8e0e242f784fb15020c4437385b5037e27ec0de8a27015a06bc294845b08ca29d453884970b9615945418a6b14fe0cf412482d323e114be2bd87068263488c9268d228147028c0dc818719ea04c467e84bf05a606ec53784f511fe02b427d86ed063a21642fe8601051e2b9a24bc5470712171c2f741318a5e06e40518187092e192c098864d8a0a2c02297c1b9014623fc0dd837f0dca1b9c5418b090a5e1ae2325c1b90146061c67a84b51601125e0dc81bf140e08762338465160a159457c4131830e06e40dd80a314de13d40df8a0719ea06bc38887b70a6a21d48eb87f5249a488c0988b050ace159456c8af904a60b3c6924131830e06e40dd80a314de04c427a81bf140e33d4056837f0a8e095c10e85fd0d721bb43a8858d15f60a3c5738ad124d10a3e1c2837f052908760dc81bf140e06ec537890116de0dfc0b68b090d72185430b8aff15ce0b2c18a8d25092d028e1bf80a3153a06fc0dd8187025a27f41478ab908ce095c0dc80a315061b9410e850b19ea02b40d786ed0d1e13cc693858f0b1a2a2c557864b19fa0b4c25f87b90e221a8442d86568c9706fc0dd89fd172a2ff40098011155a15ac542428f837206ec0518a830dca08740df8187025a27f446d850b19ea02b42a38389037a17bc2da84fb0d8e1bb4347887d1102220c2798d270e1a0a3c67e85670aca1a6c542428f837e06ec4fe81af05a612fc32b87110d42116c68c8ab10492172c54a40a3843a06fc0dd8187025a27f446d850b015a))) (q (ReplayFast.packedGroup 6 0x2b2c0dc80ad09fa15042938ab706221b9c0e68a7b067606f451781bf140623a40d7808319c22aac6958abd05a61c2438787f3016a02cc0078013008e2b047a29165079a0e8421042ef8dde06e40dd8065156e23a405680a30a7a0ddc335866f0d322a0c36e8c8919c50a3e0dd8065156e1bbc18886e7039a06e453d833b037a28bc0df8a0311d202b40d7828f0cde2a0c0b28ac90106145467086bf155634ac55e41658cd614f41bb81b9037602b43778065156e19bc54186dd0c521b7c2da88e901460594177863923d10a3e0dd8065156e0c4437381cd037229ec19d81bd145e23a405680a30b06150c1c281af0d5221ac43a887723de346416282d305962aac55e8aa11a562a0c28b86c50e2218a425c8d050cd107360dd8065156e06e453d833b037a28bc0df8a03015a028c2c181af0a6614b4230846708b615045678ac90b4216743778a9302ca1aa443b8d19059e0b4c54481698ace2af20b2c0ad0a7a06e40dd83770cd619bc057ca830b8e1b7a032c0ad0146160c5b781bf0372019451e812b1416243c0b481cd02ca0d84179833915ae2af425f828f0dde33ac3a8887110e621dc3a6870f06d60454098811302c6116c37e80ae86d702b4032812b037206fc5058a3d02d207340b283610146160c179828f19d61bbc3a8887519ca2c3c439924300222b6c2b49173159d0a3e0568065147a04ac0b481cd02ca2b5c55e84bf037206ec19e8a8306722b8c0df8a0b061e028c2c1853d035e151c1478acf08ce0dac20685a91622014c27f841f107a49f43f6871101660ffc20c807b079a2c542e6844c883f06fc0dc8a0b08ce178a1c6c1e104710dae2338051041e1e4c41a85e2851f06e40df8a0b037616742cf8b1100ee014c60241cd837e06e405680650256282c05181bb0dd61b9c5678b1f0b3a167c588807700a62f420b4c1bf037202b4032812b1416028c29e81bb06ee093c1248257081a2b8c567859f02d217240b7c6df0d861b820b4c1bf037202b4032812b1416095c56780a30376093c206859f0dde1a3c0ad8cee82cb06e40568065025628f45e981b9015a0194095890d147a028c2c181bb02ca0b1416982cb15ee2af45778d2b1506059c3778ceb0d1e33743a8887510d647bc0b4850f163105a60df81b9015a01940958a0b035e1c4423386c5159e18a450f41678a860dfc3b4861718961ad20b2c1bf037202b4032812b14160c3c51e80a30b0606bc0dd87090f620dbc3f5924319ca059434f816702d21ee467584ff0a8216745808ace82d302b4032812b03722b6c58780a30b0605a42ef8569159d05a6293807b037202b4032812b121a06fc50580a30b0614f40dd854706ee16d420f8b15089a0f3458c850f15061b7c37085f70d22168c588805307fd059e0d78065061e1ec40b28d1910ee1c24921870f037e06e4056812b1416028c2c1853d03760ddc0b480b30a4e0144029840d0a8216a42d086ef159e1aa442c866b02b616d436f4165837e06e405680650256282c18780a30b0606ec23084670a822b3c2d0840d00a22cc2032c0ad014606fc0dc81af037606f44cb8b0314b6285c0b3816f039a0a3c55e86e9097e01942ac8c2b14da2a0c1a4816506d62e5a0b4c7090f721c3c0b480b280cb06f452d828f157a12fc37481cd02ce06fc50b81b91606265c05681af03760dfc1c68b9700ca095c233816517360d240c1817f0d6a2a0c3d186810022004c5938aa317190e360dc8b03132e02b4051853d03760ddc1c68349068a2a0c5aa85c90a571b7c37085f723d10e360de8a5b051e2af425f81cd02de059c0df8a17014606bc1b5c6e90b0620ec32b8b9b10ba167c68c824f16710a3e0e6816f02ce06fc50b81bd14b602b40518583035e34bc1478bd716022e5c2b38565164e00e40088bf6851f02b469781cd02de059c0df8a17037a296c0dc8b03132e028c2c181af037615646158a6d15061b941478b9704ae059468c852b097221dc5c986ab0c2a2e6a147c1b9037602b40518559132e30ac5368b0b150507360b78167037e285c0de8a5b03722c0c4cb80ad0146160c0d781bb06d60b1416982cb154a2af45b68d2b1506145c0e686170c361bbc5c9850109720354355884110ea014402987111672150423385a1172d07360de8a5b05a62af41628aa5132e028c2a18b3a82df06f452d89970146150c2fe816f058a0b4c5528b3b157905be2fe81bd14b6150c0b780d5051d05be0df8a1702de2ce41278167037a296c05681af039a14c429584bf071a2af43b38d2f06dd07361bf85fd039a2e6c35a81bf142e05bc59c8051049e06f452d899710862e34308852d24c600446838b268c2306fc50b81bd14b605bc59c8843171a0144127816703722c0c05681af071a33ec3b1876700221d3459381110ad605fc55e86e906dd07360e6861115791d962a1849a839b06fc50b816f1672093c0e68b970dce059c0de8a5b015a06bc69785670aca2c9c5c682cf19ca0dba308c5fd0a8617fc147c49b172505be2fe81bf142e0e141bf816f0dde18441298257164e2e5c2b38abd0c020a3a308c16f0dde14040df8a1703722c0c05185830a7a151c0e68b970b422e3c23080530c221c3c3f580b307fe01ec0408083079a2d545c885cb089918460df8a17014605bc37781cd172e16845c78053037a296c1c2837f0eca49a4147c29516d9) (q (ReplayFast.packedGroup 6 0x12f43759173107a339438882c50a121cc455240ab80ca02b402e812d037204cc58381bd146e23fc0df8a0709ea028c2c181bb15b2004408a85fd0ab230ac53680ab15061bb466b831d0d5621c43a6875315fe186c57380d318d10456056806500ba04cc0de81b9025a28dc0df8a070022094c58388ff0146150c1c281bb0cd2087408a80b7008e0144029840d15f616a454386ed0c7218ec2fb815b269e04046434115837206fc5038543037a28dc008872f0e9a1d4c087c49b15fd017603280ad0146160c0df81bb02ce1a8c0b2805d19ea27f4087811508ce119455c8565155904560df81bb13fa2a140088253022a02d2087c1bf037627f4542801104a60b3c0dc8a6f070a160c0d7837f00f605f40418183156205a455c86eb22e62c0441e883f24b21e4408781f3050e073614a8a9a82d314f42a385650bca0ebc2274115837e06ec4fe8a850022094c0dc8a6f0a16150c0d781bd24fa493441e85e31572159401c8aad179e12f429a84ef09362aca02ec38500ca1a8c05680a3037e06e40dd837f037a04e44fd8a2702d2299c16782530022017453e85650bca00e45388bf517ee12f423281cd0f1e07cc0f8823f016a1cbc3a6811505121a6a11fc1d5037206ec1c4837700f6088c11f8a6a839b06ec0df81b913f611940de8a27097a14f42a3927d0f5a02d41dd807b074210742278a7480bb06e40de81bb015a019409c8a27037e27ec0088253059e233c09d80a30b062dbc0d786eb08ce45cc41e883f24fa1e4405b81f30e02461439d87210c9649641678711022a13c427791a7039601720b2c0ad00ca059c051858302ca15ac0e68b6f037e06e40d781bb19ea27f446e8a6f15722ab409b850b0dd6119c8b984bd002620f43d68711077a13c427791b4839b019405680a30b062dbc0df81b9035e06ec0de813b027227ec4678a2714fa29c4375846722e612f4009883d24861eb41de80010f8e05a440684f1255105a603281b9037613ea0b3c1b9037633f409c8a7e82cb06ec0b285671575059603280ad037206ec09c856714fd019605681bf0376019455b8a0302ce094c12b8a89159e05a40328167015a06ec55b81bf1406095c56781cd04a62a241248a9906d206e453d81bd145e0ddc25f81650226038c07287bb155505960328167157e1bbc0dd81bf1406093c54880a3015a2adc12b8acf0b422b1427e846106ce0db40dc8a7b0b0606bc3a5874d10da202c354851502ca2b220c2c17d030a468c08941cd837606fc5018253151206f451780130ad22b020b3c1b90376019453d81bd145e06fc5018ab711d202b41c2837f051e0bcc03d817d0102020c54c8ac9083e0bbc1b282eb06162a840b38abd097e0734089801100262a2456082950c1e2a8a0e6c0a3037601941478ab705de02b41868a910b3e2b3c0e685830e9e490c2f142ef837206ec0568065051e0bcc03d8a7b037e280c0408a9901062b2420f8a830dca0d840c2817d156e0cec0de8a2f0a860e140d783ff08422af417787af24ce47bc3a686c5022618a425c86690c2a2b2a210c4bf05a633e220fc38906ee173411e43ff86c206ec03281b914f606fc50182f301022a64056818500f60a3c55b833b037a28bc47481af0022004c5448ac10ad62af437482d30f5e499c8f7870d07fe108420f8a82884306ec1c483770d8a1b1c31685b51556078411f4361837601940dc8a7b015a0a3c55b813511d623a40518b6f06fe0d82179c28f0376019455b80ad037229ec09a88eb11d2028c5b7837f05e60d8633586b50ab229b454186750e0d0bce0dd8065156e02b40dc8a7b026a06f451781bf140623ac5b782f300221c143be8361061a073c64b4361837a06ec0328a2f051e06fc50182f300222a240098ac10ad62af416986e9156e06e453d833b11d206bc1b792670ee21c341ff8361083f1a0455143618376019455b81b914f60cec0de8a2f015a0e140d783771506312c28b819119c2038c1b043ff837a06ec0328a2f15122b042b58abd05a612fc1bf86b506d717f432b42f3851e07340dd8065156e06e453d833b037e280c0518543070a06bc05a927d05e60dac55e866905de1da46158aa117b20c2c1b7436b837606fc0328a03039a06e453d81bd145e0e141bb87a301c603941b0c2b915550bce0dd81bf00ca280c0e680b524fa06e453d81bd145e0bcc55e83610f450bce14781bb00ca2adc0dc8a7b067623a405181af05de0bcc1b7830d06162a4455085a502ce18e42a942f38376019455b88e9015a028c0dc86eb0dca2f645678a830d02166c2a942ef837a06ec0328a2f11d20b141658aab154234ac0b3428f839a06ec0328ab7015a06e453d8135067606fc50186ef051e149c27e82ef05e62a0c347836b083e02d439583ff23de4d0220fc1bd037628bc0df8a0311d62dbc0098419a506342a1ffc28f05de06ec0328ab70dde0c4437381b914f60cec0de8a2f0146160c2a18385035e1cb493e886d06de1a9416985fd0cd22af21b5c2f30d1e06e40dd80ad051e0bbc0328a7b02fa286c64342f3837606e405686ef051e13f42a0806514f606fc501853d06ee0bcc564836b01022a642e68ba3162e1b7c2fb8a9c86d701940dd86ef051e06e42938ab706221b9c53d833b037a28bc47481af19c22aac6958abd05a60dbc3b8819106c3039c56642f383760194377828f09f2) (ReplayFast.packedGroup 6 0xe0c1be828a8147146c36f406585a6195202ec53d037206ec1bb80a30b0602b403280ab026604e405b8a83021e017429385290a0e29d40578a8106221aa4439924302de06ec0df81b913f616d42e3885914f902be0dc81bb015a02dc5418065015604e409980a3119a06fc4fd80af0d02168c2a98a730b4a103403b8055180902be1bf80ae821f06e40dd8133027223341bf866b167a02be56986b480bb06e40dd80ad016e2a0c02e8065015604cc0de8139144e12fc0df89fb0dd2028c2c1853d035e0ddc087835f067229ac0ad80af15021aa443a871108ce116c53e8a750b9229e436f40af8146017437480ad00ca02ac0998139037206f40dd8a27097e043c1af80b71506056c098879506c606fc4fd8583035e02bc4069243022a29cc0b2840d0b3e45cc53e416580aa083a08ac583037206ec2ce811514f9056e0dc81bb119a0dfc27984f109de2a045398a770b46289435a4115837606fc0dc917313f5043e0dc81bb015a02dc541805d00ca02ac09981bd0272289c25f88cd037e27ec37480a30b0614f41bb810f107e0454206830d049e04c429684f309e22a04539859d14fa177c2da85a30dbd04c643b8583037206bc0dd85350d5202bc5404115837606fc0dc89fb035e045429a846108ce29cc2d08a7c822b06e40dd8130821f01740568065015604cc0dc81bd037604e451382d3037e27ec37480a3035e0454206810f026313cc2788a810b5229ca087c0ad037606e403280ab027206bc02e86e9026606fc4fd81bd144e0b4c08a840d016e2a0c25f88cd0146160c29e8377021e2a042cf85a514fa215c2da91e70dbd0456186824f1a31043e02e80ad00ca02ac09981b9037a06ec09c8a2705a612fc0df89fb0dd2028c2c181af06221aa468c887504ae093c3888a7d081a11842d08a72816f01740568065015604cc0dc81bd037604e451382d3097e06fc4fd86e90146160c0d786770a120cf405b8a8109e60c44354887510ee1c4468c846108ce093c5398a7d0b42103205bc0ab067a019402e80ad026606e40de81bb0272289c16981bf13f61ba40518583035e02dc2788a730b3a16a453e840d061a2c0205bc0a3015a01940558133027202bc19e85090cee01740dc81bd0376289c25f88cf02761ba45b781af0f6a47bc40286c709ae15fc38340af837606fc0dc89fb08c2119c539859d14f902ae03281b9015a028c0558559015e04b447f9224815f028c0558c2b015a019467a8b6f037e06e40dd89fd11ba29bc09b80af002602dc27884d1083102de03280ad037206ec53781bf13fa33d405180ab0ab230ac46d8a6d15060d2428585fd00ba0b4c25f86e9035e02dc087885b10ba1c4468c846108ce2abc55c85a10b3a2a4a087c2d3097e195a05bc1bb037e27f4056806519ea02bc0098aad00222a1412b8569157102be0dc81bb015a028c05585591856236c5368a8300ca29bc28581bf13fa17f402e8cf505a612fc3748583035e02bc05b8ab9021e0d9c1278a8b0b42167c5578b090dd9043e0dd81af19ea06fc4fe81b914de142c05b8ab906920454230810f10aa2aba05bc25708ce0452057c0ad014602ac615806509a233ba055c0ad00ca02bc055812d037613bc3b28ab2815f06fc0dd8065015a02ac09689fd015e2ae4285805d19ea12fc37480a30b0606bc3fc40af837e06ec03280ad015604b44fe850b00ba33d416984bf0dd2028c29e81b9035e0ddc0ad80af150a059429a8711249a21d40988a8b049e02dc557859d02ce1bb4549866b0cda1ee454183450dbe172454a413182b606ec2c1838506fe167c3768809039902de0df81bb13fa093c02a80b7002604c20b3c15b0b0606ec2d0859d15261aa4376416580ca02b4055812d037602bc54281bf13fa1194098c569155902be05180ad00ca04b40ad81bf037627f4285805d19ea0b4c25f86e90a7a06e40d783770262118422d8aaf1562167437681650cd619b40574165825a06ec0df89fd035e33d4285815b02621184557859d0dda1684549801104a6160c08786a902fe21c43a6811282b706ec27984f10dda167455741318022094c08ac1850a6a493405a410f837e06ec4fe8583035e14b42308aaf0b42167454986ed1a3221dc35440ab80ba02b40328cf505a6028c2a181bf037206ec5038a6f01562b64008811502ce11842338afb160a1684206831900a2209c0874115837202ac56c81bf140e017403280ad014614f41bb811508c2119c57e8afb160a1b8436f859d0d85045667a81b9037e281c0088253037629bc27a88ff05a612fc3748583035e0dfc09888770a6a134c3a886ed0d6a1a048f440ab837223fc0df8a07015a028c0dd80ab1a06093c20685a115f6118408a8166815701940dc81bb14de13d40df8a0700ba02b467a82d3097e1ba40518583035e02ac541850902ca056c57c4167815a01940dc81bb1506059c2848a6f09ea017467a84bf0dd2028c2c181af06fe1c4443a87510dda1ad42fd869282cf0dfc33586b519ad056e0dc81bf140e06bc2b4815a82cb004c23281310a6902ae03281b9037629bc27a88ff037e281c02e80ad19ea12fc37480a30b0606bc055811502b71fe458241158a7a0ddc2f2852a815701940dc864c80bb019405680a30b0606fc0dc81af037606f402e812d09ea04cc50388ff146e2c1c055856b0ace2be410e8b051a06))))) (q (q (q (ReplayFast.packedGroup 6 0x7440b786991d69158e2a683af0762326c2af85630786190c31f81e5055e173428f8bad089a139442dc49b090521061018074907f09c45ce879f0b264aba32bc6290d320a5c32b860d0c16210441f8271173a037c070879f00ca1f14429839f10da164c14a485983a2215e9a6877a8a13000c420883f01c214245ce48558a9a1fe2422c35b0dbd195e42288470f8a1e8432b48438d72478434648418e761cf43e1879f0caf0e7c1388656907f392c72287f51c9120ee0ab84ec8423084c1088304905b205c30548138f8e20263bf87a10b491fd643d83f30f8e1fd41b64805850216923fcc1e70ac2190a3fac7a10a651fb675786ab1d611fae73186ab1cc91e568e1860c8c231df43cf85a583a214ce0f592df04e10ed60fd8036850b0e442a683b5050a123429985a50c223a4c7718ed50afe1faa308c4931c821e54726857f1c9114ce2d286110fda1fd42498ee30aee15f476e85331dd51fd63fa8e4d09ca15dc3098e4a8feb39342be8e528fdb12341c8854d0f2a1fae2438e4f019e3ad4734827f0b151e560e1848d07221534249881f231a121c37786bf1c89192e0f7801c8b4b192c7414285876a0a142d287948fd30344274848a8f773b1c3558ec88f733b643558ee08f2b0e4473a8e811cfa07142bf854b0f8a155443d8e7e850b0ed473b82850f2a3a8c2bb857d0f6210145308ea88f63153461a8ee109ca0fb461887ad886632da3cac28503860e442a587938f8a1da61ce83b3075d0a1614286070ed215dc2be85551dc11da677385790ed1181e2a6854109ca0fb4618851f089d0a160e183910a961e0c3e283ef073a0fac1f4935309b6113c29f846f0aaa0a1476683b90c0e3522142c78307de0e440e1854b0f8a0e749a982851d920ee46a2860780160fee5a18074850b1e0c1f783910386152c3e2839d08ba1f4440f88170a9a1a8c1fd828105120a1475686070dde4c92303c3e9082229841db83a906c612846168c291d721c4434b860710b619523c7c3b907391da62aa8eda8ecf0f0c1d747658efa0742398c69705ea19f21dacea51cee0ed43b2854d0c22123424987310dde121a398c54d07221cc424347659cee0ed42d24763808a00022d2ce9f0d56155475045a3987e124c60b43b58b4a39dc2d186ed07691cc60e180d11c8a392471e86bf008a1c0a397c42908060fa2377c0cf1c750ed62aa83b48c6f4bf41ce43b59d4a1bbc1da86768b0f070c1c882710f361e7c8ba87c50e0a0ea41e9839e876b1cbc1da85870c6e128c73280cf1706166a31bc4fb109e18dc73280cf0e6235141dc839d24660e9a398c54f247518de2a682a30c6e1aec2a0859a8b0f1d8c25187650f8a0e7c39882890b0d1d962bc83910efa211464c8e3b019e2e0c72947638af20e4427d877d108a326439887bf22ea0ea420883ed09ca394a3a9c4e51cd91cc61cf8587050239121dac3cd03860e4440f854b0f06205c3e887c509f64a741ce849f076a1a64351860d186e30cc27e87e88e5f0e4476f87310af23bb453083ef073e1f1c3e187c50e5e3942398c7310d451d463558e9e8e973b5c3558ede8e630a2472846ef9d261bbc2aa8e8e8ddf0e443558e8d0dde15e474b8a6107de0e7c3e387c30f8a3904397c77f102e3262377c6a30512390227dc7d10f8a13ea308c6111d251bb672184931d491b0e1e283ae8d7f0a0450c45a38aaa168a34fc28103a1168e75285a30d3e3a2433b84931c923a84249848d03860e442bd881f231a2cdc72282811432396a355c57b07e61e0a2c5c29d09ad16263518587073e1f1c3e1877f102e16240e945878b16161c0e986810c191a8e0e18391103e208c3c188170efe18342c981d28d3f0e4473a8e7d1cfe07142bd854b0f8a192c43d469b86ce208a34cc2891c8519de0e18e9f0cee3a82347c5811d511a0640b877a8cef0e442bd866d87e6491a32bceaf07e63ac2326c64d0b0215e4768464d9db215ec77045a38b4616962988e9c8b4715342d28ea50aaa39dc5d7859b0c9a0a042d184931c85168e1c885a307d210442a6881f1046152c40b877f0fa2182c0e883a50c9207ac1d9863f0b8e15d2326cbaf07223ad475c8eb10bc2207c40b8a431c89192e2498e3e8c23124c720460f84ea19fc14b86bb0c8d178e1dc81ef0715178675c85791d61169636585408b470fbc20287830b373aa42bc8ea08a83139430992aa8a6b097c11b453389ca184a298c435076114b624982890722207c41187830e761dfc1f7852b81c245bc284c16124e513ee1cf89bf075113d60db87f489af071c9a844d387224a0a210c1b5084113460db8856830f06d40c344bd8386467225cc1b11345107e27f8812883315ec8ca440d838e328a1ffc1c317bd0ef60e1870486db0e445fc4369836a20b20b2c25702c902be12580ae86cf0e4c650436586362b520a8c00b02a10d8e1c98c7080cb12fc032436188ce21620b6c50102d90d7e25f8c628633033c24542f3808a2d22177c5f716ad0a562808750851f0d4c3dd428786ba2d7211fc35d18b908761738ac2841f0d4460441f3899e122a0e6c2e3024106161cf83ef07d621ec73e41838bca15ba0b7c1d102d30a0413f8e4e82cf0dd41c182b482cb119c059927f10b1056e25183a682632ef43c24115856607a2087c259046d02de12585e0815f16ec2f040ad84b60d4c0f082368157) (q (ReplayFast.packedGroup 6 0x135c3ba829703a207a40f7908e909744fc89a8a55203920765d79109220e443c7a1900f0aee1a5c40e82890e0e04d4578481b8c6e0e4c1f4843d20ca29b483390510aee03445308fe71e2e41a417a884a8e63124c789463787d210441c985550e62206c1dc83a50c6e1f2438a87751332281c1f4841107720e943e487150fa218dc1c98baf029a029c04c801b003207ac0f28a3d1e5a041c0678f9e947b124c2a585771e51281e1f4843d029a029c04c801b03d6079485b84931e55206e1f4843d175e206c5038a7707d2053404c8a3d1aba37440688a6104fe35ec52a8ddc947b000c51e852d019e353253bc5770afa29846ea4a3d8502000c29684d7052e0a740f48d50940f36bc6d58577140e355240dcbaf1bae36b46e780d114c20a046bc8a551bb11cc61f4843d07d6133c1c98a3d0e620ee41f48411074a1f248c0871522ea0e4c5d7814d014e006440d8107146a033c7c9481b90363c6a53ad05b09263c52398cbaf1b0e35fc6c18bdf01a229842bb88651ae21cc46c54a718512289e0838a26947b421482c907d14c211fc1488f1d21121acc1418493147929b62aa90629333000c0f7925f1332006a15ec03300620ecc0f582bc91bb155c46e4a6b854233da522c00307d60fa40a6846f019229141be916694cf0acc0f34a5b84fe295617a857923210536001814d07f5294617a84bc81eb034407a4a378aee135a0a6c00307d6053403940f591ba153405c86e301ea28dc0de8a5107da10ec648875094a30f9c4874a4f85ea15e425e48698f4221a251ec69716fd03d605c86e3146e06f407a8119013e10ec3a84a3780064d223b2c3bd0ec928d61dc8b70943302e40018a18945f0ee41d24a278772311a512c37106ea287e10b88ce943305440e6c1cd0069285e144849301be282e620839e940f070c001852c94070ee431b49a3877207bc08389a3175127f635c8690921f02e4487851d013d27ee12e830493472eac00e49998406029c03a452b80060a24295490f8172462c04f88eb86b206a23e0d2b50f8123a6131821691bb011c0b78e9a919f480c03848778a3213b2435c0451ce11ef62bd87bc907f10cc3a8481180060f1401b468f8d1e3a7a3f6c1bb037e01c23f5c38114851fa60f581d08f773a7c2bd8ea08ef31a5c33e459983a6166440887788ddb1ddc3be877522ea1f145a9881882df0a44376816e8f730f1c01a475188060c1a378c43307610bf60f482fd03c919de1508e5a8ac707ec0f3428586961d420b7c55502dd06961919202830b1dfc10f919903a105be2a681a5050a1d9c378856302de19dc7418e3f1cfe39e472b8e8505060a840c2416f8aaa05ba3d8c6991ced1506626848682df0694142854d0ece39dc0b7859b0cd613942a087b107da30c42bb84351872483a378c0cf264905be34c8baf0722208c3c1877f07de05bc0e981eb0de11d4e74f857f1d451d461a681e88e9709c407480de8e070d5c2eb46a38a6e126a303c53f09351786365868a8b0f1f1c1ce456186b2175a27dcb6915ca039c52542a98a3a069a115c70304e506961428555034907e62c38aed01ca29420d2c54d1cee1a6415481f91d460694067848709164c94262853f0a6e03fc07e844f055a1b840d587e909ce1ee43a588eb0d7a2de20d2c6991d46233c115860709f61e0c1f783e926a60fac28c844f034e14fc24d8aeb034a03ac5bd44fb8aee15f4770422b8f761d2c12088eb09462dda0d2c699034a126c5b341a58a9a4c9411581a506aa1782115c2d9024107e61548699072215342b0853703f2033c243848b098a03fc07e8297055a06ac3f484e710d507e615485610a8614fc34c854d09f60a5c0fc84870916131447485371706139c35981a70456161c73487531cca195e2bc86a28b0f03ac0748a3484572bb452888dd170107e6001822b03ce07a40f581fb03f208c41b680c9060a0fbc284c073065a01d227dc2a90ac214dc34c854d0a12121c26284fb0f761d2c3f587ed0ea2128c2c344fb8a9a122c34c83911706139c48786b3034e13ea284c53f0d32142434c865708fe130426183ed07d60fbc1b681eb2545195e34c83910a9a120c27286b3121e20fc5bf45618d32153499280cf10ee1eec3a587eb0fda1d4425182a10b0d0aa634c83910a9a158475182a90a6e1974321863f052e0abc36f86070cad0aa62b0854d264a033c15481210ff2153499280cf055e069606881a50bc1195e3f6875109ae15fc76845e18d323a8c46785e10936293c0738aea8bc31a6424d8b7a8ac31a641c8854d0ac2197432182ef052e195a27dc5e109f5243e758859b09ad178634c83910bc220fc26b8af114aa15e40738e6c89f71a645c0883f1d923ac427d9206907f1a6441f85e19d6a178435146578b36135c74c45618d322ebc1c88561052e21dc3f6875109ae3b7476885810cad21de24d854d0906136c43b48eb8f761d4420a8ed091d31d2c3f582a10fd923760728e691cca1a5c3a945878b0e3b42284c7ed081214220c2c39104e2135c3cf85790af61f147438e7d09ca0612467ce691cca15dc351487789ca1cbc359830716fe30fc61a8697188921c61ac81ac8ac315340f381eb0ac2074432087750d96166c40c486b8fda193426b46f1840607943b3854d07621b0c64d86f100ee216e12e80c88de31bc442d46998d32393c13f8eb482df) (ReplayFast.packedGroup 6 0x79c56d4b19962215ec1c981c710461d8c569458b8726162a58bc1fb23252c562bb90ea933314b44cc4b118a5a016c8684b0f8a5a3cca585c55722652c26286869c960f06cc0da80da80cb0194582d25b02252c0e0758142960303445684a7581a229d257fc0cf1df12bee0688f0895f303447854aeda08e15648254ae7819e3eaa513c0d1019e3dfa3fbc0d1200914b62aa8ae70fee14b45138aed09262be457d8afd819e3e3a57dc0450506071c1c987630e0a1bd4423879f0e6e1834305827104e6038406f82a105ea0194915829495f303447f54a2795ce1fdc29681c707262bbc24980d1019e2ac47d580450dea46d438287370eea0fbc2958a2695ef1c340324af181c204bc1394aef8aae43d2576c55720fd2b9e296805b15c91fde2968ae6892b1fdc24a4aeb8ab243b2573c5551e712b962aa90e895c715542ab8f6a952b155c825452d838e14b454a814d808a053256cc7e718d52ae61fe8a0b9416469a54acab900b641141408a951e6d1c8e391877c9573016c297490fa4222a42336d2b31e0914b60e3805b072614b433680d11fd237e42bd803f0e0d19b629680d10cda243c78284930d55243e140805b15b119b63368ab9007e155c6ff466d80b6400a296c1c700b60e4c29680d11fd215ec2ab8fed1e02124c336452d81a2243c06881c700b6000c801857b0a5a3c1256cca951e112b262ab8f0c9573016c53a81c7029929d62ab90248e6309fc79b452f8aae43b20a6c3930a5d016e398805b029a29d401e8e0294eb034402d8fe28e631cc402d90408e631cc45d7805b029a0e4c70285550aae415c53a8ac88e6315545d78ad907261bd439b80d100b61cc47f58f1b0aae41fc2498ab88e632ebc56c839300021f1c02d83fd073e155c398805b20952b6602d814d1c052afe2aa85572249016e56c80cf01a22afc02d83931f4a3de45718ef295b3033c02d85571f5d2afe0a6805b019e37d246ecabf1e61016e02d88dd217d2aee29081a891bb034402d81c3029a0e4c55d88dd144e1c1456bc03d1ffd237646e827f038628f4105917b007a155c80f4abb80b62aea568c5550aae40a202dc1c307262b4456b8ad901a2016c39e87c50e0a00f40268f0680b70e4c3be8ad5007a2b8c02d8a778aaa3d2202dc1c307261bd48c091850e42000c1fe820b09a62ea402d81cf076629dc6aa404d85120132571c49315952b6e0688ff095b32b441408ad7038605341c980d1144e1cf43e28705007a01347824a278aaa289a026c49301c201341cf4ad795ae15540a68ad11c4e2a646f84ad78aaa2b44140814d1c362a546f74a2785021e7c35f8a2695ab03447fe4ad381a23c12568cad115a6070c1c9855701a2155480a8f4b224a00f40b183fd04164b72569c5570aaa2b440e1839301a23cf413f9009007a45ec10590f495a305342ab8e1e959f3cc414490c8959b0a248924acb807a070c1448ad095930ff48da4ac59f4603347fe4ac387fa46da560c03d00012afe105916e957b1cdc3cc4abb829a385255cc283234d2ab68cf8272955709fc6f94aa18502184253fc28104fe3cf2538c03d0e09289e3be861103a642541058e0c921f155c80447458e4e023a0a6c745029a42fa3aec1430eba1e7a42ac79f04e51d1651381c7029a155c1c990d701a2033c7ff8fa51e6603d41418d99020e14cc39e87450e0a036c09480ef01da128c14b829d21b221548474533a0821e7c299890e944f05342ab81c721ae03440678fff1f4a3ccc8208a51140e1e7c487c6bf211d053648780cf029a155c7988fa3219203d481f8a711b2d243e5d780d1029a155c1c98f3121923ff4249804114a246d4380877d07de1cec295903e8b13243c1f643b589460a845ac414d8aae0ed40a680f507de0344067858914fe3e1c7898d7d0506289a53fc281038e0e4c53f8aa109260e7c3e391810e7e1e840708aad22f92a861408d5317521f1c3e287a10c222ae253fcd731ef2289c7824589a096000c79e8faf1b4609fc55543b594fe034406783b501a2071c1c98fe31e260104528849305061e7c8da827307de0bd4530904e876b0ed414081c7072616240208a510e021df43cf873b15422ae679086bf1de5162678284930b122ac62aa9004876b0a040e380030c221cf43e28a511e0a124c51a839d01be35cc1d98105076929fe2ab904b019e03442ab8a7f038e3cf48048faf213209fc5584a7f81a2155c0e38f3d14fe402255bc1ef15674c245484ab1853a29449034aaf84461bf2556c12f0de92aae1dc810717521efc3e387170e7e1dfc00c80db03a6029c0b0820300e12a963c491689543124c54d91b4953b15dc3834a9b87de14aa54cc4930512162254ac4930b11195e24982890cad2a4613f81d095170a74544c1ef150b4c240e84a8185aa0a2a53fca51140d29f6020870694f340342bc900494ef07ac053803494b715e45d94a5187264c6251ec5570aaa44da503c27f0c2126662ab90d68a671e7c3be90410aae09fc86b85332661024e0be809291bb155c7ab484b8726328a049c7270e82024c8d980f2903b041406f481b8aee431a31bd2fd175105362ab88dd072603d431b8d9910362ebc2aa814d221644dc0688a61203e3d5c52d9142829b15541f4843d07d6133c5d780d114c20a440a686b30132025c40e82811096266480d91390afa29424ccc5771032))) (q (ReplayFast.packedGroup 6 0x437a91b50efa1f1c39b83ef26620e7406f852b03d60ecc0828107121d28de72287571e8d2006104804d086a070c1c88ca300821f1c400883f03860e4437a87370e0a1df4001828909262b2c99891b5073a037c0f581ef07de0ecc082852b121f00dc69b4801900220fe0268f309003070c1c8820900821bd439b87050efa1be465187c702fa2044026843500060a242499331073a037c0f583b3020a041c40080371b1d20460268b9084132b54026c4350bfa070c1c8804d0412204441f86bf0f3e243c382483f902210d402682090bfa20fc487c041007a01145c7875715c920fe21a804d0502070c1c887050c22155484a4811809a0344558466d978e408a104c05b025f155486f40f58926469a026c435050217f40e18391000603d441f804d053a1afc8bf879f0f32082c3828775171e07443ab81eb03de04bc0228e19256e3672097c0d11e0a400c1f98810809b10d441f80f50bfa0a04068804d0cda00f40228b8f0eae424c79b861109261cf45ca80e10ef604bc104466d81ea070c5bc80f5107e19b414081c30722424c38286108cdb0e443ab8e43140e3a22026c83f01ea0a04487873d0f8a2e04026866d15f628dc522c4930a5d01362fe83cd0eae2bec0268b92946f1b0c6ba483f81ea070c1c88b77107e1afc3cd879f22d61c145ae804101a2401c2989002907f03d45bb828103860e4441f80410e0a1e7c30882731962424c17a87ad213920fe03d82810722034451b803b191a400c6fd8767076220fc3618a44946f070c382890f8c223fc2297c10701bd03d614085fd03860e4402d852f121e0a7435f917f0f3e1e6410587050eea385c0e880d103de40046cd804501ea4372487c52f050217f402d890f2122184479a873d0f8a124c43d8ab901be437470b810701ea366a487c05b121d14be14081c30722016c51b87050a5e1e7c35f4a378082243e06890008a5f070c02d87050c22424221ac435157e28dc21a890f0a5e2a7602290c28a5f14bc0e18b79121e10d4861490f8a5e243c21a89998eae3a62487c90f086a2afa487c52f086a2ddc861852f03860e4451b8041086a14c454e90c68a5f2e4421aca37121e2c0421a8045008214bc3ab8998886b2c0421a89990eae2b8c577c55515dd2b8e0e18b790a5d26662ab8ea4886b070c1c887050f1200043e386f90e8246143ac8b01053a15340be8b5d01da2cf41d783b1076610d41ce852f091a2ddc2418ae3099e035409f490f96222cec5888a3716022c9c5eb87571a1e243c2ac8b55133215fc87d4b5596aa2f62487cbd9146e2c045938b1117ae343c3ab8391121e2fe65dd90e897bf01148744bd996222b8a5ebcea10ab23a92588ca3716022c9c5888b4296af0dec0904b1197b22d5c5888d0f16aa2c562bd8b1496232f645ab8b111d3d2d5e1c8853117ae2d5a5eccbd917be011479b4bdf83862de479b4bd98eae390a5c0c1c318f12d561c8890e964f070c1c8804102fa1bd437c8775164e2b8c54881eb10022cee84a855921312c9e02081c307221bd43ba86f902fa2c9c54881eb1686200640081e4964f2ddc0208f3703860e442988a9d1e75281e0e18705140d2c0602d8b3a88831104217830695a301142bd83f317012b260e18b5494eb0fcc2bd8045255928de56880d11ffa2c0414e8a370af62b2413f839109ad28de02d8b27053a0e4453a8ac904fe28dc2ab853120592c9e2ab90208f5b0ec464d854d0f592b6e3be8a9090df21bc1cd4ad195b603445688b2701a23c145888ffc921f09fc4874b1184fe0e445884b77838615ec1f98b76964f2b6c0688b270ab24022593cffd164e2f648014bd784fe2f5a5eccf050a621fdc13f839117ae09fc1c8854d19260ec42138433121e15e465b903095f72bec3ab8e3c97af15dc4874bd3a6623cc25e8c16f1c051d763ae8274979f0dd410b4bc7808a40123e0c7c1073d2eee2bf90f29767070c0a54ba3975e00025cdc43f07612e6627583ea88a315f422844f589fe13d25cbc03d1bc920462ab9009142e4cc4082810703d620446b94b9585124cc406f81eb020a041c4088d9c972705bc6f04b9180b643025c7c16f1bc52e361c883fd007646d25c3c57b1e6d0e661d983ef07312e060e192ac96ff01042694b7b872246d25bcc3f30af64ab20a1c75b0285200610f880096ef010c9564b6f86a608da5b6c05b20852da60208a9c96cf1d5c73b4b5d853a46ba5abc7571d452d561c88a7c96930bd48734b438aae426259ec55721f52cee2ab90e2964f016c8004b218c862c761ab8bac95370a843504a778416463a3abc437076114b65d7875680b729dc02d852d0aaa415a53bcb27163a016c53b852d07262afc2aa849303860344809804515961c0437a91b51c4e1cec3ba8a9a94ef14b453b414d819e3e2202dc52d16422ebc02d905501a205347f24b39819e3ee2598c34f03512c9e29690be964314b458e81c3029a2b5258fc2891e8d2c76296805b21852c6e0678f86963303440678f748a67033c7c5452d8a5a4104299852d0b152c462bd890f838e208c26b877f121d2c3e0678ef295d7033c77b458b819e3e92299cb0f1622162c29681c7072628f457580450e0a14ca575c52d0b161554068901a84df1df43cf81d1242209ba4cccaeb21d1162e0e3839313320a04588857b0b16208c26b877f052e2c64548876303d6) (q (ReplayFast.packedGroup 6 0x11c0b74d0387261c123b1c3950ec5134637584d0999f0e4c66744b98dca12e202fc00300bd33f60e491ec97230f345c8466d97be19b24ffc55713fd321e2ab8c86977715ec5dd4cfb83924cda435c04310d502be22c80ae830715540c14cf98016487267bc57b252d33d6675885899e70b7c1464ceb84fe3cd2271c4e307d933962f9855926852b4619082fe838f071c5684ce180823a2266ec3c50ae52d7e0e492788217071c085486984e22e743cf82030f8a2d7a33ec8690cf9335e0e4800893ff17c44ff4c19983230d265ec6ad0b6532de2f2856c986b45d48b583a5186a076a654c7a505f13296324857281bb06cc0da80dc855f0abc11781e8994706c40da80ec994316048614c99887a291a649cee70afe3b62648c2831e252b061c88ac0990f17c432c86228ef315e43bc4c858af2437a640d0e718ff160486e4c71a1ce15f48704c6b8d5a16aa634d07b0afa41da33cc6bd0cf12e465c885812061318e2c0916098bb010c01d8e2498af15fc2c0912a989700fc6fd4c4784ce032258ec5f10cb22c72622c57f1f59310e2bf90c6988316047d94c3f8bca15c233fc8690cfd30de24691a6986b07ac9774c338e2e2e82616c4930b0d29c61c88a7098570b5c15b4c2986ba1b825afcb5f0b652d562be8b54983317642e04c17853e46ba37dc6fb235d03c608380f0981342742be909697ff15f46d34bd997b221525fecabd04e12f660e3870497af43c42be90ea97a332ec87c4093838e024a5cac2f521f12e4e6fe857d1c012e462bf857d204d2e3e3fd84aa9703071c5c74b11800e47b23a5c0cd0e952b8e2be8fb294eb29d42c0857d1f9929d67e9857f1fb929569058652933329d42988a5516222b8c0e183911036208c651899894eb295457181c3162229d48614b799f320a8484d4a55819e2b8c5888b7904fe070c0008391000e2e042988bf117262e448c68a5507fe43fa5c9c00700022e045f88ae30a622c445bc827f03860e444048a55104615dc87f4b8180022e4c5c080cf15c62c445bc827f17221e643d0877510de2a4484981ef0d8636725c8c27304e20bd47d9829d21392e065718b7904fe070c1c8880917022b8c5888b7904fe202443781c300020e446878b93172121be2bd886e972343c474f82f5008208aa437c7c70fce21ba588c0d11ffa00040038bf1019e03445888b7915c6070c1c88b91104615e48064b91972a3de2588cae316f209fc58881c300020e44003880901a22fc4298900d262e401a588c0d11ffa2b8c5bc80d100020e445c88b1117262f4257dc2a115f52f4613f900b200640341508bab8b02135a5cac27f0f4209c414e8ff09727001c5f84b91819e2afa42bc85715212e3e404882297032c544114b799e622b8c00080070722154c56985fb0bea070c7a08a7f14a92dde0688f0e96db01040be8b670e01050e020817d02861c02590cb210c7d2da6311832b05152d9e3a180f296ab207c350c84d0d412cf60218e88966717c45994b3b8af243fa441d1d903221c4e3898882966719643134b2797562e8258dc6590c7d2b8e57185790aee15ec5d780d10002001c2a985fb09020ebc1d883b3164e14c41f58437163640c2593c0070002154c2fd90f090df0fcc022886e95c740fc003800117e20e445888ae2963b190c31f8b1d076129f622182330ba51e4e0e28a7c8e971e4c08a874b076214849794b1b87de2dfc7734b11800e000499a4b018af643c257dcf83053a3fea571cbaf10461e84068904d15c63f8a576c3b3263d2b8e56a92c916352b5617a904e95a30a745994001819e00020a6c28320e100060a6800100b63e9a0a6c14d15a91d2e1d88793013604520a6c0cf0e9600040a685551f7505363a58001029a070c1c88ad11f721d5c2988e5d16d24b5a568cad1029b00043a5814c95ab1d2c0008ac495872ebc651474b819e1d2c0008abf81a23de255cc35b146f17345d6490f819e03447c0474b8aaa033c3a580011f551d2e3a58045038e2de23a5c74b00021554573474b8e960004587483f819e3e623a5c83f038e00041c88531121e09fc505857714aa208c206874a9417033c7d6490f80022c6a41fc001019e3ea2400c0cf1df51e4e15983af03ce2e2c080474b819e1d5c60c87ad1cd901361c88ac28003200402680d10e963f8c7898aed09261e4c0008baf07221d8c3e387688f271d2c0268f1315da40fc14e87928e971d2c41f80008e971d2c41fcbaf01a2013453a8fe28e97034402683910e951e4e24991eb0f261e7a3a5cbaf1fc6411481f8b670a62010482487050f122d72085c29d241104261518f4c81270a7464240018002013481a40019002000402681091cee01345d780d10722042c41f84931fc640fc02083b105061c1437c870108221e7c049873b0e95042e0268aec80032004068804d107e243c2fe849300023f8c0848e7905062ae45e841098eae4112000c90f175e0344026805b141640fc1418493072246d4380800107f21cec8c688170f8e037c138860b073a0424085810705421f5e32a87d70775282e0208fe2921f013454a483f809a3c4a400c04d16d914ae14184d6886b101c18342098512124c408404d8412013421a8801008a14ac41f481187ea282a400c801102208240268435146e243c295c49307222b2c295490f93322a72295c4930512070c1c880030e0a) (ReplayFast.packedGroup 6 0xdfc10a4a09954e0172382cbaf0e091ca65d78b7a8b4310741dc85a08b4f151c29e844f0a860f2c0df81b91a262fd461c83b915c21684508808d141116860df81b90e510af615e837f0712085c2028cd2857b151c1e684090b4e168415e483b899e0ba402e45a1a6860f342d087db8a7a06e40dd837f06ee1f6c2fd830110751f6e2a1853d03720dfc2a3837700ba1f6c17f45a186fe0ddc71242bd8a8e0f34205806d081216842d383ef192e080c1c2837f07120ddc15e820123c62f9c9778a40857b080c15e4e2581a2120417f805c857b06fc0de82bc854b0a9432a4671975e1f1c3e187c50f42205c2a582730ce21832702c4c5023d380630091009bff379409047478e8e0e9a6fec0fd1bca4c926fcc4c7254137ce26184869be310742e24de5898a121a6f0c34d1879377613380ca9bb306ac1b892029ba30dcc6d5c3710515362e1aa80ff034d360e28986e504ae16dc8f94d7b81fe06a26bcc6430db935d616f812090f3143c33786c510f21a9a2eac4bb002a175405a43bb87460eea3c8c3a3084907c60f8879110b935c60e482b49aa322e40044d4d84c208524fdc35313f5351623a840a84c7098c10a4d3792060022695c8ff0011347e194828a8e4b309c2eb43e387c61c9402c4bfd97fa32fc6278cb784fe32525fec297197e313c0da81b317fa036a659c32902f113ee39b80dc846308c461e41f983f213ea658c51b060d323e06281fd078e00e25d5ccb3089d2aee1f384ec90d3027455d80a0905b0c2c408c2c90f5d1f061be92028b67148404b81a689a31c540f78c5b0039127e138879b22ea056a24ec35304be0c121f8c555196d0db62f2822b8b5e16ac19786b4809301240e0822b06da0fc40e49035211e070429f853916f2123468f8cb107d21d4420083ef1c1a42541cf820b26450fc60e4804916f20fc430d822b211e0e4468f908d0aa2424c3218297093a2eac84e449d87e22de4024861b0456154432182d5191e0724790854f0c3e3434849908f091a347c69484cf000a13a41778ff1212e0114408857f1c1a47e43e043f18392347c1f8849d2122346c0e483f1093a424468f896b211e070429f853919621bcc23b847907d225a44b8889121260fcc1fa8417082a059224ecc9b03810fc611581c100920db6235846d0bdd08ae0e481c116f2347c024854f045611ac234846d06da25a44b8856d0c2a25d42d5858d21290db60e0822b08da11ac0248b790a9e186c2b6422b8392070464d9091211e14fc29c8b79091a347c0248cb1206a08ac1f786f308e60db468d81eb0c36298a115c1c9211a01245bc909b0382326c848908f091a347c81a80070a9e0fa484986ab212a08ac251849f093a3e642d98d1b12d225ac23b847907e210544b884d1112116ce246861f10d216cc14b8c8f05be03fa115c04916f2347c2a7896f0c3e20b469541c1839234a469b8519076242441c98d1f211a070426e84df09b642747f89093008a0bd41154d3796f201240e48cb109320c1a698d26b00e534be4e08c1b0b1e26ea696c03f07ea0f8a695cc8f0b6534a62a880070915349e2b98d258ada09a48fd46658cca132c07f80fd1a470d5415b4d1f8392423432f903495030c7c5404d0d8c4a190c1948a809a170c7c145465f84fe3c82024c291039240d4847865f0766012484c908d050232c42a8800712de2de424684c1073a1f0c40b860b0c92122c183851b12ee18fc315909a96f315440038486905b07248468551000e0b5417082df130603fc3218b788d2b146c245465f839240d484c908d05020a444b2865f1b1a0ebc84883b9211d197e0e4908f052201240e49035213242341408cb10aa2001c002865f12da0ebc4b790911a36122c28c8307098a22cc01b81eb10b20a5c07486951f311ef601b81eb10b1197e0e4865f21311bb62a782dd05c215ca34ac0ff0206131429083068d03082c49c4049839240d484c908d050207042a7804907660efc235847108ee42441f4908f0726424c19390950b5e080c37681d2864f1ef442f4049809214fc0e482e508da17ac1d69095212234340e483ef211e0fa434a42e58a9e0b92024c54f03920c9c1f780490d0215b423685eb211e0fa484a869587e6424a340c0490392426481a908d0502153c1d984770ade423c0f5838b0cbf124c7904049864e0fbc0e4903521324234140854f0c920124235847707d2423c84983f3212a16bc2d582030d2a074c34086088093197c19383ef0a9e0724847804907d2424c1f983f5212a38342f585af0ae211f413180c323f501260e49035064e153c847865f0c92426464d9091211a0a04237846d0ae207ac02481d112ca1dec1cb882c864f072484c8d0b0cbe347c84883bf075a11a423683269a3f072484c8d0b0cbe423481a82810a9e3434193847108ea11a42b880491a3725944b583a312dd01260f58393039240d484c908d050200140e0854f1a360a34194832b00e216b4706909504160744469888d0eea012437a43278392423481a90990502153c4b489bb051a0c9c19585af127627042c790949a17072481a908d0502153c68590911a1a15b42b783b303d6423c1bcc379073534360e485e908da11cc84b83e9136a10548494d0b8a9e0efc95c856c8df74354111908e838b071401d86fa9a0f088c8634d058076380a53bc27f1c85070e0e18a7682df)))) (q (q (ReplayFast.packedGroup 6 0x169e2fd91e88b4732ec5808bd08b4325fc0044559934e154a1c4c555208e41041c483f3208a133c1c88a9509ca139c8278fe30af2207c432877915aa40fa01cc03913f5127601c849c8a9300e4658454780722eaa21ac0390869110601c84408a8700e43d6453d80721d42108c039042114ee01c8b7280c700e4031449180721bda17dc03905f5103e01c86f2881700e490743e180721522183c039060d0c1601c830487130f848228389209e133c205804509d23f8a205c555208e32d482043e18712139482743cb8ec621ba1c4c555208e15e42a6904100020e442a587c525a20e7a1c2c2b30ff10dfe1c88377873e0af68c08818841b064c5d381bf81fa06f616c8124837715fc5a341b98e4647020d7c417243505fe382879f259101de1ca8a3e80d313941f6405d8bf6120a026cb1517f100e60bf8f0f00ee00e40bf804d06fe0ddc17f83ad07ce017201cc069009a331c15e839107de151c01c840f008e3b243f68003035e28e465c8bdd091a124c2058bf6835f000c6638391009a0fbc62f8bf3193e0f842488cb8807300e4666407780d2331c02683ef1e8d00e66468069198e0e440df81bd17461f1c10681af037206ec1d9803903f606fc0de8c7500d2331c1c88ba30fa61f1c0dd83b3007207ac37c916b19d20d8c2088a5d25a6307c5b180768377331c98f804c837301340348cc707de06fc0de853b000a3c520d7c069191a15542a183850a8e0e241e5853d035e49c432c8e74835f31d466383910e0a1e7c50d8385037206ec1bb81af07722fec25182b917da0a849648af502562aa229ecc75198e0e4403487050f3e14f40d783b917f62fdc5f0927717d914f602683ef02fe01a46468c75198e0e4439485470a860f2c2aa838506fe0e241bb853b039247ec17f857100ba17941f38a5d047a168c2d3841d155e168229dc17f009a10142fc8a86841b331c0bf804d080a0fbc1068b5b09a50836663839102fe01342028ba30f8e0fbc10680031802344c1cf8c1109231234205c5f5090d08360268cc707de06fc0de8a4d073501a664680411846331c0bf820d1d92013415e87ed14b2188403443e1998e01341f78c75020e28e450b8d16841b00f4602417f942a331c0bf804d07de2a3a0bfcce30a8e013420583e102fe06e40dd815706fe0ddc106830087c314f4671820d8a8e013466382bd08163d142f941af998e284402641818aee152a0bfc1bf0376000c786413d8af2152a03bcc750e021d6c03b404d998e01345308a28809b01345148c8d037206ec29d407782fa04f441d8a6e809b01dc51487db140215643ed8c75072200f437a871f15821f9c0dc81af037606f45ea8cd318a2336c1fa8163009a15ec5468a7300b228b4247849107c2093c106818102fe116c5944a018fb601dc01e8a0107ea338c547cd1318a128062a1849b007a06fc0dd8c611a3a2f6c0b18493151e28022acc559197901de0df81bb00ee3012581c4d502852ad61c88ba294df05f46568be6947f10447224a2986fe0ddc18081b9037628a40ab837f06ee0c04660853d00ba28fc2678c75037e06e46638cef191a0e4417a814318462964666809f192e10445f3879f0eb209d45818b7a94532cbc602837f06ee0c0466080d118ea0e140dc81bb06fe0e241bb81bd19de315464682f502c628a453780e715693b360f5821f1d993c3e0688f0e9e2b3d1c0194ec980163c547644f478766134a7a2c0050fd917ce2f985470aa615642044f438efe208a390c0590e422f9a787c1b903763c3a547c055151d3c765d187c69e2b0af43f64f0f89ce0562786c7db00e131d650d8c749e1717dc3214f09850221625fac3f317e93c1e2088b7a825304a43824ef7807a1c12773c7150de93b8e0f78ee1a37a0772034c0470a86151c0344ed583de07423ced1690f3a0e9a766c3931d5a076a764c1bf0376002c0394ec7811a2dea756c7050f112a963828aa49473150c2a383a1079628e274bc705240d3a4e11b85d680ef1f6c03b485784fe215a747c1ef0ec93036606917c9cff172c11c4e75a3f615ca680c391181b1c143cf4bdb9a3a31846898d0096b70e141bf838906ee2f6c60683b916b5391672283e49ccb128c5bd4e4f874a2e8c3e94e458fc22f9a712c4cf168d1f6e1bf8389042a38943ed8b2f837e06ec59747db9c4a0e241bf8215037e06ec3ed80729c8308042b847db8fb60e241bf8217000a47a2504c417074914f629e84ed1411389615e8cc680db01b40044d138722124c65c4bafa2de124c914839e8a8b2ebc2a24cb5975e32d2193cbaf064d2abe5d78aae95832ebc5604b55975e2d52538cbaf14e11a6e5d7869a82972ebc0a54b6d975e2db2026cbaf00992e365d78b8c96ff2ebc5bf4d03975e45ea528cbaf14a1212e5d7884a99732ebc8da4c97975e340a3b1cbaf0ec50c0e5d7830298f32ebc9464707975e1c1a5a3cbaf168d30e65d7934688a32ebc22846ff975e1bfa431cbaf10c52fd65d792ac965b2ebc5964419975e106237ccbaf0df11bd65d786f497cf2ebc8c24701975e1c02411cbaf1045207e5d7881e90332ebc40c4be3975e45c22a5cbaf0a952e965d791ca8dfb2ebc37e4b7b975e2e920a2cbaf02892b8620e83a8954f2ebc63c4143975e050a520c3b909a517862fb85e094230fbc269cbaf09a5168665c8be30b42307a15ec2bd0712) (q (ReplayFast.packedGroup 6 0x317e6c28c5f1b593186236857098bf0a046eb4c55911600140188927115a247c00380fb11ea027c07280831a7931467e08f9505023f7a615c88b1847004c4914c1f85420a746ca4c118aa2001c5c28306980b26a423c889a9803005445d4a1b9276286c4e04bfb85ea369a5fcc92712460e8c49443158022005c44b416b862a05aa5fbc12b1ef52fb648d81cb12612f8614e829f1dfd2f6e0698ef297b324f41d1893e97a32f444c180e512152f4607380e911f9237e46f88e70746238a472c0d701a623925b9c8ad03ae22c23a8c1d700911c960e48c2a8e27063438986c48da31bac12a87ae8ca7144428b89e08bcf180c16686528a83001c149834d0ee514d629a85ce87a70e545d291750d360f4c1d240ab81561544003800509161504235847108f22fb401f8043008a38847538d312015150605584dd209a3cfc865827f072a0c1c24884df220a402c17a804517b113762a8800717c1104e2a8800716c6326c2a040aba19641340248f3f01562fb401f8043008a3884753900b19f207ac5598297053a2e9c7d840ab9b4a104c753804301562fe2209c11d1b4a0ebc87280ab008a402c0c98bab09b902ae02480ab0822104c66744dd809204741d790e5209a36940f78193013a029c5d382971dc2104e1dc90d887bf0ee4268411d9b4a41348658f3f04fe01240e482bb1f620a740838961023a22da055d0cb209a01241d690e507be16d420a85e71e7e09fc4b580ab08262f444a986d1044625fc75381d71696028449382dd09ba02e48fd44dda0163cfc710817302c6238a209c0ab0392374411c43df875a439420984170bce010c03d90fd09ba001c3a886d101fe2f6c1ef92f30e490f7e865904d07be0e540038f3f04fe25ac5d1828b0fce0ca418f8b7307c92f6e865904d05be25ac52fc27f1e7d1b462f3904d009200140e4835501ee0adc16b8927006e1b423a8c007039203f45d581030bae1c0e16c8357056d179e865804903921d42209d0cb0092072420985e70e061d4615d8fb1053a25fa368c1ef1b49179e20983ad21ca432c02481c917b515661488d1a88273a9c87e86d1046a087c26e83ad21ca0254600841317ee1b742e790d900920f7c1ca800517f60f342ac85e5081115662a8854f0ab20fcc2f290f688270eb4872841321fa1b4404a8235045a087c2a8854f21b21d4452f85e708e643dc1f9855894bf01242a7847d07de0e6c3df916b14be076a3a8c17b21fa01248658ce7000a153c1d183b90ea236947d885e90ae200cc0ff80f7060a260c44e89db06120a6c14c825723a9300687e8ea70da2087c4d48049075a43941ef8395000a43645fdc3b9253e3692368c5d70ba6029405082870da211ec5fbc4dd060e432c1ef83950aa2001c94584e9090e379424c8d7b1e7e440414b852a97db0f7c5b444dd89ba0eb48728415082e34a41d690e5219601240e4851d17b71c0c15d8fb1053a1f7e4c183a312f513760e487df21fa34a428e89c7120e2f445d584dc97a301244a980a504463a9a52fc1eb0ae11f7e69481c90a3614742eb89c71756241c26ec2bb1f6203ac4bf43df8b0244145ed84dd00922fdc2bf90fd17a20eb4872857b21ee2fb45ed84cf0b0244141e6854f14be0c1c2f385cf0ba61a0c10f85ab07de10d4710803f07be30d43ef4a5f875a43944d4854f039243646008a470bca297c5eac57104b608da5e8cbf717da2f6c2bd90f70afe43f42c09105079a14645fd83a117a22f5429f844921b23006002854f077236942f283f1099600cc0a88b3f1a8a2fca5eac54f060e179c2348bd497f72fdc5fcc3af21c92fde5f68bdb0aa2001c1d98bd121ca0ec428c846b0a8315041834bf38d0616aa5f6c3db07a20e545bc848d197243625f0c4c1090d2f7626e854f0922103c2f385ab0d06173a5edc581220a001c9454bd58b561ab41724bd1874a1f248c08bd107ae0e6c86c4bd1999e0122381c007039203f40818bab05b2029415b87031dc92eae00381c901fa4bb40814b73899e05725b4c3950e0d2d8e2a88007170a0ec2396c46109fa02cc354886d0e59036606c80d711512d6e002840307d22cbe237807293af27ac4eb860312e92ca62a8854f05220b7c5b4412d800e00144cb812d1a552c062a7847108e615b257ac26123f52b364e583a3135d2abe6c581aa95530c941804a8fa0ae41fc1418f1a951b26942de894c91d3001410c832111d12a1e2e38bac94e7160c10583f7183523a6474807294df0a0487a4a5da17e436c17a8ffe8b3f0cbc2cf8a5984ca085a526ca4d04fe2b32526cf4905023daa1e7c455079e108a51fc1c904b208e251cc3750429285e50b8fe2945b441c1fa911a945338541f98e189437263c4e2866f21f2388c105904e942f37ec1059004942b00bc8fd4a1180a2014c49d480b8a9e284410c44958a0a12bc24a880a942316ac13282149403003c08949fb839239fa4d3d0e907ea434a339c9b9131e19cc87c483b80ae386a3fcc1c91dfa3cb414e8f4a8cab0b4432a47ed84ae02d208ec2df02391f6e28c83b08eb71d6c1d841bd81fa040c26281bc8f5b064c07e4779800e016c2a9477382b20c8c180431987620c643b3875b8a32326c1834751853a1c8e8b491c701e51bde2be87728de70cc490146218c4235fc6c382831a9d18863108daf05123552310c28104fe35722f9c8770915) (ReplayFast.packedGroup 6 0x10c0208c0319a2322c5c184e719da184c66c85790a961cf407780dc809f071c0348cc5036a06cc0048551192a09fc06d87390e7645d43bd87c3074a441c0e983b303d6121c67c848d1806013c1cf41c7838e32bc5fe8069036a06dc0d88003000e03440679135191631cc65f8c0300820a746108b590172128c4fa8a0519ce08746ca8644838f2ff42b1406980d2071c82d8c20838f2f045f281c707660f8c601839319f207ac64a8705189e2b6c65f406997822f945fe81c70ac632bc1d9806919a20f8c6018411082e30848c58ecd19f1071e1c98f1d0e3245d41d28bc117ca2ff40348cd107c6300c66283930822105c20a8c2119be2ed48c58caf043e1c840678c73038e32fa390d23b0aa23fa238cc3930df106061dc8b5307ca133c1ce80ef891a1212034ccc5036a06dc0d8818119be01a4639872117ca0ee400c871923b603bc208843d011e3082077c1b5198a06dc1dc80190e2e1efc5db83e880d3060466f83e318061cbc1c981b5036203bc38084a30e86339c07685f9052e1de4321864700d2121c261840a83032f045f28bfd030231cc1f18c03072606dc0d8806908222dec37c8e4f09461c9c1d98ce7011e17e46108151043a190a034cc6f00d2450c6454bc1998a0e4c0da81b7077244e20c0ccc507c6300c1c981b5036e1c845f283b90032429c38d84112606060466c472187c6300c0678b8319da0e4c0058009197e154489b8fb9191513ee067811901fd03be0da81b101dd0f8e66284fb091a1c8464580d125e212141f18cec8e4332fc6628393036606dc5e0872119a10f8e0d981b7099e139c66883f50b020f8a27dc39309f6313a8a1cced226e32fa82dc393036e06c482d4bc1836606dc89b86f519da1c7c5e08a60a2733b9c00c5137836606c417a814480b31c7c02c44fb89f61bd289ac03d00120344645501d97de407467f513389ce1212895c54f00b60022892c4c5060d2c1e0da81b7160e006438b8738a23703fc888cadd0c85442e1d78c9b158e0c1a42dc46f10b544260f58a84a20f2a4465f40ef8df21d04077472187ea1c8285bcae90bae097c5b750a7836a06dc00c9307145d42162bd8d9e987b08bc61e449f8542127a3e5c57b0f9530e61f98c38a0ff11d42d74bcd979a0ea283ec043192d41a612c821726060852831c51d25e5416e3a286f8a0b3000c82bc48b205b121c814c3b1193614646268306a04f15f42a54cc98bf24c921b7c24d06260dba088c2c501d20442578c68323ed2b9e28c881388d20c1a3fbc4c70cd1161e261864288ff130c1774399873243d4573848d218a3ce4141847f21be161c84a829d157a1b0c6cf458788fe437c1cc90f5218a0ebc1d98f390506434c823881316e111fe1cc90f508fe2b9c24690d300b60e4c79c90c505061fdc0688af10f8e2dc451a839f0766367c1f78cc9212a042c1f5866c8733434c1c884990fee12341cc90df07620ebc22083b31d422b0c2c343999e7243148138ae71e72434c1c890c5093203443fb80e3091a2bc43e390290f3e1cf477b8a510a5e386c7508d9f0dc60e6450c5029a18a1fdc573827104e60a5c15082f521ee43e432c8f0a95e30e4439f87a115e22e8a813c27f208d409613f85a4957b09c455e852ea0470dc41be823698f70d8c63d92c8a0431484637501f82be056480ec32302f1216e04c885aa037096c1008373046d403e20d857f07ea486a7c7cf8f03b53fee3fe887c9fd70f1c019459987fa082c2cc4daf82b236bc0ae4fe9a5a20e727f2c58122050de61dc81ef06f11f2e1f987ca9fbf1f443e283a5137e0e6a7e6c54d1f73139c24543858a9a0e1261cc41718713e7e305880f10313e3e042801a9f1702fc04f4f818762326c2054f7f89ca122254dc36309461f3c4268a9a9b2b0d746ca4ddd8a1e37726c3c50f1b0d3dd607b81ac9ed709a416b83049e971b2c2e84dd188ca37423c8c4570f2107c60f886549e93145c04685bd11053d1e17182009e8b1164963442588b216ec05791cf084914561a08515032108f61b8837d04793cbe28c844c99d32f846748ef09e5b0d6c36e4c7d8b5631f42d74d21917a34846334f1b808a3c5601e8e189e1f0114786c4d50b022d1a77ec1ef1dc30a7c5594ec9869614ea73fc05301a634ca3f6cc6724fe1fb273ac65d060d391634186dd0bde1aca0c7c33b031d377631586c49baf18543344dd18102092405a45e781ca0b1408944b7896e179a6d8c5050d390b9e17384cb024536be1a781ac9b5b03dc6cac52303512fbe5f792349b17132c17386689b0f18c4362445f88be177a3c8c50d0f2136160da84bf0e211fb623387ec9aff410c86f820b1c2d358e1118ea8863f0c7c1a683049abb17942e74d55885a1d9c5cd83069a9f11bc6ee4437986214c421b8d45886634c62a3848494d729ac9644d1da63a207a61fc555187d345e318895699df131c235830698030c54600888499d30a847974ce3a16e0a048534cc78c422582333ccc71ac635b2331c6670cc6333a66dc953139216e44e74cd3981e09b45464ccf8aa2001c9924ccd800e03fa663c1c9183e0a8c6d84cc192fe075c4a94b7396e622da65ec1c907060dcc050809f0472148c2e74cbb8aa2001c6f9431786160c5c4d04cb58b9208e2658c005006211e401b4cad8a9e17a42b84c9f916200444474c8d8bd2174a63ac5e90b9d))) (q (ReplayFast.packedGroup 6 0x1b4413d8e8084f3175c1a5830504863b247b5894719b60c4c61d8be51d01063e05285d7069635c4071830507da0ec4486890b122e241c47d850511f2063c60783470b7a23d47648f6b04ce23dc4888889062606dc0428d8304f23a0201cc1c90072127404f8ae90475063e483891708a6090c0e485d7014a23e41a385bd0d8a21fc3879243031e222404280b51d0207bc748418f84d6364c4f78910816f0ec48fb880b0c2e15443238629000e00143358687061e0cd41ba83530bae029405b8d2b1216245c48388fb11f2143c36285bd10fe490c0c788f5048e176c0278d10831f159c0578910816f175c3318653031e47ec007856b0ace336c19e89f510fa21fc3ea9243084a254c4d489c908c602da212c4b912ae253c258845707750cf632989e1139e257c4d989e9011a10920c7c6530362175c30b833d134a273c4bb892f12be091c0468c25105a34240c7812702561bcc479433d83621b944fa91ef067a12e446a4be584f21eba46ac949123638ac12a824d12b2167c49844b9811a16f4751433d932225ac4938953048e20b2187c80b0d0e47dc30b86630aa2191c31481c90cd635c4071830f067a06c432984b91b221b941a489f5110247bc3b8819100f642dc11d88d517da0cc418282431c562f944c8882d124d38ae4a6882d1235364631489a5139e25dc479892f06760c2c19882c90da2167c24e895f014a072c0468e768da3273c0d881c915d227a43688d09032201ec046823b12bd12e619e880b23ee198c2a886470cd612e44e788f306620c147b5825b15d2336c4af80a51857023475144b98ca6154432386631ae2038c3148713069227d409388810ee2064403d80ad0de6235219ed1f71016185c33185510c8e18a400380050cd634ac4858917119a241c47d833d0a1e0cc4362830523de12e447a8f6b04b6099c57480a519b623e444480851d4512e612186e5067a2ff4416430f800e154432391f70cc635c407e80e310161a1c31480050cd612e41878d910a1e38ac6158629039219ac1a489f5025622044c8877117ca06444a6807b216e08ea715c66b0c52038c6c8850f0972001c07e91f70aa2191c0028713185734ac19e86c510fe1c3c48381c915ba2e2c007802b11ea222404f845b04a642dc11d80b5010a23e2187c80b122e1a1c4d2812b067619ac18785510c8e47dc3318d7101c627842888529831a1dac3d382f8897312e44f08917134a273c4d98511067604ac1d184b1031a12ac3fe876c897312e46c88529131a30ac4814d9192162654615c12b0e2514a60038005096214a46958907067a0e8c61586c48a5312c438989f5025621f44c887fd074612aa0a7c14f1b2112e629385290a1e144c25c89aa971f12c41d18457171e1ed2389c65306921c4a704c5910b26279a547ca4d151d336e66d8deda62616f42dd89e88973271c48389cf096212e26f4cedb1bd20ff47604d93814e11bc23c8c05120626cc5f2894e999f0f1c56e480b901647dc33185510d1a191c1a580071ae203f42658cce91d310c4183480b8aa22c6a108cad10642053c405821111d1364619182fe826713f427f88f0825b04b4099812b121934fe37586e913c933b6594862699cf0d6c1a6868c99bf14741a7815503552d8619f834316c110961d1842499b30d2c15b49f986ba02923dbc50d10da1eda4f9cd3f1b2610746c8449589de12524f8c17b17a203ac45b48d591e623545f288e28f6f06dc25887b6904320844fc89f1011a27ca668c03d1be93316265821d020614741834cbf9f963f4420b8e6a990f18c456d86c88b2b321c2ca85ee8f2b1e541394c558722393a322c3af07620acc08a8a67020615ac1ac86450b9a315233fc67f25912aae5558283050237b265cc63d179532de16f92c0995f0e441dc8c95882a393a645c0b910d12cb601f83f5165931ce51a922926610e3612d8353071931561d88f0b175a19125e6cbcd16a11e1620e931b04461e145de85c091d7027c47580a0989f3e4c7c482831ddd30ae43e87fd0955040608080ff019a06aa3a4c7fb0e911b2631886c88f6f11943db4c218746020c7674c03802639fa5ffc27f05123efa30bc32b0c2d2fb64bb896b11f62f944a441cb97da072c47b8947127a2f961a28f4881ab034c06a896c978304146158c54976f2f8477a4b7b848e004496d415b82b61f441ec4b5383de3662583c2231cb51b261a186c895b73fec2534aab9c122aac71545db8dca0cf42ed882c940b1b9428786312401185e1708617051927d61a486c489c30fa42708cee8dff00fc37f48478e7e211a39cc03f16d11c9e28c851d01491c8600187198566446a1f1c5f906310f661c9854a838f2ffc6d040dd87e632e2034c46b08f2027a027c04f17ca33141dc8c4f197e32dc583404f80d2013c20880dd0006001c06880cf226a322c6018041008a30842c48cd081df136c1f640dd809e104403480dd191603bc6378cd081df104406e8c8b01de06dc01f804307b2300c61080b9113e48ea077c1b3036e06c42738cd1007e010c6018c21017248ec4448149110d03760da81b7036200f402080451806308466880b92476222444283e907da154428e8de50a79013e6278cbf038e01a41c981b503660374610804f0016300c64a803d007e09fc6458cd101b6139c5c1873b120233b466f857d103d037603483930076) (q (ReplayFast.packedGroup 6 0xcf64ee85510a9e1a1454089df0c4a09de4b7860114fe412a09cc1c90a5208e2072c90b0072154413b81390d9e35c44c1864301ca0cf2315c0bf0139176e6838e988a53031400281c90476096c0348034867b3e8c09c827700721b3c6b88983067a2654485826d12de14a40958d1f11cd14a609c827700721b3c6b8833d132a260c136896f000e3de468f81568273072415d89830272277429485db0c3f012414f8fb08bb704e44ee8fa30a53072415d85da81cb0394294413983920aec4c18277067a26544858039000e194c315868313b2057c30f813915f518ae32481c90576260c4ca85510a9e277c389896f0c4a09b4300862a8e27277c48581c90576260c07288c50c9226542a880070a9e32dc68f89d10c46055c47385ff02562bec80a465384ee0cf44ca890b0072001c32986830eb61c4c68f815717ee239a389c9df0c9215442a7871312dd1d6e0e482bb13062654485800704da25bc68f815711ce04ac1b5465383920aec4c189951216001c4ec815f0c3e04e41b5cf77053e3e0a13bc90b067a265419d81b10072153c1b98383057e198c4ee8653118a09dc4b782dd12521d6c1b5830d062224fc4ef859f0add1d6e0e4824704aa255c65a89da86d712fc3748d1910ba0dac14842778ca6231433189dd0dd20e0c1b9890b067a265419d803903920c2c13b82bb05ae18a436589290472255c123818684ef09dc32988c50cc6277419e8995007215442a7898317a2190c136861f0d06277c389c6251825194e33189dd067a265401c85510a9e072416c82df1306190c4b7826d0c3e1a0c4ef86250c023efc315d0a9054644b230fc9951216001c0e489d902be04e480b8f7b05463fca2edcbd10a530874462433d807206963448d2882233e24025cbff1de900e608881a513c20d2419e804b0ca600e400381c90cd6012414f89830576038c07e82d904f20adc4ca83710bb625bc1858529024e04ac90188e68bb7072416c8dab056d09164af862b12b5072e4d2862b133906960e48039034a001c15d80fd05b20adc1ba8371066a154413c868d17560cf408881b10cd64b342438de51bae072c374862b134a257c2ed861f0d5a037410b920306160b344a388f3048a04ac343cca90f5d176e01c81c9034a1a1c15d41cb8072001c2a88487034a072415d80fd05b209e43468de51bae0adc1b88111133a1a1c0038551090e12345c192cd0d5a480c477812b200640147ff86ab1fc50696025833d00920a7c08880390aa2001c08186d10d8a198c5bc84c30cd2375c30d868d12c24b346ff81a513e222dc5ed88d8829b053413f82811ec105360a68f1881bb25dc315897280970cf402581cb0bb60374343c551000e37f206ec039067a012c0e585db000e03f408182d904f2154434683930d5a43149668b83090e3ff4861848d217e2a7406e45db89463e8a0e5c04b067a044401c81c90bb60aec34386d10d8a072c4f88fa28da318ac317898a8d8b27b431889868d0f072415d8fb709b227c44c5862b043a261a2edc0390aa2001c343404b867a044401c8551000e012c2ed8687820603f416c82790d260dbc86045db93c215440e482bb130618b426c89dd075e0ec41ea8663098e1594677868b1bae11044ed86c3087e185c4e8823b024625bc4ab88c50b72039406b8efa89b307247db82a321410f561d784c70eb5012e0038b8313c20cf408880390aa2001c02583d51bca03f21eac1c90576260c31689dd099623140728fa285ef07249658e8a80970bdc01c8bab1f4600e40e482f717560aec4c1804b18160444072812111890bde025811112ae3a6404381111d8e255a025c5db00f604444f08349067a194c01c8551039219ac54e88bd0ed61dbc3b887a70e1e220436385b507aa2eac15d89830c5a27740258239069a339c4ca861705ee0c2c4b7404b84ba096412f889d127e276c025917687ab04444f083490ca619ac03d88bd0ee2220436385b50ed6201c2a880a5013a255c23785b9060e276c28c826b25021a2c4ec859d136e13c41ea84d88bb7176c78380a48bb70cf401c81c917560aec4c1804905463e8a25cc0ab1fa1109614e804886df0ebc264875a80ef01dc1d8433d80720c3a17fc2ff02050c3e00380ab170643ba088c039039219ac4858917061e0aec47e83430c62361c43e874d067a0dbc21288ab17a212d4162811102263e847ca81ef04fe23d447d82dd1a15109601c8917031e2424187836f1216072415d88fd0c6232dc47d8fb11216072415d88fd0c620a7481e827f19d10dbe48581c9057623f431890ca867b242c48b803903920c3c15d88fd0c62063c4848551000e00143468d2b067a2f444558cb711f609b4865433d800e001469581c9057623f47e0826d11f6187c148430f831e242448b890b0a1e00e42a880070cd6038c5d5810301fa23e416c84c5068e09e43468dd7122618ac2598adb1bb90bfe9168279839233620e5c6c305cd00e62a88007090e00e440591f7000e27dc26186150a32181c183418f800e154496840b7839210a4215823a807347dc40586170cc615443238629000e19ac1d880b70d2614941f6832506960bfc6b8812701c603f426583070072175c052818f17da06c43298713139e257c6078345011a0634684877104f224bc164830f0b3e251c0e58c1d06dd0c3e16489cf12be02341a285d719b6) (ReplayFast.packedGroup 6 0x20d4436816c827317a42a781c90ade15b41e382008073236c46b88d911be09b488c401583920054252818d061e00e415d8fb1043a12ea072c1c904b608047c5823680730c3c331818d01ca326c00a803903921b3c365863d0272117c25082c50b62179e12d82388b6311bc235846908a6153c33584d9048230c434186890b5616c44888905122a16347d545b18bce1cd42d88685129916c628881b11cb602044a7895112ba12c418885b08e6b1a144ac45e78a2206c444c8897114a22542588311114216c627e86eb0b1a4c4435442c58ca613642d8890712a62724375824b058a1a1444d42c592fe254c19f81b1014e099c60291fd060a12c40078029061223042f382c512cd16c632984d908a61cd4389847904ce47f4182800f00520c243a8808d1296253c45884b1077616c42f3475191fa23e448888ab067e092c2dd81b5058a4752389c71311f2021444447358392398472c8e67074610545838e63129e11c41f44713811a020c44744a1831a0c3c0728c9b00721b2c31e81390d9e117c250821d196112862a782e709421c4623c857089430724315806908d611c411d83e90e221c4c39a84a10022327c44d85bb114112860e48d5f1aca12846b3473583922dcc4108e588e2707247ce8f9103de35aa388c1c9047623d4445892b124e246c2dd80831ccd18ae2a7857088bf0724236847308f611dc32983e908960b9c2b3845f1802357c6b28d671ad6128620a8cc088bf2f04456444b88f6001439a413980720c3c31e86cb0d9e06340728c9b002a12ec173800f027218ac389802f0052159c3a888f91206222448884b10896241c2dd83a3010a3b2a225c6eb049206dc2298007000a072433584690482241461886830d12245469584fd0b1a0c44354887310ea1c3c9218711016a117c250844a8ea3114c0d8851101d6252c4c2897b11261bac25880811ba21cac38787ef101a1d444bf8469048225f461884fd0d0626223a8c5bb0f211c4e0078453000a1dac19d871301d6252c4c28751006a25ec23784b112fe0eec91c80ae8ea311e4235889312fe02042dd87ec8e2723f43a888f88677001423d847700690c3e0c680e500721544389830f0eb6063425280e5193614fc00a81c9057612ec16682e30246003c0178029067603ac4bd88930de611b4610897e8de7153c2b6433b8676153c47e891312060b1c2b6845308da241c1d187d6861f063425280e50a7200e426c835b0de60bbc187476b923e03ac47a475b831a12947d8818d01ca00e42a887138d9e190c6b882d705991c0e0248b071f591bce2a881c90dc208e40b3864289b3027423780a4831b1544003818d09150cee25984b1135d063601c86890d06001c08181c906ae03f416c82b70c7a1b2c07184a501ca005433592cd17062cdc0c6833b09b2233447881b10a2223bc3748453094e1fec3da84fd1602238226cc5510a9e3434303433b800a12cc25888ef135e11e423883fb02e506360718c9b08a61364379851102560cec0c6876b0eda21b43fe84a7096627ac0b685fd0c0d1bce0d984531226245437484b30a021a74286890708d211b42378241120a2444444807b0b1a014c98744d9836623fc4ce89a10a221ba425985010d39129601c8007039218a425281030e0603f2252c62901ca326c00a80390aa2001c0e482bb259a4a2c2438689094a12ec25186f30e26136480888fd12f204ac46c4713854223f44bc88d902564002379d20306f64b02252c629094a012414f8fa28d9b153c234846d0b5512960e482bb11fa25e4252897f180e11bc4a58893013a1a160408e5a894b23f419d81c9094a396c0468684894b23f4288807b00d206444bd876d09620e8c3fe84a48d0b020c4a5889306b6175612e823681cb154400380e51bca17522edc551000e37922eac0070072154434240e5807203941d783c31f01039601c80e50bb6005425d800702061bcc2ea86f3007203942ed80150976001c081861f0d9a153c294856d0072039400a84bb000e040c7db8acd1706171c97246f38d9a005407284bb000e040c01c8551116e261c94584870d0612444c4849905222584627860117fe2052329c1c90ca51b3601c80070aa232ec342c695060d194e11c823b04ba027a2edc5510d9a39d432145d58c5e3ec2294c0072516137424844bb93e22f4445540e58072001c2a781c901ca198c16b82d901fa0aec366833d860e0b4626e857283e323e407388b081cb00e41ab8551000e072415a82b701fa1b340c440158072154400381c901ca040c07e835705b20adc36680150313379418340158072001c072810303920d5c07e82d9056e18f44ee86cb0c52062400a82cd03e247ea166c54f0ae611dc53141f186fa255c48580050a9e3dac133826113b6227404e893f160202044db85af00ea164402a8de6802b114c14b81c9043e08ec1c6823904ba01ec034809f1252090c44e89ab08220b442ea84bb002a2f140f841898072072400380e502060d5c07e82d9056e1b2c09c8957031218ac13bc5db0091062601c800701ca040c1ab81c901fa0b6415b86cb0272255c31e89dd01c6242c2a8854f0cd60cf44ca8189024e04ac47386f313be347c6868276831301241a2818912de0a2c194829106120cac47385fd05f2277c3d5816c83130d1437481b1059a0c2c17c87a90f4a1dc43d782210311)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdd410045058da227843168982870f0d54392436183920d642f340bd870e1b02037c01500de1b2c1b080bd0c7a4b346138a630a9e0e341b284f38a9e0284235856c85cb231445d82e5115d13ae5ec893889c300443d144a59256164448c40578266015c46944359da23afc1fa8de686cb11e42b64133826601441b24133910e015447040bd817a1a0c6944101912609b444a40c1848227244c2899b12e209b460740bd80de1b2c00a835d018204046138133086a02f40b94435800a10d403a8172886b072423480a1063b1f0411c4133802a2d04080c551029213ca060c55100de190c1b086cb002a00142a780c103d604cc18e810104321c44039410186c203040f5854f020211ac2b8436580ae226218dce09086906ce0e48e0f1c0e07bc69c4101800a19ac00a806f0d960d842a8864301820c7403c813319360fa425283b308f213ac080888711a6238c4788d7f00aa0c6c70c8417036504061f484eb000a01e402b858d07d213ac02b800500f219ac0808d7f1c320d942c9839317be325471a410187d213ac00280790cd6040444640579422015c44644a5802a0d84060831d08fa138405f84a489c3001c00a855100de190c331853f06ba14e409280b0863b07ac0d2c54f08e215c2099c1eb0cc60d7429f8539000a153c36685ab0b5a11c423a8a3f014200d428240c1834a1544037864306c21b2c00a8c9b000a153c3358691018211e4235847109c216ac03984eb026604062a785ab04320c7446988e31afe382402a8100863b153c2d5821914220c742c6c945139a35fc7048100863b153c2d5821903920c7403d823b184e049c1b2893d010a24c2275c54f0b5600140398219113226ec4da89c111c2306c2c78a111afe040670c84151c6903062a8869106c201bc3658c9b002a001433580c108d211bc36680730432040403d84eb113226ec4e088e11836163c5088e1a89d700140398219026613ac4698a9311e201540d944eb8432284418e875b12890c7610c8a11063a06cc4a0858d1c3506ce1278e090e5904ce10c88a1114a221c446858d1075040661384eb048103062a8806f0c86198c1b08629002a0d7429c854f0d5211d42d580c1047e04040718735125624a4492892712462344375850d026606cc5c747358392099c01482008183326c06080bf017a47ec10c82948d53005464d835d00de1b2c1b086a90e690eee25883ba8ea3234c46f8d7e8d5300142a781c9047208ec51f825b251216b414a4505847e0494080436180de1b2c00a835d08da11ec1288734852b24a448c892705ca248a128c1c904be08e2059c0a1047d01be00a835d0a7230a42d88751002a01bc03d84a480df01bc33180b313ca09441bd83830a72005461485b5052a250c10b82150b060b7e0238164852b01bc33180b313ca094400a8539185216d40b68b01137905b602a859102c902ce12881b700de198c69f801506ba14e461485b106f60e0c29f8453000e00141b0883d248649f405983ef02da01ec218847d052a12cc966928b17ba1a0c10b807502ee04cc406850d127a272402a9176852b0dec1c189db22ee011c02a8215127d05b6252801481670d84037837b07061544003854f016605b449d821705be16aa0b6c663160102ce41a886d107a49f4128801506ba14e461485b102da01bc1bd8c9b08a61544003854f0cd6080c127829508d211c42e98c0b00f602cc02380510a0a0b7c2d64505802a154435c8d7f11be05dc65584f3828e1a4214ac203000a153c4dd80750b5e1ae44e0858f06360a5435488e109e632ac4dc436184a2005429c8c2900de0d842da8c670cc62c044dd436184a201bc00a835d0a7230a42d8816d06f616d4282876b07de0dec1c187a506c216342c182170d7225123d2c37b0706153c4a089e317e6085a3b5c3ef000a153c101805500ea16bc35c875b9c12386a282c551000e07ca21ac9410b1a2512128c06f002a0d7429c8c290b6205b41bd83830b6a14fc229854f0cd622744508251111a085c10a8583086a16ac44c8683113e1414278875b107a17723adc663114634fc2298d85110a177e17182cc84a3198c45188a106f616d4229854f040609443ad88a50d72160c2d785df08d211c441985d31136225c3f78c0b00f61e423adc58f06362b7c41a886d0d4a180414888908b6311ec2d8475188da319439ac0a109491b3e44e888d1136225c172c3a31afd05b62a8800702da0b7e341848a831b263c238898c82db01bc3318539002a0d742a880070a9e189416a82df01634b346bd406f8a72005461485b506ba001c0e4866b056e17a42d882e50bfa4b346138d7b00f610c4162830502721abc3678c9b08a6153c0e484710ae20804007816d00de05cc1948323008e06343f680b113b627244d6872b0fde1e420c6c54f0b5a227444988a1114a226c44a8897111a22441d1858f04da444a0b6c18d0e6a228444388a51136225c37581b30a0205b428684b126211cd63f688ed13ce27244d6850102da1b9c3db46cf999e11f2342c5e90a9e15bc2b6825b08d63232172c5e90a7e153c33482e50ade04e4235825b0ba516c623784a1012a174a252d2cd184d12860e4846f0baa174a211c70f0fe6490c059842307ee0d821e7c3cf09e2493a22fc00f0fd90c3e21880a108f6174a162c431045a0304050418d93b622744ef8c6711ce) (q (ReplayFast.packedGroup 6 0x26c44e683a3029a05d60ba905286bf0d7c42888530ff621b425484a71a36149c28683170d4e273222ac291118a232445988bb1196230430083a3029a445a20fc54f1a490d3e007801700262474448826723f50cb632782d3160902c61ae84cb0c7a35ea03cc551000e0bec6f280fe8073001c5c1841f002a4b346ca8551029e06a41aa864716620d641b8868d00de0c1c25680d9000e00142238b0d09ba1264261828d0d72480c28280b109e600e42cf859d00f20d3c218832d20ba44b48908e2d221a08247a6432d865a0122218c97f129616f44c5432d839233a40b1832c869f07247c1901715f60d3a20fc015259a053c0d3806f060e001c626875716190d960db81b511090d3e4c3897f1316236449a897d0dd2144c22a841e865b37dc14e8e2c863b088c024431589de36c206ac13301aa22ca17dc1c91a45053e00a8551000e316206cd2cd01b20dec1b9806f002a4b540a78307023606a2172cc011116308c45640d98cc6153c966801506e6001c1bd92d5029e35ec16b80d90ae50a562a7857281b301bc29440d7800e03fc2a8864301b2035c46488b3118622dc30181330ff1035e14a898712c2260430180d71ee50a560e480e91f422edc62880d511ad036600380ff13ba260c4e8896f0c0603643fc42439f96314468d4211894a24920a7c5510a3a148c349413381b223944614071800a01c449988d7123a25c44ba889100a2163c0d9411d8c7e0aea05ec505023902c62e983af0aa2190c2828cdb09e501be00a80070a7202f4099806f06e60dec33182cd1ed602c2037c0bd08f6001423b8133006617b4121847308da01bc64d801523f60b940a7859f00ea05543608295062a015c69a414f817a17b423d800508ee04cc01991fb048611cc236806f193600542a8868d0d160d3c0a7821100e6015c0aa8295062a34d2172c0bd0bda11ec0028477026600cc8fd824308e611b41f4806f0a7e14e42a8800705ca1a3417d849b16190b9623d800508ee00cc239846d1936167c35c92a500ea0c241988155052a015c3a882cf062a209c303862112d904ce05e85ed048611ec2368539002a072418e81330d720dc42f482e4826702f423d846d00de04cc00a431d817a11b423d806f002a0c74099cc7502650c7618e80bd0bda090c23d847300de0054002859f0d5e0cb403a86c0865b11cc23d8a5900ae001403a846d07d2176464d855103920c141aa83590c8e175c050804d065a07ac2b3850521fa384471987851bd50cb629f833b02490c7633185de85cb08e40508690848717ac05e41338aa21a341a78132817b14e400a80070a9e07241b28663017a11e42b8873504ce080405f92cd155d055617288c0826715440e4868d0d16055466f92d501420df411c40bd802a01bc1b284310cc6326c29f84530aa2153c335813308d211c41968407063a14ec2d686170d5a1ac433486290c8e15c41aa8d7101ee0d841828c8f19b6028412185a90bce229c45080bd1135179e34188df0bce014471446839b8238c40548eca8bcf346c46f8051155516a62f3888c8a7715442d4868d0d160d3c0aa8ad0865b04cc238806f06ca198c002854f065a0c7403886830ae2154429d82610d1a0cbc182468386e22f3a18ec46900de14e400a86a9063a02846ec431d802a01bc354843103920d6418e432d826611c400a806f0862153c19683610ae10cb600a8c9b00de10c4099846908e20cb410c86cf0a7202842f380510ea21aa40bb83710355179e66d8947127e250449e89391262143c12b8bd9010a3d12196c62b06c2336c70e4133802a01bc1b284310cc614fc2a8866b0d06191c33486c5065a086436080571c3a326c10c8057026635fc22985e719b611ac70d859113d2276c45089ad137626145b088ed0dca143c0db84b11b0e13fc51d45918b2227142dc89508bcf072411d85e700f60fa470c8415113627244da8591261d04ce2a88647128e24fc4a089350c6238e42c985b70bce24f202bc13300ae24ea360c5510d5205dc35783230d190cb629c80050a9e01d4039832d0d52085c1ba826104b206ac2b8846b01411a0e1b28663002a00142a783551ae203dc34186c108d600cc368caf50ae11b162a78c6a8d830054037836508620d543418a3f0cc6072415b86290a72114c002854f0cd60fa466d80a103561aa403982190b561ab43588617060a090c875800500e6387436086d107ea1b148328f5522760a2444846d1938a26ec05ec51301791b161fa805320ca3d5489d828911ad1b06471889b00a626d2354c5510292051c349468386ca198c00a83551ae201bc21885390aa2001c2a781c90b5e1a0c1f486a90142064c11c837d23c21a3435c861516191aa600a83550a721a4696681aa8d0700541aa806f0862326c29c868304822e640d54683800a00541b2866306aa35c407b846b0066153c2d781c9056e01bc2a88193163615c4100837d1085179e0e485e68863153c0e485d10b9e10c41ac846b17a90d960378539002a0d942e885cf08624b34979436580de00542a8863f06ca163428290fd0d06336c1b08a628d0711ac37945e7813608ea2c9c947128216e4498458d83920d5497545058a0a1b144ee44f3a252421c8a58f6f04fe346a1b2c54f06ca1544037863f002a001c0028a63070e03fc7f585390a9e07242b6846b0b9e0d8427981ad06e6) (ReplayFast.packedGroup 6 0x6f2474c47b0141239e1f483eb0852224a472c01517e106fe0df8102842f085c28482188923033c0de405d89220172409c3950722204c86848e1860e130c586402184ce11d403080210195204e40983b107251fc604a92f28fab1f543f848d98d7a19fa46acf5d1eca1a5c7b048cf919e4302469c48b090a17d4351481390260e4a468c0970065204e3b384331025233e5a49000914b086445248cd86e60802083cfcf1b92041c7b448c9802a49e2413c889104e0fa42138892918700542d3439387220e4c86748bd948e179463e48b58af62da241ac7e7106922b617a8f40914b0a44199489f8dba3a4a449c4db060d22262008306910f0e4415e839a8d4f378c3538e7690fb362c07f487989820c1a43ac581104521ce000854d0f8a3fa242ed16908222172403c395100d21b602184170f69217610f8b4a90b7041407d485381a22e0a428c22316ba47744cf4843802a47b2152c337058e0a9241ec3b918a920ee000854d17ce2e8c3f088358f8e33da417c4b114091c8e17180290245078616b81e083730ff410581b9164903ce2aa8a308117101462440898726022439180f316b21d0c045870081130e4c41787d3075202340448aa4905f1c2c1b3808722d120b62a692aa904f30c4183482188760c1a3bbcc330eed0076773801c902b069c29083b0901b00f440645c1872a010c50345b384fe2ab4548458b976a464c14b81eb10ad16167a18a908abf20a42e0455b8af6016e0228b688003016c000858a80b7000402d90be82530a7c54440db872a15ec411405b8002016c867800101b60ebc1e2854d0abe001c55181290786038c08f855b0aae0a442d98a3d1b723d5c13f8107173a09c445a8a530f42161441145b3902a0ec400080db075e0f142a6855f000e2a8c09483c301c6047c2ab829101a20a0442c88210576292c0fc85b3142600446cc48218a9a00041d7855f000e2a8c09480db078a45fc10188150762034407185550006079c0f2835310b60ae41bd88cf1c2a000410590d2902b0ec400080db075e0f142a6855f000e2a8c09483c301c6047c1df85570522190c31f8357102a079451b84910906123486b82811b322af479948158aae000440a88211b723d5c08381ef14392086140800116a6216240ac001211d04a614b829d0542079c32190ac81b7155c14880d10002016c82f90671fce3c5c141881520720a748f5879b0f3e1d041d7873d1e2e038c1e183c51b02047c08388b501da04a406d48158002155c8338f17050603447f3805b20be0a44071854d000e1b0c3b38d81023e041c45a83b1075e104455181e703ca0a5c10f8e970dfa011473d875720c120361058d0290171c0439d852e900f010c38245c5905e171237dc6fb1d3516561f9887b073612341d985948ffb4b6414f81eb0c6619242ba40a38cb21ea4321835701451fe62908aae8a9313042a440f986aa03e23f7cdfb1c260bd471141e184b60784100425984b2097446747c18566040a3dbc51b1c890c562578314886f033c21b47b58726393a188c31110f10c9e1ca832682d305a473b453b848214ea1b5c68506d51eb62878c86841b033410647ab872a2c0a342c0e315f517fe24685fe82731a1409c46798afa19e23a5c45b16f51a0e1a486828c8b1d2c32247a98be22c6a3d3c3551ee91e962fd8f7e8f470d546d6476b84be27ea3adc0cd0f591d261a18d868e5b146455d4713819e018a221c44307591c462fc90588de703447e646ed8982103a027c04f19951a6e1c9869a8da319642f885570c460cac59946c5819a03f2360c21904c24a6a016c479005a311a35cc27f1d011ac611980a48d5f0d641a980fa8d5b26d4482808311311aa62a78c6080f3001403a891b1262254403c888e8d4b0a2c3134435863a41221fbce770d4a181c353893b086a0fdc1fe8ebc8d4f082c75046a59db63b4c5398e1c8d2306c40da88aa8bff1a444eb85ff12e51a4e37386e913d51a4630289d6862724c418989488d1b001401a833b094302fc250468b88da1bca2dec96b0b7a2522344c1ef0091101e20380748d07145c0c8464f8392026411d4607863a378a301c1c904b608041b982388bcf082c87945d59262223c02a89508b5311ec83f416982d209da2ceccdb1d45163e4a4896b011a23ea2b0c8fd12fe02344a5453b981e09dc4a94529912230140808c0e8a4f027c22288e88a0f17ac10b4383870604921afc35f0de502063898907113602044a944fd863a254a131c21904c616aa279c1c90ba9098e197826289df1854254c0d51e7512967038e27050238da204c891261e25c21e7c54f0dda349a0a7c14f04c218aa1afc6630da10d3e2a8854f0c460a420a7c0050066153c0e486f30cc63902032c29d053e0192099c4bf0a0e0f3a06cc24b04ae223a06ac13301aa235a03cc055145206ca037c1c906b208e201ccd950ac206a200ac039259a01bc0a7830701b200542a88007090e379426e849909860bbc17d80ff1af6365459883710d1a0fc435c403980de053c18384ad01b200542a880070cd600e407180790c522e0c94584871bca137424c84c3189a0a4431f8af1088e1a2422a834f13ba25cc5668175829a05d488b434f85220d3c4ef896f132a2cac188860110a621b435286a70b0613f420489b6869f0b4c148835f094a25941a78d1b02261d2425444a58c02))) (q (ReplayFast.packedGroup 6 0x8643f783ad119e023481181770d9e237c02884ea811b023410c80830ba624c4376841d0d4d023610c8083043e174c376841d0b761a9c4a0408380e200541498991011a0fa4041894d06de07042018401025a193a1b7c0150526264404683ed0106253400380050a3614742eb8a8d185634aa0e0c551000e0622096c20307620fa42018475080211c436780850d4d020e04683ed07d20054149899100e207248119069126e04b40038015052600148318d2b0aa2146c1ad84f31bca225429e888901061a9a096c015052626540038005011a0fb48318d2b022215440e089790c8e040c075861e811b0054149899100e215440038005011a34ac69484ed06de146c4ca89a5025a07044bc8647020603ac3188cbe825b34a400a84ed0a36001c1498005011a04b4695436b839223c4769408d8d5e34a2038c0150526001c0028071011a127420785350bae0dac4c88d2b151a1abc4cb90ff21d6135480346af802a14742764535800e072411d86af0a690dae046840f00e20dac2eb86ec881f001c61380fc86d7044400a8049081e0bd48788ea91ac60daa24ec08d000e05ec07e440fa00639c418e836b8836254a0e0c1c90476408c605849d0b9d04b64c8894d0bae2a34615408d80e200541498007000a103c0e08d51132234ac096899709da146c4ca89a501ce12d41b5894d011a396a1b5c1c90476186c2da87ad12f104b600380150526103c0028d2b132204b44a6808d1d5239c426a8e9e825b133c00a8293081e0724811861b12f204b40888007039227dc1b5412d825a480c46d461b8392186a3a8c31d200d13f608880151ef20bd47d941c18382396c03880150aa2001c0e4848b076213b4467851b09fa08ec8118c0b0b6a173c24e8751082e3ea23a8c007000a271c2d089cf118212d43d644fd8bae3eb420e84fc8383103c0388111002a072469484ed0a72146c0e0815502ce2dbc2eb81f10dda358c111872785ea39c2376c111002a401c17a90fe83e307c44ab461b82ce2dba207c551000e0aa424543e78a0a3ec20aacbd1053a12ec52b407187da0fa426d83e7081e222429e8173000a0c1c23a803304320eb423980150aa2001c0e48487155e05549928751091a03f458086630c2a186c03891fb2036323432c816701021b645e88cdb1ccd01c6002803302e60864172807101a637bc6ad8d57171a34ea1f3c551000e04d426e83ad002a0fb426d88ff03f2233c29f81110aa2001c00281c90522121c68d84c304da0f5415d81670c7e0d5c15a82d7006e329c172862087ab1f7c4bf41f989ba0eb400a8293131a26440fc8909074626520fcc551000e04d624c8486822300541498551000e24546948135043e07e413b83d507d2174c2eb84730a36309c18383e71bca23fc243849902210f5609a81f904ee34a448a80150aa2001c28c872d11ce121c6f2849911fe2abc14888b283f324542a8800707aa10ac6f28d29002a04d410f8727122a0f5421580070aa2121c24c82910b861cb4149800503f2234404b83fb02e61bb44c7898d1aa222544b18c0311b51bb66948015122a0f54215872d000a0fec0b980070aa2121c24c8291121a1fbc4b488d700a622420fccd29002a04d410f8727122a0f5421580070aa2121c24c8291098610f459086d9039203f415d8505121a07e47e043d5800e15446948015026a087c3938487122a1d5c14983e901420f9c3768475131a26444ca830707461264484426b800a07244348033119909161ba826b10d104d600a8293026a253469489150aa2001c12283d50a3202dc337cdf3060d0f5600a8293026a19bc4d2824513220f542b2899b0b9e16dc86343d5826a00541498991132a34a412283d5131a0e8c860466f9a5209141ea8015052604d44ca894d122a1544003851b15720fa44c884870dda130c4c688890a7a0e8c6bf864f843224da122c015052604d44a68d29122a1544003854f048a146c55c88450b920fa424386ed0ad9091600a8293026a26542a8863f0396432a09ac1351a5224541f484db07cd04d609a8d2911a600542a880070a9e146439684870c9e257c337895d048a130c30a83070d6611b4115424592ae04d42a8863f048a432a327cd29122a14640038551090e170c05b83071bca130c002854f0ada15cc2e586030c9e00ca340c95112aa0e5c4a745c388d621e209ac3911ffa005448a8d290a360f9c1f48ab9122e23e409a80070aa2121c81488cf039242342a784110d762e8c37c8831186a17642e385c3218d0f9e00a8d29000e15442439029119e40fc48a83e70dda2514444853d0d020e543f7821904162f624a2c0151a52001c2a884872052233c24c8291121a346a340c015111214f41ca87ef04321a024a1c95312ae0e8c4a7491786ba309c21e8bac90ef005443b4915872242fc4698ca11ffa2a7455a8822922326444e7866f139923ee1c893149167243447d896f1166039c7d1490d959e40fa088c291000e00144b18d2b132a3544073811092130a4400a8293119e05d44b149058bae14ea47fc551000e23f66f288f7955e03f2469c01521991c1e0e49226872b43145ca900487271c1c1c8c39507220e4c8684813889a3cbc46943eb832e0c1a1c9c81307d20fac1c984270ece224a1f5c81307d523ce11e830090430bd4139442b88562082478ce9f0446424a476c0cf0342) (q (ReplayFast.packedGroup 6 0x15440038083134a061c34a8f2c830f00541498083134a001c0028d2b00fa0144088894d014a027426c843d088a171c205887717961b744cd84ad132e25e41b983750496142c21280ab802a0a4c4bc894d068a01f42da805100f60444003800503221db43b7874d0f2e089c14c81d712421cd48fe8a011aa1020e0038015052601f402881c90d76020c05589790576061c05284d9088a0c1c4ca80fd0996072a0c3c0150526072404180ab12f22eac15d40ab802a0a4c31889948107001c00a8293000a34ac1a4851700fa16d4028807b022207248ec88810ee21a0c07182bb084a25e203ec0510222005414980070156020c03e8187016e07e44bc4187802a0a4c03e81870db226944ca8221039618c433182fb12f1088603e8015030e1b64041829313220144110819f21fa269454685b704a2266a110c07d002a061c36c8293010626440558fdb03520d6454641878aa2001c62c80150526020c0c3897900fa02ac088800703f3040c30f407d810601442a8807d030e191c29186d70ca602920c3c051016e0684073407d8c52005414980831322014403d8551000e001405a89a50c8e18fc05b835501ce03dc6a881870fe20e34128889500fa24820c3c0150526014404180b5134a26544c8850d00f625340508a8d068e476443f87f30f22263423c84c7060d02d600a86df108a27e2041c051002a15440038083016a2c843238ab90a3e2eb41ae84d90cdd02d600a8293132a020c4bc81a7134a18c40c380b500a232ec2158052834f147c36c4187802a0cd41a18bad134902d600a82930106267405a88b9132a25e431782c7096601440888007030e040c04d8097129a22540db904d00a609240d3842b12c607c62628b28834f1ba4140827b14a9061e00a8293010625e4055861f022102d600a829312f202ac0888007020a03fc30f408381560054149899500a2044400380050392020c04d809706aa039c4a68895175a03dc12489a51aa21b941a380b5056e1c9433182d5124200c44ce81cb12c60044210827b1b1102d600a8293132a0014003808301ce03dc6a884b500a2026c4a68355175a26942878097112a092429080ab00f615443148b2119de26342328013016a1cac3fd84a6810700540288551000e020c0968b210cc635c407e84cb028310ac2f9412d800e072491782ba810700541498995000e001469585110156014403d855103920cd41b8837306ae0d4c0c8894d09b234243b88881025a0aec07e8083091504b64d286e5132a14440d880150aa218a459091d90b72266c2b387a912420a3435a824712c60c5c40840ab802a0a4c02881110aa2001c0718049053a25e405580e70be602da073c1c9057615446ca83550c7e198c15a40b7814a0d4c32940ab81c6072400a82930222012414e8979057601442a88007090e02ac21584c3164102ae00385510916136c02883e911d611d40fc830680fb266c00885b70fd9014e05590ee80a302dc09680510282148421c805301ce01f47384053839201440968141087208ec29080b700a60054149808d0e0625320a0c05300a200541498551000e001455786911a52121c267872d0b86061c4ca8d2b131e02344c68511072211740298015052600140038d51096a02dc08880491cb63de463b80410e0a2f9c3cf87592342050427f869c830f01440038551090e170c0028015034e014c55780b70222072427e88cf14ba090414b861b057607c431484011a6e0ee40c38fe31ae603bc3de418780a622ac0248339002a01440968d290e5a02dc088807d05d60bd44738cf11d52130c11081871225100600a80b709fa044420082f502fa3aa2200c391009204447388fe3010e03bc085408d800e00140468d5086df118c589424197a212ec46241a7800e04b402885510a62109c2a3848681cf072411d80b700a613f4376831d03e102de0298051000e1fe407e408d932a039c695407d809201442088111002a0bd437684fd10a23aa2029c051000e01f42908c2725e6069c3d3910b00a60234120846d0ba1014e03e8c270aa2014429087a70c8e4bcc0298111009239c4805836f053e10a43a8894a80fb0e440298051002a04b405b80491ce240341b7846f0852109c80390010afa088c47c888f0a9601f464b436f810634a205bc12d00a2153c0e4823b016e172c21c83070992132c2b641c1853a040c27e4177905e2652096c01500a204ae2a880070be50236183844909920eba041c5190381014e0288111002a0a4c2a880071bca01c4183846d1a52133c27680b70852109c046899b129a014c04184351ced020e13f80831e760e442be85b91a39014e0288429016e11a42378015052622544c78963129a481446d8b5b00a6181c70e408d872201240888051082200542a782f50dda233c754831d008230d437c4083802a3d02038c551000e2e12028c111002a020c028808d00e22b5417a8d290d5e241c09588e3240a25ac13f8f4080e302340388015201a3f8c08882930aa2001c5bc80ef12d61e2c34a891081df09fc782408d8106005404688cf00a204440778e71082e400a077c01505ea43c420b8ea8811b2d8c038c01500a213b46944051810601c4088801507d2014407781c10806100410c87ef072a24f41058ad5142d01461f6807100a2136c0e0405187d2020c00a81c9080611cc23a840108e2) (ReplayFast.packedGroup 6 0x20c03e8051000e061c05b8653013e0dcc0a0819f8e6a03ec12084fc8283014405a807d02821bb20c3c051016a01f4376808306c2050604b80ab809201f408880150a9e04ac0f7856f0ae2131c18383c70119025e495892f0b6e249a041c07d00a2020c04b80a50ba602ac37680b519b504ae03e8111002a075a04bc0150aa2001c2f9807d002a025c04180510a9e10ac69484dd0e5a29740958681098615b2095c07d00a210f43768551000e16e42438051087a10ac00a85510932130c14882211642069c4bb4097810601f40288015012e04ac2158d2909ba1cb44d689bb14ba0e5c4e98499052208844b8412b802a04ac04bc08300fa014405285d3139202ac37680b51bd9020e03e8051002a1544058808302820c1c04b84fd030e02940cf81b50bae35e43d181cb099a01f400a83b1119e12641488d1b044301f4088801514fe075e56a8fe2839701440a080b109ba0c1a0dac07d030e014405080a5012e13f40588141060e020c2a8854f016a18fc1688007070e03fc08d873483530cac1a741918b7a25da0c3c05101620504041818700a2064421e801502550646028807d012e13f40588141060e020c00a8551000e2c846f284dd01fe06361c38294812f05040c68411012d06360248111053a038c03e8051014a00e46ca81a90dda0d5421840978092044414e80e300a202c40a08307002a154400380050916379426e84ed012e029407385a0812f01440718245010600542a8854f039210f459082bb0ae6090404b826a830f00542a881870b8e2c8436c4187860e01f42a88007039218fc6f280fd09fa0aec120414180a202ac03880a48157014403e811116ea068429185210dda13f40738186810701f402881110cc6020c37680ab0282068c0d085230a4235c427e8187884a10c20a0c051016203ae2a880070cdd02c623688e88157014400a8551000e029465d81408107159c0288007061e020c052843d088a2382041c051061e01f40888015000a2dd418384cb098e00dc04185d7012e0b94046cbfb1ae5020e00a800701620a1a03ec051002a0a4c2a8800700fa020c04681870da61b54075830f060e02ac4cd85c7014a02c46bc40ab802a0a4c0418551011a01f40c386d300a203ac18783070b0e264c2568979129a0cfc314807b0222001c00285d90496174c21e8877132e012414e81d71242063444a809704ce34ac285819101561db433182dd0e1a267425b8962831b0054149808d12f2044403e805101d617642e9843d0aa2020c0c386d3061e0c1c2c3887700920a744cb86eb132618a40db8467062a2652075c111002a0a4c046897900fa01441168083030e1b5436985511af2198c1828309031a17244cd86eb01d606d404a8895036e01ec2da81cb12420b0c384829b0091072e22f91fa831b0054149805101d6025444a808300fa061c3698551011a1b546bc800701620c1c0da85cd1322265428685c9133611642da807b0fe6108c3c8818c81d70054149807d030e17344c889950a1a020c3698551011a1b546bc89790b6a014403d8007000a34ac1a080eb03221dbc3f98791131a131c0348306830f023404185510c8d023600a8293030e02344ce418781060054149863d030e2692046c08d010601f400a82930aa2192431f81cb1572171c4a6824b1335072e041807d0aa2192431f86d5011a014400a82930392072c07382b5014a0b5c2e4892104aa266a0e5c01505262644041807d0aa2192431f86d3132a12cc04686290b6a014403d800701c607e44c681cb036a03f403484c9060d072e4a685d3048e15a449041b580fa014400a82930b9202544cd825711290236041862900fa16d400a8293000e00140e589a50c7a26544ce808d0f4635441108d9501c612cc041807d0da618a42da805100f60054149830f060e06d44c881f909ba26320fcc50d07461e443ff84aa836b06d46ca80e30dd2020c314807d0b6a014400a8293087a171c04b8877133622544cb846706de0c544c684c11325023600a82930106072c4d2863d133a2654259805100fa1b543698551000e02346b880fd03f20c3c0c441f9810618a403e85b500a2005414985cd0b92264404f899b0e6a11644908a230ca9023600380150526001469580830396269431e899d0dd22654314807d0b6a014403d8111057e0b6416a8d51011a258c0fc8345129a08862e685c91322266c22c8b1283f314440d881910eda34243a687af04fa1cca0e5c0830aa21aec31f818780fa014400a8293030e253411a80830c5216d403d8007000a198c6b8899501c6143c0e581a11a560d2444141cb8d7601f402880150aa2001c245848709da130c21583e9112611cc2e741878d7601f40288007043e0c3c2eb843d088a238404181778aa218fa041c07d00a200542a8800701060a1c0bb85d7087a17ca0bbc0830aa2001c1ac817701c631640d44177802a0a4c04180510136264404a889508b601ec003800502ee163417d83871aa2198c490899d04a613820bbc0150526020c028809b1322025414389a500fa16d403d800712f2061c4758177060e2b1c4c689950d924c043c84177802a0a4c0418287134a0d0c028809b1322025444a845b036e01f42e785b508ee11cc4c683e9131e1abc4cb84f102ed061e00a829301060a1c4d280510a3a06844ca83ed0c6212e2041c0150526)))) (q (q (ReplayFast.packedGroup 6 0x140cf846f006a11a4236854f00e6068c36685af065e35320d1c039000a11a4237807308da00c400a80070392086402b81a30d6e0dc4192815702ba064c3db90230ba2387470d86070b2616444ac41a38432068a0d4c0570347039c70d419f95ba01420c6c0390062001c0cb851902b105de234846d00a200542a786cd0c2a08aa09cc5ff033e25b2046c2d7083d014604680510a6e14fc0bb80390062154400383af02721d6c36280ff089e171c31f818c8273176c02841098ee6057a046c54f02ee15b2028c0390a9e05dc018808d032e0142046c1770272019c084808d060d04e60bb854f0272042402841a186ea0df41804139807200542a88007020609e431f8b210272102a0bbc03900621544003846b09ba102c183863f032e0bfc08440dd81ba05dc0cfc5ff13ae18044ea41778aa2153c3138f3d219209fc82540dd92de258c4b6894901ba25dc4ba85ff067213e41884039807211ac0bb8c10831f07bc6b6417789ba00e20aac391164502ae1208fb0807300e405582e30243176c09040bd8576087431f40ab8072176c08f80390bb6001401a846f060e04240338120812b141425c408d8cc61a2a01cc54f02aa00e40aa8551015605dc16b864305ba02f4003848b0062139c2438071075e11241838499012a0234663409580ce0dec0188007000a02520bbc155000e1544245803109ce01c405583af000a153c0e4841f006615b42378449088e23442e3863f057609041f34155817a02ac00a80050a9e198c2b3815108d211bc01991fb15ea0df40a0c5af00ea1adc064c0e71b3d02f6055800f017a198c2b3815123f62bd4234846f06fa00542a785af0d6e001403a80e702f2015c70d40bd8156003c2a880150a9e107c2b6837305ae2a1c32180bc81570504064854f015615cc33181511ae20d4c26c40ab8282072406480310a9e066405582b482830504237854f0ae605462a8800700e219ba0a0c0c9000a00dc2a782e50ae615c40bb846d006200542a8819903362a1c0a840c9800a00dc06482e50a9e18ac23681410ae605540bbc2411ac105562a88521047e054618386470cc202341488cc6828318ac23681c9075e154400382bb00fa0424183844f0b8e04ae6f9863e82231544323823f048103261d78031002a001c23780c906ea0df41808109089206b4273815e821300c400385190a42057a073c54f0b5e0c6c69740b782921222009c94f1162004c447408d8392199c0468d8e813306a4145409591a2054499c408d8392199c60f8d5e81072f840848bb680fb019c1a58d7080cf00541b9837b06010146183803988da15b2018c07d00ce13f402880830072026404d80150aa2001c2f9848708561314018828f0481019e04180510072026c208821f009201f400a800700ce0ecc08180fd052e13245df8441119d019e0338051010600e404c809b002a2ae42a88007020603f45d5863f09960c1c293838d0d51019e02880390106026c003854f088a040c1a9838d0ed615c201cc08300a200e407381a1013e097404a80b706a601f400a8067075a233c09580490526001c07e8bab05b21b4c39a830517f207bc0468c3f0f5202e435981731149039e041809506a6019c2a78d71051e02ae3318572812b012403e801500ce0eb44678111012a13f414e83d4812b00e402880070342040a033c0390256012403e8051022200541d9806703de023452e8095052e0a7427e81a1199a00ac04f40958092020c10f91690f121f140c7839c80cf00e40418051012a019c14781e103422e7a033c09500ce02ac0ff808c8157019c024811100fa0254041825b015600e466684fd053a087c0ec87890e360ecc02885690036029c65e4067825601f404a808304b602ac66684fd0092044414e821f03b21e1c8c686bf0f0222dc1d9801523f6003c10d856b119e29744c380670f3a316c259836881570b8c50a40958072012403e8111000e039c04a829703810256028803901ce027c053809501560ecc095804900fa001c48f814109fa3b8c046802b01f905062a881c901c60aec6b886d30cc618fa073c04900fa014408881a109fa039c14e891e815700e4041807d0dda194c1288523012d025649380390106012403e805100f604441b88373046a0d4c0d1835b0dda247c47a809704da0a7414f82990a2a24743b68565051a1c3449685fd0ca100c60028031011a1374172408d80fa044400a808c8073020c0288141046a01f40888015007202541838c75085a1b7446780ab0c7a15ac32c83d504da1562055c0150aa204e416b8d78812b00e40418051028208d4024807d022200540038095075a233c05585c90ace05dc39283d504da0a7468d84fd03e203fa055c0150a9e173c2b6865d0db9025600a8551098e15a41e485cf03c235e201cc54f0072198c166833c8073020c0288141046a08b403e8015000a153c1828155012a00e40cf83070bd232b4238850918fa08641ca80ab0421067e0418051046a001c2a781c9033e15cc32e84cb056e35ea0cfc551000e131c5638a6305f6172431f4155810601440a08235000e153c0e4809f030e0c1c0aa82b7056a197407e84c90ae5061e23c8cac82ab020c024807d0222061c32e84cb1756055427e41878a9e0b420a0c08300a2153c0a0825f04a201bc1b98353013e11ec1838cbb05a201f4003819e8283) (q (ReplayFast.packedGroup 6 0x12e01c8031002a066c04f80a5069a1504329851b167d00de00380370aa2122a01bc03109be03ac02880310a9e0724025808306aa00dc15a82d705aa02340cd8307012a02ac09c40958a9e15443128f3d015600c42a88007016e0352046c1c90576154411f863e806f020c14b804b00a200e401885510a9e065c0c983070762035c15580370c46133404c83b30272023479e80d502920fb40248f3d00720254825827f156e25ac6a48dc3082e372204ad117223e21b475a408d806e00c40258197060e0f2426640378096020c018819701ae0aac3148307095a00e407180510d26130401b82911a3e17f41e7800f17fa025419688c5118222ec465808d115102563498039139623bc4ee89af13d602362868501171d00de04180d70c5200c40258197060e12b401c83b103260d540288551000a153c3128455006e13cc056803305ca188406e40378072020c02583b100a2153c2a8862508aa00541aa8031032e035c31f86df060e12b40c980e3000a174c0468037012a1ecc1678c01022618843a7896b12922244387874a811b00e4041804b076201442a785510c4a115406b86290062065c18384ad0326038c1aa8127000a02347b58269001e00cc063804702e203740ba82cb11be044c069876102d5037601c8d1b12d625cc4b282d308ae1f5a06bc0310096065c18380830326014401c80150a9e0a1c1c382fb0a6a019c16a80dd015713042b94083800e03fc0258051006215442a78d290292147418380ab0c4a020c055804b1a52147418380310292014400a82870a9e154431280390762141406b84c108aa06740f080e913ba277c700896e8157012c694851d060e01441488499069d020e2c3813901aa3cf2025c051006200542a880070a9e012c0ac815f0a82019c1918d1f060218941a8834b0c8203ec05580390bae02940e4817704ee075c0ec829f0b1e10d418e8ce2809700c4362804b010604b42a8864300620054003820f0a36055c6bc837102f1020e0188551000e072403e82bb02ae18fc041817880972de401886c50aa2001c2a781c9009601f415d816702ae18fc0b883570a920c1416b8572812b0a4401c83b1123a2fe40ba404b96f200c436280390762154400382410c86012c0ab8067041e025428283071f963bfc7e08f95098209fc6858d1a80971544321824100a22de401886c500720ec400a854f02e204b428d85491af20dcc14586251f4e00e40e483d51a36313c0258bff19d1067601c83b1048504b62a88643048200c436283e681070d5c1bd82b480a301440ce8083025a0c1c00a86df09ba068c1f886b28347154400384dd1bca1264266412d8a46146c0d1408396f2072c0968031000e020c0cb912501fd020e0e580510a0a15443208fb1039601442828039076200543c585510c820724029830703fe13040f081f11a36020c855903d050242f2041c083053a44b4144905c83ff126418341f183923f2c857829d2231078601c83b112c20f547b1911904fe41ca0e5c12d033a014401885510392078416b81cb0c7e0aec0cb830709820a520f0c551039218fc15b41cb802a15442a7837b05aa189c35a412d833a072c0288031002a001c0ab83310d6a07841838551000e18fc09681030a0a067c05541e1833a01442a8863f025a141402941cb802a2aa20d1c031002a001c0ac815f06620c020cec051034606740e58307023a02520ecc67705ed047601880070a360d440af4095806215440e480950d8a04720ebc039014a25842188561031905de4af895b0c5a252a029c17700a502562a88643199a05dc1208094839700541b886b5093200541b886b506e601442a8854f0d49067600a83710d6a0dcc02880310aa2153c0ce830703960d54028835d0a0a00e40eb801506e21adc01885510c8206640d18375000a00cc063930300a5075e00a83710062067418380510d6a0dd41b981c9040215442a782950397130435241a3802a0dc435a80510062068c0ce819f060d068e00a83710d6a01440188007033e0c1c0d181c189be057a0d1c37303464b04003834b0205068e00a83710d6a15442a78cec833f15442a784c519d9063635c8e4c82ef00e4271803082a31054596405180a218545bc4071807200c40cd809e80a300c400a8551000e1ad4198832502ae057428e866e807300c400a8007039200e4028866300e205dc0cf818d02a2068c18381c1075e1d6c36280ff0d6a1acc227902305f618f453441a3839601c40bb8005033e01440a886170cc600542a781c908da11a423781a30b5e00cc02b86b30d6e18541be80d504020b9469941cb80e205dc002819f02a2063400a854f0b3e0cbc35a81c1060e11bc019835e8383014401c80070392196c3324151833e0634038817700a2198c01c8031000e05440e586cd0381072e0cf818d00e205dc0288663007200c400382190346070618386c501fe197417d41a3833e00142348b2e82a3054436681a282a3054402841a3833e0014236846908de01d40d4419f80e205dc01c80310aa2001c3628149091501c6028807119dd05de02884cb182200e40cf80510cc600c400a8551000e00140e4846d08d211bc01a81a302ee20e43608075196605e407383711c36015454789ff056e122c0a48102836b24d449b893b04da28b202ac891126601544b441778aa2001c0bb84868347) (ReplayFast.packedGroup 6 0x87c01b8c8d1d45004601b80350bd200e401b803508e60fa4018847b1a2a00a400284770066072411d801100560b9405785eb0bda085c03c40af863a3502015c011007200c401b803508f6345423983e908ee0eb40e4823b0a7600ac0148005006609a48fd82d705ba019c218819104da334c4c84011807200c401b803508f6345423983e908ee0eb40e4823b0a7600ac01480050066153c00a8551015e01d4008856704d247ec16b82dd0bd60dec0338e1d0d6e286c02a86251bd204040548c5e802300e40188037006a11ec68a81c9047611cc1f48029000a11dc01983ad05ca351c6e08dc70022105c44d40af806e00d423d8473000a02bc28485eb043102be01b803504ca141a041c011111500d601480350056020c055c039006e11d423c854f039215c42b682670cc6080405f80c30476336c04285a9012b005487980e70c2e20e427786b2810b00dc23a854f04c5020e01a802b005200dc2298039006200540e483651a2a08ec66d8083029e11c41df83c707d214ec04a8ea3010200440ca889b1116223c4538885114202bc1238513068e0b3c41991d523de0c24363830105da2252008c0390022254c48d8c9f1b82105c6e340118072021446089270022368204ac035007200c468a80370052072411d802b19b6020c0a783bf08e20fa429d83c7076615440028af5011a0f8413086c10ad60dec03382d70b06085406086410a52011c87e8165009205dc14f808512fd020e01c8035039200c468a823b0056336c0148083000a02540198da0812b00dc01c854f076611c41df83c707d216bc6e08db71a8e371c3e58dce811b00dc002837306ea3fac8fd402b806e14e400a86df06ba00aa041c1c9006a00e40188d150476336c7518039006a07240188d150476336c046800f03d600a401b8015000a025405583b11602198c100837d010602dc20384030d6e43fc87090eb082e244205bc095086a00542a780b70b5a185c35a861502f212a205bce1d0bce02a444640ab886a0724002854f00ea16bc70e86fb037243ca04ac1c9047600dc0028013111e11c405480751c39023601a81c9007200c468a823b005200dc29c8015000a153c04682e5009611c403a85af0d4e02040ca86df19b638742f380a9086a223a046c029006e32c401a8039006234540468195005502360e4823b006e14e401c80150dbe336c6d04035805200e401880070392173c2e9835b0056064c11b825b006a03fa025c8af111a004448c4035806e14e400a8cb9059900ae01486c5006100a601b8039000a012c0468117005211c42398475006a00ac2e785d306b60392015c037005211d40258039013e072411d808108e602aa014c04b011a025401c8037039200a4034802b013208ec04080ab8b3a012c01b8539002a001c36c86df0562040a04cc0390062005400380050392173c2e9902306b60c04087815700ea05e2014c039006e11f4014862a812b00e41f48037000a072419d847b013e17a42f5823b0d82020403a809480e300e41d681c906d63a746a080710df5023602580370a7e001c0df4071882a0ee44d4404b806e14fc0258383009603dc2a891110062064c07b804b03923d1c0ca8237002a0a1c0388049011a026487e80ab1a0e10d414f8da103de247a055c95f1a2e252a04cc039076200dc66d8431063a11dc239895f12a6255c4a183e9083618c48a3408d80720ec401b808d19b610c423983e9120a0a7c753408d9a8e3b947408eb303de0a7c48f404b80720ec4018819501ee064c01b85510a9e072408b804b0c8e014411b8071060a0234282844b078e336c2b881eb009202647658eb3053e0f5204cc039076202648378f5f1dc2445204cc03907aa250c14f8d06811b00e41d88037002a00140e490fd19b6176423b833b08f611cc0f583e90a1217ac2d1808d063a014c4a190ae811b086401c83e907623b3c1fb894280a7086418e87851afe24c2028c037018a00140fe87b8809700e401b8539002a1544002854f039235e436f844b0b62174c8118237021e096c346847100ea16bc0bc86b7035100de0188007006e023404c804b020604641f5404b809600dc2a8800700a208fc0c4853716ae02aa028c551013200dc10e86430a0a0144029830680a3154404c8037043a190c02881c9098a13240cf8b29027206740f090bd053a44b2055c031002a001c08e851b242d026601b85510392026405e8039013200dc0468031023203dc18384df0a49026601b82d9011a00c400381c906ae0ad408c80f7060e146c0af815901060e3a04ac6a707ee24c2046c0370062001c5bc84c5060e38140cb81be80e300e401880150392065c0ca889e809700dc018800700961324183819b00e200ac0df811e809700c40258037000e176c183819b038101f60418039069a01bc329404b8096019c09080368097012c01c8037006200542a8800703262d2c5d585410c7e146c0c4404b8106019c03d803700a200e40188127002a132c18385030096066c2b380a5069a150432985c9063e0c042da83090642023403e827901c618a404c86e7016e031c04a8965120626cc49180ab1271031e01c8031024e273c483896b124e02ac49e40b78062049c48589e112de24fc49480ab8362062c1a482c9049a495204cc039139a26c44ef8095896207e2046c037000e3312041c0150341))) (q (ReplayFast.packedGroup 6 0x285c2cb40b39fc602cc05880b58b024032059c29f1ff902c61c88ffd01de135a057c3f50dfe4b843c140ab86323de2029c63500a5025e7ff8fe31186232404b4013a016004c7f8409f8af6401204cc8730ef9004e8018fe3118623247fe900520120a7c009918d2461025e802900915323c1204ac1ef00f1023635087ce810b0f1461f4083839e080c07940818722079410f91b108a101f661f8df9030501e61c88a2080eb0e441fe837680e700149364071800a17e41c2855280df0e4415e8a3480d30e445c04067872207bc2c24057800a49c202ac39109ad014e8ba916b074e28ac0ee405187223e7a025d1bf10ce3b52024c3911d5a46ba01cc5f5019e40b4937403789262af201ac3910afa11440c28822806717e482b4031891a133c003402b83ca4bd424b402989322cd200ac0052475004e1c8857b103d00460028c88800f033c2424005802600dc0038471000a11d401980110a7e0732003c0290072005400385d30b9e0d6c00984a1006d00a601c8015002600dc1e3847c800f005401c83e9000e004c01480370a9e07241e3847d018602fc04285a91c3608ec5148950802b00e41f48007002600a401b800508f60cec2f485eb00921b044a880751452386a003c029006e011c00a800708f617a42f580490432175200ac013006e0f1c028800f08a600e42398475002a01ec050809f00de16d401887ed112e226c015889c8063004c01b83c7001e114c01c89ad1392276c015c7910faa0eea00ac03708e6004c0288039039200d40098037078e001423a803308e601440238029002214fc29c8039002a25642e98031066a0dc410a8d7512920c4c0258cdb00561b6404085ef0f61012e014888f036e0364009800f006e14e422980390fda475404082c10f4e252a018c039006e11cc2e984750052223c4ac8013001e004429c8015035a1b7c0408cdb0fd9001e0258047002600a401b80390a9e0724003895118fa00c406280bf006900c60238219007200c400a805710722704029809f028e05243394053983600a44a88011006e14e401c88710d5a1a9a025c047002600a400880370a7200e400a854f03920fbc1f4804b010a086423e85ab18fa0f0419780a10ba614ec10a837502ce06b436f894b0102336c7d6829d1d21012e2a783ef0b5e001c01c83e9134d00d611d8a49046d001e0238013002200dc29c8031002a001c2c1821901ce1adc41c832506e2015c0ab80bf0359004e01b80350bd2004a01ac0130b6a004401b853908a600e40188015000a153c0e485d30b9e3cb4314804b20360a3c12d803500f647ec1bd866300ce0b74580856d08f201a41b28053008e01d403986c10292160c02a80710bba059441b888515ee228a038cd3f006e114c01c88c71392279409989e280ab26ec0b2889880a700dc2a7856d08f200e458083e90c52114c00a821518fa1adc07389ff00a601544d381b5117e26ec44c89bd049e2c4a029c4a50811012e0098037030e00dc008853f023e004c02580530072174c00880370a7221c417284710131014e0e480390026173c2e9835b0096043c8118037002a00142a7862b08e20502025c0370072012c0d283e88097012c01c803700260b1400a85390ba6173c796835b000a153c02982e508e2125c2b78663060a142445e82190d66039c0d98057134e0ca4547896880a700dc3158471006e004c16280150a7200e42e985cf1e5a0d6c002854f092e15bc33183050a1222f410c86b30191012e01b8013058a01ec01c85d30b6a24ac44587ed111624ac01b854f05ca11c4492816d009601c42c182df18f9004e01b8539007200c400a80050a9e072400980530ae211e423883e900f208ec03e8845013e06640378a3f06fa01d42d786b701ce286c4d38e350366025a03cc039006e153c00980530ae211e416680350052004429c80151236028464f8da119b600ac36c8cb90102044469e4053802600d401b860300a611e404a40538052256400880370a7200e40188127002a023444780a1035a1b7c47c808119b634844af4013806a104c01480370072005400281c90bb211dc23d84730bd617b402483e90b46254c05080131b4227cc038807900ea24c40f580530d4d01c60028216809300dc23d80390062072411d82510332027a015c011007202cc66d4029805200dc10f8039014202fc1878539016a02c401a80aa8053087c01b8039191a00ac01a80491b42104c014843501061a240384083806a004401b85390072020c04a8081011a06b204ac0370a9e11ec133856d0cc647ea041c0370a9e15c423d82e480e3004401b8539007211e4238808107d206b40468082805300a4024c02b006a00e410f8037191a004429c8015063a396c0248cdb047e1b7c1ab824080930c740158039043e00dc646847708e60fa40384035802200dc29f812305ce177a015c039043e00dc6468005078e00d423d8473067617ac01983e903d61b04082807500560c741fb4035807200dc1e3821f191a004429f8539002a153c2b8856d006a11d439180ab01861b6465c8085022216a472d831d012900d62a78037078e15c40f5856d0072086c10f8c8d0a7200540028033020a00ac66d831d1d3a1b6436f865906e233cc0b48d1a805700e410f8037191a0044014808102f63eb40248039043e00dc6468277053a47240ee40298072) (q (ReplayFast.packedGroup 6 0x455c1078dd2869b27dc66484870a7e3cbc1d54329898618fa136c041029245ac461832504da3e945a992d284db01040a4916b0bf6085c5d9832904da367a1a4cd69041e3f521a3c5fb063243021a2c1ef26610cd603190dc864f106c4284325866a0c94193434382ee3f5c10b8fc6868305048c6829f01b648c419dcaef11c90c960208141231a17ec0938325082e027c2bd83410676015c46183290d7e43d21a0c141231a17ec464817714fe4b1487b4325864a01040a0918d06821afc36188c921c50d062fd804106520e4a192c041028246340c885fb024e0c6419d83251186232452692c522910b568a782d51ecd0cfe13f81c2867b3be416a8fd0866b0c9c13c8127066a0cec4648041028246347d486bf21d90cee2fd8057166e4c9435188fc866b0104198cf3705aa43ba196cc1721dd0c9e1938279008217ec8618417013e15ec195c17721890ca62bd81771f550c9e36190c0864b20d4867432182fa0ed218fc57b01a9035e0f580d6863b434454c8f36863715fc5d9431784160ff48bc8f36862b01140208b968627053c03581c486230e6c1cf83b3091a1332187d001061314c4803428d851a4aaa181c9bf0f690bfe82182fb8a62412217bc3b91fbd0bae00a8d7c85cf17ec3bc42e580022392171c0cf17050b7e20283fa85bb07bc998914085af365c0f78c7285ab09fc169c29f03850b462fd877917050b3627285fb059a2982167c1ef145e0ee47c742cd87de4b3c39442cb894609f2162c11911ed0b066cc90d5041e3a6a15fc03d0082378a15ec28101c90ad60068008852b0104024428f8d46120a146c6e106e20d444fe419589260652107c1ef041e4c6a145c281038509f615181a884f323940008b8284ef0ba40b4426d83de4b4a131c57f04c509ae15080b684d306847f6426784462d42132c3b9145e13443e440d387ea00fc0694219843228ba131c415013d098653f806884bf0a84081425d85020152114c24f201107d611481f484b70a040b2861084af110c53e8569232509562bd8bf484a702cc3cf40b584962b4a04cc0990436400c05a8fe304a33ff41258f0483e3105c055cb47099e27da04cc0ab01323ffa04fd293168d02667f19003013217e40bb809e815f15747a5409f813e04b441281210f8a17e480290010b2a02bc8048a9915a502662fc817700661d9c04c8a2715f21b0c64d901304fe35dc02e8bc7091a07c2127c1390efe04cc8c68804849709fc034424980860e4a0d7c281044d02ae7ff80ab012e3f8c10d81af201509162fa8216835f400c05a8249201a400480283d907e6047c3e887c5230e20a45d481af048a35cc7388b17200d0926801900d016a40041ec81ff023e1f443bf88291ffa0914803870720120a040e881eb00fa079a122c41516a228bc10f8b7d1ae5090e20a8e64815702ac805424183f63372058c999042d01ce2fa807281573f8c10d8097200602ac0588d55200d02c605a81390efe40348048ffd01020a043f440aba00617d405a80ab01620a847fe423f94ca047a11dc043042d08de83e83d8829715fc0a542278542070a110cd012591087643d83810c19086e0098ff0843345d408f42158fc20512101c0b310a902de13f80548027004c7ff40af819202ba04cc9990065004e1018099016e004a069c36715b1031e8c0812c816f400c7f180c7200217e4069811f025a048c8b59181104a1f8480283f30d562ea42468b37015e000405b8f79053a3ff2057c0af0429085e08e8834842b35cc00a8dfa818f17e406342118bf200cc00080f6841f02cc3c44203802608062aa800483ff0e4443a401d872200720fec3910ec907e61c8880c83e30e444054005800a4cd20f0c005203907661c88a4e83af001499641cd8722409a0bfc39102fd072e1c88d1c83930e4437b41c5800a2fba0e1c3911d2d01b6002806c827b0e4409e41c1872230320dcc3910ce106de1c88ef6836b0e442a241438722050a085c391021506ce1c8930c83630e440e241ad87222d52049c391012506a61c88b6c834b0e443c941a38722070a0d0c3910a55067e1c88ac2833b0e4452d419b8722340a0cac391159506461c8840c83170e441814189872231e20c3c391168906160028c8282ef00148f4416d87220ffa0b5c39108a105a61c8886282cf0014909416587220ef2013c005004d053e002923482930e4437c414787221bd20a2c39117cd05061c8870082730e4441141338722207a096c3911031048e1c88be282430e442a5411f87222e9208ec3911745044e1c886fc82230e440a24009800a0022081c391177104061c891aa81ef00142a940c78202401204cc0f700263f8c08188e51562400c7ff857b0bee4004002800120123ff414080af0132031c6fd410f872220ea04cc3b901323b52081c013000a169c2fb90051ffe04064cc902d13ed03de02b801281d720a460c40e9800a155c8f64065897e0192073c1eb194903961c88e8e81bb30fc94883f080a7212402940d9948e2fac53440138026402a06bc203187e2bb407940d587e606ba069c5810af640aa064c3b9064d02160f58084817b087c05e40b387221c12009c0130165031e91d8d72816702cc7f840c5872212f2060c21f03d602f653481830d76192431940b38166400a05bd001200a07741f981eb03de0e6c0d78d73076639c42b88cf90bb2) (ReplayFast.packedGroup 6 0xe1e0038387053e0e441c68e848723001c1c3829f049215ec2c0915c870f0e1c1e6864d07223a0c0d08e3e8723001c0998095231a1b0c9188d48871b3ba476f83af05021b0c1d98d4b1d86217c9148ed4870f001c124857b0b02456c84182810d862a246ea434384220d0a1c2c249070715ec2c0912687031d8c0ff4343800e0e0414e834287030f342d1824904da3a621bec095207d0de601f80431bc50dbe26488f686cb092c71d4361988a3ebc1278f8686bf0a840d4435d89aa0bcc17a87e3231a2194307426d80aa3a941408e7684b71604866421b8b0242720ddc5f501ed00c609091870f8a0ebc1d883b308220e7401883e4816317d40eb40838c5e06ec304405d88220bca003c0070106017410d825b217e17ec058425b80863a6210dc33500bb017446183cd0e260e847d5821b01323e940228713118608ee12a8faa843717ec068826d04763e9202ec8c3079a017410d8099208e0f2c820421b8bf603448238e770476410202ec05d079a4b342ad809880bb230c3b383cd259a026402e8045119229bc10d405d8066326c1cc805c8437089c12d91588107001c46185fb079a0d7410d8045212a423c0418e8886bb4bc42469095211e3a241f980430e5109661be825886b710dc1d84359808a312a163c001162101961638064851f17d482b4289879a0d6210ec2f510c20bca003c3cd000e033c1d88c9b1aaa204a03bc6970439001e0038e89000e427402183cd05120a3c04c84d50b0201da147c5f906b90a2600383cd05120a3c04c82f50f563e62147c0d1051d0cfe150833e851f010c7cc909b206a423c15081c3050242642fa81d706b50a26003908c84630a2424980e083d316042bf90ba800f0f340f48007013106fe2c081af89aa23620d5cc9b051d020e0cf89991069001e02281e901060ec420880071e1a413a003c3af07660ec436186451936033c3b3800704622e6c0d581be800f10441e68f2f000e12340d790ff21b615fc47d41af85e61f748c0839d217e43643f290d4810701140f4876707020de42fc85f506ae020c7538e991cb606bc7524083808a0d7c1b2836107e2060c1d981eb16fe201c1f7877d01050d7e1b7858106bd0e0681f8ad5209e39dc3d58f8686f30ddc82b428f963a3cbc147844c86ef00049a1436f808a0d7c26a807684430bd41104365808a0d841b290cd04b6440a1b2c04506ca067c3d5886f072907a66aa81e886cb3e8c12d8fae83d303440198365207e41248278e77209a106c82b85f5209605ac0ff821f0f4207a414b91eb1e250d961e683650ea63a641b5c24b1c850da61d88c9b10250d96021835f0b020d742fa8bb306c342fc12d90d686bf010c87f831b21b50d76068905686b7085c84a435999360ec4067881286af19a495092f686a3096c7f0434f854206b21a6c0b303990d262bf9048868f2cdc07f848d10390d1614b885a86870a8c86543419dc23cda112ca3304490cf62bf90d4866b230c8624327918643444cc90e880970b94025431794fe0152132cd8b0305016602c814680974b340254209807e0cc2097c3db07ae3052087c57f02a1012e0258279013209e486888c3008a22d4869404b821e09e404c804b008a17ec10b80e9025e011400a85fb042e230c19a8e1b07ea23943948aef0926477a097c1771b3d012e0878279013217ec1d0812f04122a740278cd51b3a0c5c0bb866d1e6e07bc132827f15660de42f1804b053a0fe427b848f16110c5e3988128841317ec0748d9c825f005478a81470e3e430c0978555041104be70c831721d1035e08e87c70336035c0fe410f80c609e404c8327219e2394022810f025d0cd619882171c350cc608e87e707ea34b49708728864f09e419a43259ac200546fa42dd8f8a1e3a16ac03b1c310b06021803b1c5d09b674e87131cb5083e66a92488413210c198409f84f2027c9668098820f3a644618107008622d486241bb901e04b2083c279218502b6056807c813f0b9404f40ed882a06ea074c11d0f8e4b443c7409f81da027c07480450166041c4618ebf0af60f62083c0450bf6085c46488c31c963b74472820902de386a076c0e9008a027c2fd80ed1d76391c755827f02160c6472f40ed81d2027c74e88c307963a82074c279013e3a7a072c21721ad036e0de8486813f036c19280e5082e01042fd83670166027c3e987e70f8e1df42bd817711ca2bbc07481ef03024cc47a940e9a10a027a072c0db064a01042fd827906ce052405987d30e2e45ac3be88c902ee23940728db51ea20d1458540e5859e35646e28a991b91036e19280410bf609e41368191028202cc8c6877d01da0394461831901b62324472834106a20d3c1a182170d7e450206dc5fb0632230c0748191008205248b580db020e085c7e383272279041e0208349064e455a06dcc1725b2036c0f78dce81cb01042fd88c902ee05340728db3042e36fa076c04101661df40a0918d0e8617ec1608319041e23241a8833d02fa0a7435f810701d9083e2fd820f01d303a41a6420f85ba372c10782d485bb05248b58629182e0b52160cf5b1b7a07bc99888c9228909b613c8335068e430402080b30efa230c19285fb04f209b416088c911ca0d441a782171eb20b746dd434f869e2bba1a8c5fb199211fc243434f9eda0d146e942c180820b0446180410bf6085c4728557069a))))) (q (q (q (ReplayFast.packedGroup 6 0x63618a8009000203440c68005202d06362be81a4828f433400480d1028e3fca042c0b5010a09541d0818d05fe39dc827857d206a00240d481a5163106e602082f502fd063605a808504aa06e400480cf04d23a440c68e6715161b0c6a34269819e0344134831904de2004101890e84df034413743199e56080c7fc4269a17640c41348fdc84df0e84187809380820bd40494269808205048c686bf00e645820dcc0b504aa002400080d1019e06e4754857d04d204e43d0826f0dde3954185c27f104109be2be8727036509a62be8e591cde0bd412f80051d2906e600480cf01a202d412a82690afa09bc0dc81a9034a3de20dcc57d019e03440dc8ef11eee09fc17a8273052b463409941b981a2000400281b884df09bc0d48aeb04063df2137cff504063c92134c0d100020014089418f8afa088c0e48155053e063a0dcc17300821a140e48ff082e715f45d94113a01a441484e829f052902de882909d1b4e0a7c0f78079036220ac3098e22816b095405a903f218e002400080b71d720ec49a184110bf217d475b8699006902de08980d11ffa010405b411381a2000488790191e9e067c3e39343075e17d41d98b71225d02de2be8bb3217d02d605b8e77016e3a8c05b80b504aa002406786ef02e639b205bc0b7016a0214004853313322bf41d884330ece209a05bc0b504aa044c00480b71002243c13f804105ea05941374113816a095400480b70afa092c58740b7819e03440008f8500824d0c2fa8350816b095405a80b71d0e39ec00480011c7e4d0c1d785f507663a0c1418b710223124c0dc40b7816a3a8c00480010226095405a8009016e15f406881110287092c72841118afa0a84125810305ea38f205bc0011d8a394c13f9343075e17d41d98809185a3baa05ac08504aa02dc05a82fb20820024000811313320344000857d02223fbc78082a1268617d41344111808205f417a814302fe04442678f1f2102058c3098e0a816b095404280b7016a0024000811301a20e84187822780820bd4059826f02fe09fc7b7420384fe010417a8202816b095404280b70012000408982270afa02d2113c04105ea02cc137817f14bd02de004904f01a2000405b90311ee2010413f82270226458a05bc00121b6266408980d1000202dc5bb9033205609fc11380692686120401d8613172502de0209105011f05048c69277072620ac3839102810b0954003808f001203440678099016e2ce48519123223a3abc18a8085224102de05b8f8d1cc629d45648fc4816f0c2c7468ed91cfa3b4c724829d0afa02da185c30b20ee40ec0d4907a861701040a4814122d6463418c82f501260c2c1394319a16a2d748a8431585460722185c27f1e4d073e5eb81390e16424c19690ea83530a740e441738afa092a0a3c57d028b067c09c408f800e411400482550002073c04781138bf24d0a047c0cf000e3ea40038e9f2186034404c8315019e205414981a9075e0ec464d83b30822069c2268f2f02e6140c54186e502fa43440cf8113028e02cc0a281491332134c3e3821f0eea1e7c8ed8741073a0794185808f095e07ac651923108c213d4548849514f5073e00480cf000e3ea40b38099000e0ebc1d88411208a3a7c1d9831921a2044c0598b7f043e1df41f781e503d600b442081ce8633010474f41a983521a3c1c941a98352430c185c2a121dd0b262fd85432685095613c825500110a26746804b1cf909b67c6804b1f3509560038326848f15ec86941d785ea0402063c2f509aa1d72009c0c70739001e009800703ae012c73b4225848e0ce418582c90449075e009804311ca001c02581d7116a29b20ebc0070026230c02188e50002012c2fd83cd259a02640cf8835208d06ae2c090da830f15fc2c090fe8093160488240398af6160484140138422004c74c8049002617d40eb8384802706ac0248e77000e00e42fa85fd030e004c735829f012a02f2009c139000e07541e6829d07261d8c04a8055007e004c13f80d11a7600546ef41ab809217d42fe8249030f15ec57780f6821715fc2c090888183160482740498092080412a40858bf206ac1d84049809235541444049800e02140248319079a02140248a75000e09247358e691cae0a0409480bd8d8634f2024c085000e012462b82491d6e39e415180950d86350a024c085000e0f3402480bd0b02324a05ec26d000d012614e80430092042c824828118c60e4a042c0c11f46030400380851cd639a472b8e6d053e0a042c08054810b095406080070086061c14f80bd0b023e5c7f0828102522a140428d6e817b04e408f80790e1621240f580bd22d1061e7ca8c5101ae3f1a060c255000e061c1a18eb71d7216040ff811f0e162124060434384aa061c00380430726160489888070f12213c060c2a324ae03049694187800e09541e681870d1e09b614e826c830f001c02188070f120a740c3916903d6087c61f818314d2291c1e18669087e0dcc36e43199f7a39747e18fc10836088c0b5425586320d0c00382551d723ac41d7813d07661f1442f8eaa84ab0e0c0218255052e3e8c06783af01fe1b0c1d98105024200c438d90510c9636a212ac04304aa3e24018905084ab010c12a86c3012a00c46d442559f7609547da431986860f341c385f9063200cc1d885a301a2104404c886b06ba04747ec886f1f91) (q (ReplayFast.packedGroup 6 0xadc1a9809c8063001c01b8d0f019e00cc01281cb030e297408090d8804b063c01281cb000e00dc1e681ff1a1e018c0188045013208363b3820c83ff001c01b8d0f019e063c0128015079a072c03181af0061009601b83cd004a001c3b3820d013201140e58d0f004f061c0184025806e0ebc1d880cf000e0024013802503ca026c07e41bd839600dc06780070bea49bc24387db09da064c0de418fa11e001c0e58d0f030e063a0f4c3590061073e2bf909683971c4c01bc211006d06fe877803f1c41039e1d980e6835f00fc706414b96ce050209bc03f1c29039e09c870b05464b4c073823e8217042c634406383d242c42be90b4806f00dc03190ca806f018c7d1803700c604dc0e790c304b6052c15186c306fa365a0a5c063044d04de11d908c80c735540314113948e3cb46ae406380c63ec40318137039e0a7487e90ef0afe044c12a81cb2201044e0a590fc80c7018c09b829f039e00dc15d8fad1f5215fc0ff82691f661af4089825504423eba089cfb305123de2031c137053e073c01b82bb00c609549668113259a09540c381ae80c70a7c0318269052606fc87590f120061af413741bf80c6061c04040639186012c0269045037e012c46180631332411a0dfc05b1ffd04de01b909b006e3e6415080370576097c6048137037e4262144c29304df0bd45c44269834e0ec209bd09704be427412a8ff1052604dc847425f91864254847899900c5094e060904484833f94876423b809640fa113c037211908860d08ef283ff012c7c341cb83423cfa0dfc1a11e41052e805814b21b1020602d8098806f001c12b8081218e02047d68081037e435436190fd21f6368415090491e7629fc01b41bf839e020486a90fd04aa43ac8038045037e088487f41bf99ca018c4cc90f283531ad42d6408183fe073c7d181ff039606a40df8f7904aa3ec47d98faf027202043bf81eb0d3e3e1a0ffc1cb044e073c11d8255219a432c86190c9010207fc0f5877f17a640fa11dc1cb044e08ec3b3855504aa0d5c12081cf037e094c0d7904d1b4a44041408aa10e7a291479f425581a20a3a129c1cf037e063a11dc1cb00e6073c0df81af21b2413487b90ef22020a043fa84931e7d089e0d480070eae02620e5c1cb0b6a0b242fd857f162a2b949a141cb859206a409087c501324bc42468769031d06a60e78227035206fc7d48fa31f623ecc17a86bd09aa072a113c1cf03523ea47d18fa5008a16d411d8ce506c1073e3ab80068393440c8f58f40835f0a8409c80550f4229fc78991eb2095052e022814a835306a40df81af209a432c0d8c24b1e7d06be0d881af21862a7418d903e835f06fc0e48ad5209e06bc82241c984be092c45641bf8b6a15fc5eb41b1824e297486d90bf037e43420d4c5fb06ee018a0c7d0411e66092c85f413785ea15f433586bd2592063c33f879f026e2a9a0cfc6bd14d5063e15086bd15e60a1c5c4416ba34a43620a3c03b1bf5050e01d8e0c82272f5c047407f85ea01fa05ecfd307c64552047c1390f4243b48f58f36810f15f4042c2f5018901fe12991a0800f35540038e99000e431c0428255000e000c0898003170643342be8139005b067c7fe4007805a3a8c016807f000e0bec83b407f805a0214001807f06d209bc7d6407f805a021403f808f0006021c04980bc8227139c6378c311a89023e016807f010a023c0018b8301c61c448b190b9044e40bc273935304d217d41d8915f08662a846d780b300d600ec71c408f810a00b403f808f0372000c05ec3b1084e10cc0a38308811f0214001807f005a021e5c190fe80ff00b400390ea805b00b473b802d010a000c03f8369011e1c44089829f010e15f404a826f0179044e1378e6a811f021c047826f1cb1023e2be826f06c9021e0018b8304de39b203fc02d010a000c03f8b83010e0a7404780b78afa3aa2047ca7700a9021e03f802d010a1c440018b83010e3a54776857d011d027e14086970b31023e3888142810f0a84043857d00aa040c14082f500060ebc1d89057193610cc2fa8879226639ca043c00317063aa203fc02d010a1c440038ed7054201fc1448ed90afa015413f8e4880ff001c3a9824b1c9100b6042808f005a027c1378f86805b000c04f8b83005a06a4827402d8006027c38880b7209a15f40718393206a1af45c18081075e0ec464d802d082210cc0d3816b10f2021c03f8485141a139c15440b79706413a04fc0072089023e0428003011e027c05b83690e22044c13781c9053e15f40908003031e00540da8df6822709bc7d940b7811e021404f81cf053a06c40ea87110352044c71184e7001602da0e7c08f010a027c0ea8711000e073a047c085011e095418a826f1f310c560428255011e09bc18a857d04963bca18ac08504aa09bc0018b83011e3eca137c00319360ebc1d8843306b6139c1b7889284ab02140018368811f02143888007011e424c84d82a104aa15f432f805484ab000c0c6cb832139051e2738d30811f02140a3818d04aa023a134c6f3268509562be800300d2415c2fa8a7e811f1c44882825501c6000c047803b1c46403427393530de201ac6d742558082023a0c6c085028e001c0c6857d0006093c82b85f521d9063600390f0828f000c03140b584963cda042c085218e021474c8085016a0954866857d028e063400481a51589) (ReplayFast.packedGroup 6 0xa5c1548f09055204ec8224153855204ec0038255063a43a209dc5fd00420a34010815902a60aac86280070246474409080d1219a430486590c71ffa1a5c35e8c970cf204ec33d42ab800e07dc068828102b204e43d082aa82a70ab48628021055a056409191d1219a432c86386970d7a19e433d84cf05d2054c7fe813b0725054e86590cd0042431c35e80072182054c0f9815d1f4620e42518bc2855b008400381f7050200840ac80688557092c7a088211e090aa603990ed00420aa4146c5fb09ca0fb421d828c8553001c01082a9219205641258f3c855300648384255803241aa128c5a3000e43740098d9c81f34114010c0f9004106c618582f525922c3a0acc82b02b103ae0d880d1000e09441258255161e3cd40758f3a851f088483b4289867a434201bc0371e6d03b607690c6850b00648294269846609a2057c0af19f909be1dc8303148109a60c991f4818f12343c7405d85ea09d4063879f02f6461c02e86b084cf079405a41a799ea43020a9c1a725c61b6a07cc233176a240421e80a502a62dd407c40218042335a12dc25b2185097e2be90cc83cb061c5eb409d814a02746a781e48297128c7329251029509567a0824b219908fe2af811e81e31d1c0784159967643ca04dc15901360fb2010c43d04660084624422f98e201a20f4c24b1e6906665be822f0ac607ec1e481e90ae6197415c402b83f62a5c1e3802a8137066404d82fc82bf15f48064021814200840f2415982be05641918285060108f60af838f02b108862da8210828b05147f14215819e27da054c0cf0151084600c81ff800e410a0fbc0192085023e0478b4a83e3033c00441b781a2005459b81930921067e02181b6827b034409e419789460d7a075c2f501d500761dc801c811b023492e418185560c12048c03b012104c62278197203d006600c82e700324124098904e82f310547874131819e3e1c81f80d11fc60bd4075904d0bf21de2075c4a3033d006600c9048803f1f4c3f387c70301006600f8018804705dc823401f970641142bf84150bf641040bb9047002610646be803f002a380a00cc0bd0032413c81f8f87208203ac81a8023208a105454d904d003e04c2011cf87004606cc17a8fe3027b139c4fb40eb81d640fa098c5f9208204566be80138772004a075d041004617e400983b3077235f42b181fb152e0a5c069cf130342412a009d2d10025008e7c3904d09460d3a00fc01501a6380a00cd04f017a40fc0119045003239dc021801f206a04c40f8904c803f411420a904f003e026403887e52099007e73b8043082a410400f81851c060854807401f808607da00cc023208a105405e9041003227dc267811f01da45d4022803f145e026470181851af900660759045082a40fc827904d0fca026400f814f207e413c82080191af903ae0758071209903ae8228415209e40fc3f280992082053c20a903f209e00646be80151c06071401f8e24803310541dc8caf145e00fc3e487cd0f9e380c38a8bbd231a2d4410f80188047413c81f80bd004639dc20e8115206a088c098904d13ee047c1c480ea8263305c098813c822b008c73b904f208202f420e8179024e010408a904d0d7a07dc00a8b7d1c06087c53885c483ef20f46be4179804639dc05e817903ee35f42b18b7d055a23ca0fbc41d03ed05e67f184e71cee10740ae81f71afa00545be823d02f107de10c90408047413c81f80bd2082008c81a81f31fc60bd41108b37091a1a6c009803d07720bac70141f383e607fa011c009209e40fc1088fe305ea08841598a67004607da110d04f017a088482642278bea04d2110d041072600f470180151afa3c4c03781692096133c661421189ce071667f81c506463784180420d89462f32042c3b90109045608a89f720c61f02011c02301fd07fe2738193203d07ce27381f283ef17e439041f386264d4a0f4c56305b62df40fd81f70ae615d405f855525e9075e20883ef1829072e14b8ba68033064c04e805f014e0ba400c834504e906f623a8ae71a2906de0f98b46815317e438c4091815202440a4418f807e380a09ec41d04cd04968278fe3036e04f208bc03d0281042e44488e6819715e482340bda09e15f482440298e5e27dc0148892811f4ba468a4087885622241f440859fbe0482031c73f0a5d016e42b8f40806f00fc6f74035807e34d2019c03f176500c61258dee804f04dc1c940258af64252003c0070eae00c40128027200500c63618037041a001a013c6c3004a009c8618007006e033c0198d0f004a06f40e580e3006241e48a79153010e02f2018c0310216075c83d403197ae0a7c080809505ea3732013c007006e033c01981cb0d8606f40128d0f0762104401391232146448482a911f223a2c7c01a4027837a00940e580071a1e009c85a80632076021485940278396001c01b8d0f004a2f5c1538767019e04945a6808e804b0f34018802503aa032c01380988063001c01b80cf0066072c687802503aa007c00a8031004e2e440f44027800e00dc0e58d0f006201140134031804a075401880cb00b5031e02280c68197001c01b80cf0066064c0a7875b174e0b6415b837506a60d2c052809d00be10bc065405b879a02640e580071a1e016c2c0857f227d00c685f8007006e033c019802503aa00c400fc193029e1d6c5d38117003e))) (q (ReplayFast.packedGroup 6 0x35cc00b8fff20120a0440487c7146a3c1204dc77901d1020600b80730101023610190da810329443cf877d14fe169202fc3d118a900ae20b82f2802f005c0ff402789ce330a00bc0072182001c74e802b000e005c640824921b9005e0038f35002e1c1c003802b21ce09fc6428068802f00ac003802700be005c20293532001005e873801719f6400200bd0e32002433c27380d10502005c174815d21be3cd40b084931486211c0704017802e124c79a4017850245f43ca879f11aa1a5c39e87c50b662dc406f80171b7d017e0158007169201040e090e280bb19f48be4027800e385c0398007004e00ec2b182970516438a013c0071c2e001c02e803b1b360594867802721be07348708ceb01ad0176003802b21cd016e0fd807d0ac500ae0158031800e4302015c1ff005600040038e9d01a2033c79a90011f4e010419f8cfd21c900ae0ff8b83000e3a7479a85c121b9009e1fe81a2802300e400882c7004e00e40088279218600c4015808d066900ae86390c30afe00fc02d4011807217e43bc8027007217e4038805f0056464c0108fa303d6096c861805d1c2600546cb8f31217e0ee46398ba121921c5c00884870f7e4ac4862405d8072009c01090c30bf200fc19890be805700e4013802b00ba315c2fc80811c25023601390c71c2642fc20a801507e630546cb405d804e00ac62b803f0072009c02d402b8056009c02e90c5007217e4709881b010342fc00a80131b2d00ae023802700ba4314004805f00723cc4015800c80bb00e4157805d218500ae1058583217e0ff45d7802b2191016e02d90c680bf009c81f405b882a02aa013c039004e0b1c01c80270062006413c805f0132016c0228031192e1df43cf8263204a3cea02dc039004e09e4018805b0031017e966802680b73cdc13f88c3009a01a2018c233015e464a013c0390bf21de4013823316fa00c401c805b0102160402f40818072016c013919303d62ed414b80210bf2434442c828121da0044128403180620054013919303d62ed414b80210072016c8788e23007e02cc3be879f164a072400890f8806300e402d8071004e3ecc8c981eb1b4e436c1dc808d1e81009e040805b007202740f280b5002a17e4013809b02a200c204ec08100b600e4157805d02b200ac130409b84123872040c0390102016c1e681e500bd020602d808104cd02363bb8a908103016c01c82af00ba056401c805f8bf2092c79980131aa501762fc89f709b6021c36f812a80b70064010805b00be034404c904f176a0a5c02e405f8072016c02f8015031e03042fc8e030662410202fc019007217e402f90410046006402d919303d60fcc6be83b917522c9c789405f807232747c3405b81f2006201cc03905ca001c02f90c101022c5c02d408180be00e42fd809b1b2e42fc064832a80bf00e402d88e5232607ac5da82970bf6026c1e6805f0132020442c8281008a17ec46480e515dd020602283930af6008a02fd2cd0071016e01c809b259a016c4618bba80b70f3404040398072001c860809b079a016c06880990072011404e405b8072001c860805b04662df402f919303d600e403990c9217e365c6398f3080bf00e481f405b81360f3401c825b0102016c01c809b00be432c8638fa3082a128c10691b3011902761e6825b0a59017e02d803903ea026c1538c3d038a0c14267805f007e432c8638e1302e209dc075405f838a133c01c80ed0135016e86680398072026c1e6800700be0344067809900b632048728f3504d63e9a02dc09d04662ed48c982fd052e07ac1aa86b10822087402d409d808a029404e879f03620c2c79f40a5a1fe44141218fb2813b011464b405f80be00e45da829701360f3411980d90b4601cc18b405f8136061c01c800703d2026c01c818702421f441258f3b082a3ccc0a88a2f1bde00546a940398072084411980d9176900e604d83cd000e00e406880cf0442026402f8233176a0bf414b83550d62104456a82750f3e461c179908b20ea31ec7cb405f803241ba01cc09b079a001c0fb8bb5052e017c04c8ad504ea1e8401c813880bf001c04d803903ee2ed414b8233250e2df40fa816704d2029404e823d00be104426782e910c20f7482383f32081026e09d88c30276026c861813b013603d45da8707052e464c0f590451e1243b207ac0070276026c133825481d7064c0ab409b9186054c075809b01ea001c01080cf01a2000486690c1218e42fc7fe8f31039a0bdc7ef81951b2e0ecc7098199143103d604d80eb02a6008414080cf01a2000400380f70902184c1f684111012093c3e98c71045e2a841b1873d1e7e436480580f51c4108be5718fac813703ac0a9809b045e008412f8007025a048439b90c1217e3ff417b8d97002a08c67098f3102c608c2117c15301d6026c1408021000e0a341178281004201a42be90d5200e20843cf873d05ee368400a8e1d01ea3cea146c2810042001c0348c710502436c80688090fa60a349818015082228bc6d3428da1b6388c0ca8f4081d70a34075800101ee17d486440eb851a054c010800101ee17d415480ea851b0a3405890c884bf097c863428d851a054a155d1050afa43f2146c09b004202c414682a9a20615f487d428d82721e84881900906163cf204dc1f309ce026a0a9c021042104ee154813b2186054c8c981eb176a) (q (ReplayFast.packedGroup 6 0x1af495d4157807a1a6a0a9ca470a3e29a20a3d02318da06a20a2cf1b06b2400a0a0c37905aa3a7a07bd0c30a62431a051c5f10145027607b809c827714fc0de411d835e424a07cc0cd03e503de02081468023004400b40398072005a075c0cf068d034e3c492988047008c73b40c3a586060a057c439030633bc61f407f85062082011c0072086008c13c80c3004702bc0659041004601fc2fc80f70de60512011c07f0bf2008c82240af840201fe82080d301964134069807f01d502ae24283c909860fc203fc019207e413c12980af0a9a17d40558d0500fe3f8c07c93528157179420280aa81130a7c251808881f30fbc07c40af815e413c082c04100fd034e06980ea81cf128c073815a81a740fc827904d053e04142fa80d2820b4104011904502ee411c0ce80af815e3f8a011c4170086106401140eb802e40d2070c84309ca1e9407080f481b3001c86740d5a1aa15f486d40ad80823ffa041c15f200d016e6208fa880930124877402b9e7215e47a0401f9f6615e47d5401d815a036200bc01700b640fa00bc05b1cee016c075801d002e00ac04c904101a24114021811d082e010c00c87e7003e0c7c6be8083208d00ae0c890450fce00ac827401d80b600749a983ef01a2139c661904101aa33ec07cd04b1c063c4c01d8d1281ab005c02d801d26a60fbc6378411208230546be401d802e016c075801d1fc617e407b8a510f3e2b541398c911529007602d90411fc6016c07580170082294456a879f04ea0a5c0f3856303d6035406780ff020a00746be40d595aa010406a8f9702fe422a06ac0d5209903ae00b805b01d6030e46185fb018503d6365882c81d70b4400b40d583723e1a05bc0b72089032e065904e81871de482280e5016f15ec823408da1a615e486d40819c3615e4711405b80b63a64040808d010602da046c08d00b6166c1b540b7811a016c034836a811b016c74c85fb02ee016c13c87bb119203e2034c0b71d45016e04080d50106023400b808101aa01a4061805b118604ec075405b99f603441d081670de6139c6378c2f0ebe330c80f902100b6113a061c0d50102020c046806901860352075c0f51765030e461825f02a62eca046d0bf00d30354040808300d2035400b808102c2023446181e5176502360ae8c9705120482034c08100d20354041c70702ee016e0fd856300b618ec0c1406981aa005c040808d074200ec06180831bde214c13f809100d1023600b808d02823cec075817314fe2d7c7a0414184fe03ae64b8610811b0354040808d007603aa061c00b19f64c0c309840509b6113c06183fa811b3ccc70a8cfb0c263ffc272808c81d7050439d90d51e6609fc075834d21b503ae2fd84e510a6120c61b8ffe81ab035400b808101d604ec862811d0fce04ae85f831f218503ae86290bf01d6002c67d912b02a6239464b80ed07b103ae09580d10ef2054c2fa8c9701d504ae0ab80ed0255055e3d2848d171a384a0a9c0411ff904ee020815718b9035600b808102a604ec0b080d5192e1df43cf880517660cec2d140d58276058464b811d0efa1e7c3f385a504fe2e1c06a8f3682c30104021803b013233ec70c413b82ba04ec1c9415d80820b040abccfb0131054e040801702a6010401d8157200a33ec70d41578082055c0058cfb002a44ac3bc88e50bea29e411441578076020c068885309ce388c661857904c1054e00b8c970efa1e7c2d2815180e629fa09dc24721a104ae1c9803b1c2503d662b80f481d71df407541119886430a07cc24f1d49027615f8e7081070afc0a3408181063a6407c80170102105c0218083013903e604190be8103005c04180811b2e42fc05a90c281eb44742be912281db43342bc90c481d7432486288dd1c25039620b819e81c3239430e85e0810701cc04140c18cb217d431186d10d6d02be37980f6813744142bc90f68123388c2be8e1c810702440418ea51d3e093c2c08ea911861eea048c0170136020405782810086049c1d08237100e066c0fe81c30b021e7c027824d058645f41868337259a0242057c0170136020420b804301a204746d1801f21ad026e0408083002e02bc6ce90d1013643c479b8281022228d204dc3a125e2026c24682dc81671fac51a40af810643b204dc66b0502049c3be879f03a607448be9231049a0cdc18682c305f2013c107409199e21a1a041c081002e020c42984e70136184c6a08e9b0b3602443e283d88137034415a4091877202bc1cd408389ce02cc14080910136184c05a88531b4e367c34b857918de04f42088da507b201543e880830751026e429809b016b0ee4637935308220fbc31b409b85020e840ea8da7009e34d45f4803b033607f40e18c97040a081c161879f22fa0bc43c640918166139c42980910c26436c04d90d281230a046cc8a0f012102ce27390d71b460fb40eb9352815f0fbc9a940918122385204dc579049d024601d8091038607f410f829703c502060408ffd0102026c74c409d907a365a04dc0170102365c04e90bf0bea010404d409d8102365c00b90bf21920ee442587c717610206040809d1ce102ae07985ab04261ad204ec081013a2d7c75480a50e0e166a052c1390f420c2c721409d802e02046a08ea505023a6c04e8ea910421e7c3e28a351c85027604e8de303f2230c750409d82de2392040c0730102) (ReplayFast.packedGroup 6 0x124c0564049880a4d4a012c00b001e013403e807b00a64b340128173001607bc06b8081091a2cdc1a080488103002c0038c81077207bc06b8731071501f6054803880a7008c1299045003e15fc81a8053209101ee429807b00fa035203dc04d019a002c298807b00d2008c040802718de139c09e841114fe1214094848d21ca280c86c40818a62424484780b5001501f60058007016a31c2026c04d10a6097c02683cd0b6a03dc00580b5217d01ee00d800b001e022c047406980a6005a026c04d0221017e0e79092809b096c026903f00964234029cc9d00710136083825a804b086c849401b804a017c298806900360524848401b80360134046401b8016017c01283b900f631241f782f707361e243df871704f2017c012843d00d2002c02980cb03de076c00d821f014e028203dc07b004a09e4076407b80f6009413c859a80f7002c0128073016a09e4034800b00a605bc53c8041057a032a034c05f0042009202fc02504f20562029d09d0af24252026c279004b0134012805f0f76095c0af402580a60094029909280bf01ec00b40598772017c52040538b46012c05b402f819e0b12015c11901ba00bc132400b80b2002c11d80590016007e0258279022a4112005c0590016001c64082530b4607942aa8073000a0904024825b050200ac06b829f150a016c87881eb019e060c03e81651b160dcc1bd82e101f60c045b282870cea2daa005c00700b2058c0058159038e31c42aa80050556007c04180d109ce31bc617802704be184c154802b045e03e4098402b853e128c35f80530f35007e0ac8555000a0aac0038c71024e007c11782cb00d2034c01e8091080a1b8a00fc1590aaa0014155825f0336024401e816305a609fc056400b80b20f3400381d50b6a01cc0bd800b0aaa051c0028113003a104400f802b0102369c6d28d97020a3502040c555000a17940cd84fb111203cc63e85ab03a20cbc51c402b80560204753910501263ec2040c0810396041474e408181023aa472d82f518f5020608283211f6500ae07b90cb022e3e8a00fc00b00b2075403981470aaa00140bd801d0b6a00ac00f8081061e402c7388f7901123ff2040c0d109ce02ac085402b801601640ea8073028e1554002811302c636946cb8da3053e0a0488480ae803f13ec085400b82f601cc0058059000e05240b8816f0b3605f453c813d26a603b404d83ef0112007c015819b1a2600ec040417d8b3601cc0b7816302fa02040ca802a82fb001c0a4816f0336007c528879f0d7e03b20bdc07302c6002c480843d027e139c0b88a7902de00ac0ca8081033616220b1c0bd004604fc0654149990a072a08bc4a304fa3a62056cf3b0afa3d02005c0d502e6016486d8d99011a410400580d1027a139c01390bf21b2240430990d705020584169400b9e663ffc08b800b01164c0c202819b07f63a6c2088fa5014e02b40be87450291045e8208fff1c2a045c8c6830b217d054e0678226828f04fc2f2855509b6054c3098146827f1554002890109b60672010c021002d016609f8279027e016400b8021000e0044638413f80b204fc003857f002e004482190e12182162c79a415f8022057a09fc05901fb001c00890dc80b3061c6c6818f0a62424402c8e8901fa000441f80d1000a42347f88197213503f607e90950af2063207ec5312122016474480fd07de4d4c7f88a510f3e05dc2fa85fb21324274846882105063c8207ec0fd1f320054298909100b23a240a18c970f3e155403980052132426c8469277004503f602c8e89211e066c0a1872909a612341d987a5166e0fc4039801d10f901668478c49120210f41f784e709ca136c7908ff1213a15e484a808b1c1a058c02c80cf01f901667f8803d11d6029c02c40fd9202139c7f8808b1c1a00f4790816309b6021c27284cf18920fbc08c80fd02f604fc3aa9181062219740ce418fa12615ec84a88c30435061e84790970aee42542bf90931812214c2728ff10c26383401e82cc8297035c0c38393079a01140c7814b0131061e8208d7d07720f4c4434103823e45ac0818055044a45a208ac5fb01ae061c02587792082082470180150229061e33580070395035e06b804b079a02dc46180d7879a168c0d58007030e16041e690e704a63d0413f80d7025e011401f8da70132052c71141d182a61b7453441cd85da09ec13941cba086012c87341c9861642720e2c0432125059e05c800b02ce005406781c5144a322a0e2c25904720dc450f414b81a2005205dc22d017504d60f783b9169d02fe2fa80be81b700542fa819301b502fe0f0819309be04d418380bf0a4d034e1518c9701a6052a0e1cb37042a23b4248819309d9068621e85888337033c00a406f8396066a032c0cf014501461418493025a0684028806f0e6e019406f41c1953a3ff20ded00b007a38820dcc6970af22a7c09641b18652126a0d7cad71c2906a610a8ea68277388c01e900c811f10f462489010276023a09bc13721a1030e0bb843d120232646ae821f0a363cb431c80c283472b741f88b8b0305067e7a085811e6d028e2fa80a30915067621e8112833745d48b5885d145d06661dc849e82ff139c48041738356434207bc0f7218105c66d385791b3d05be881857921e9059661f87f70305058670a803b1d35057e86f857b21b90576022904482b7)))) (q (q (ReplayFast.packedGroup 6 0x1c09c806321223e9c79a827f151600546cd4063827216d42fa80791e4209fc4648f990bea17f40038b4302ee42541f980151b1a03f45d480c10f8e12340314079808e01e414e80df9de6019c08040798006045c629807901be03b209cc5f51f463cc4846832b0267001c86083f3002a268c6cb404f8bea04cc09c804f1c2504e609c804f1c1904e60278def019e37d2099c007211e433c09b808c802f001c00b8bb52326004414b81eb034e410a098d0c3025f41147d4800721ba0044849829d022e3cda096c08d0026051402280151b39049e0039035021a410a068c00721be023484a40c5a6a6139c1f780c5091a0342085c281179103ce14f8116816f29c406540ab8766017c8b580af109a02b45de86bd053e1ff40d685d9074602aa02dc05b0eea082c1fe807503a6181405b407f853e01e2029d099015e463440b80531e523fdc03f90a480a7014c7818f2303b23c42029c0f300a6290c81b40f39fea01fc84f4001800203ca06dc00101b5042600082448147000405140bf800202fa081c0010211038600080e081bf000406f4029800200a2009c00100250406000832481ff000410b40fb80022cd2036c00100d903de0008de481eb0004992401580020052077c00101fd03a6000848681a3000424240b98002122204dc00101f500260008008809f0004074402f8a6e00ba001c007009d000600080ef01a240fc7fe804b219a000c1c090c28007001c00080ef207e3cc485f90c101a23ff40ea809b01c6000c05e804d00b63a6470983df1b2e068405c82df02cd03be00380ef03ee008c07a890109021de482140f581de0004003904302964112077c00101360a7408b80010096026c07781231e8103be000809b053a034402ac0ef00a9000600081ff002240d4000c00101ea004406ac00701aa3cd207ac0070205000684680d11fe2049c07b80072122026c000810b213a040407a410b82163c82093cf21000e424404d8127192e426c3cf82c70391049e19f8f2082470bd406141218022423a08fc9c300b5033e14e81168137033c04d410da08a052c81f409b8222047c09080111f460434091826d1fa62bfc068827f01360262091c11f008a2afa090c10d163201147c6411f802202347cc409b8136208208ec29f0149045e13f8054822b0a7c02a410d957e0434088c0071f4d04360868011107d04367d1827901221e847d9800105ea468408680051f2904361858b0e8217026c185410783220242082c2a10149040e00890c0820345d402f4027807e009a07ed091211a3e6484d8d8d0332423a07bc045212503d627283ed0822210c1b1909a81e702443d08b83213a0c2c81a40f18286325a012c4e90049002e0058738813f002c04f40ed8016040a019c00b00650146005805081d3002c10440e7801637c2072c00b01cd0176005805c810b002c04240df8016039206bc00b047d004e005801281ab002c1254075801601d2033c00b00cd0256005809481a7002c37f40cd801634b2065c00b07b10316005837e8187002c0d940bd8016069205bc00b031101560058054816b002c06240af801604ca056c00b024502ae00585be8153002c08040a780160862052c00b04b9026e00582948127124c1408a350f8e1f0c39f87a1102e14bc06f827304e2182c08682a48123002c09c40538926014a047c00b023a0e4a046c00b0d350226005831680f3002c03c408380160552040c00b03bd01f60058bb280d3002c124405f8016047a02dc00b02590166005812080a70a0c0dc40219d32002c0118021014a3aa2026c00b02ad012625182a101e1009e005852c8043005c1728020804b03d4002402180160e4c00d8b83167a3a3200dc04b0045003e1c9800b801e002c1e6801b000e230c640401f800e4242007c00b00b20044013400b800e007c13c800f0015007e07e800a801f00440108c708017009400f8007001e4244005800f04de423a013c00f211d0096007909304f2003c60480251fe2009c0a1817f1d11009e024801a804b003c00d803d19c2022c706401fa126003e00f80250096067c007804d004a012c00f8e431e6a02b4799800b004a0bdc3c4804b0186006a007c01f001e3bcc012804b0016007c7a08f3101262a2c7828a7f15a6009a026c0250096007c29880ac804b3c4c00fc0250442007c1a480bd04f241da00fc025009a094c00f903e809b008c110801b0016022c4808c4905fe380c1f79041148200f42738fe2804b009400581ef0096003c5598a911dfa0a743bd918d1f663ec402d830b027a3de2012c0072182009400581ef217e31cc86440258162006a007c00f00a60134012806921250096012800f00a6400c79b90d10016411402590f100be001c63f405fa08a012c87883df0f320c2c86140538b02001c02f805300f6016602c812f001501ee0e5909080b30164005405f801e006c461817280a701a4026c00f009a017c07e800f03ca15fc007802501c6002c04c80450512282c00385fb01d24382026c00f03aa013402980d718ad014e007828f00960792026c05f00960842007c04d00a6312400d80cf07d210e40058025001e068c47b40538016006c0078405001a07c2026c2e3004a006c00580d5000e31c41dc804d07de10141cd87c701062b04048404d85c6002c0038c71019e03541f484111406123424385f50552) (q (ReplayFast.packedGroup 6 0x1acc149829106660c1408d80ef052e00940158081005d0096001890109ce01cc00083cd009e014c05f401d800600740148291003a000c48084e70002038414985f900521cbc07d81b10daa224c2c386b309b610f4624800900da02ec030806b11d60ccc0c0401d804a0072015c031207e432479882d7217d00960018001036e018c0128015009e00ac84c909d003e40d484a8f211b1a02cc847402b809200047d1903f218642fc86281331e6100760018015003a070c59b88e505de186401c401d8bf201240e0802b217d000e00e8003217e01148618035010a365a01ac0150069011600e8003006a431c00090c507e6105460a80151b2d010e0028dfa8083000484a908f000a383201cc5f90cba03d201ac01d000600ce00090c5217e0014709401d803a001c8488033002200c2019c031000e410c03d90e10002437c0248b3700ae05b424690e3102e042a013c4e7119d004600390e50066410a002c00507fa02dc0238027099e00e4008805b0082139c01a4041821a424a01cc3fd01a500d60008097142e062c8064027800a009c02d809320890016002848d00e9001605b80cb230e01cc8048039008202e4864904b006a0012020c4cf09ce03348764039a2064bc4804402b8002431407f90c2800b004481a809f21322d0c0dd4001800200ac01880072122410c2aa8033000a4392019c00701e63cd2015c001003b001c01c807100890006008801d0002049c01180490006240404381530065007681f80019186000402a90cd003a431c2aa80af109a00ac7d1815b000a432a015c0551186007486390bf219a00ac8618179021e10547fe8e13014e06146cb402b80aa42fc05880af0e76432406280431ff9007602a800102ee17e486585f50a9a42fc02c87d101221c2c38e88c301ca3e8c0268ffd018a430c015801d1d320b3c5048d97076613ec06e402b80aa00040268ffd118605dc2fc90cb0a9a42fc0728fa30bea017c0c9804100de040c67f8d97069600ac04d404d80aa00040488367009a02f454e8e1301163a6202ac00100aa05dc2fa85f921ae047486c405582ee00d62fa8035053e03cc0528f3c806b17e42fa910100a23cfa000c011211a423c2aa8001118601643e280351b1a0ee4009839b0bea0fbc1b6403580b2015400a803501e23a2202ac01500c9013e003803900e20044022c04f2181010626f92cd0aaa00142f2811304561d6c5738119034500ce13c813f099e00cc07c804104f2001c14290cd006209e486490cb1ffa431c06581690e7a2974021c0851b2e0054118404189b6021c13c85f9166e03dc07782b10dbe06c2019c033006b09e409f402f800e00ba019c0f904f2001c001802f919e02443d0814d04e5006602580430276003a001c001003200bc0018033011a0124004804b00b2024402f87d10f4204d401b8da7006a367407c8d730616354a01ac049082a011401a83a51ae602ac0db8da4806f023400a8041006e015402880f3007e387c02b8e208083012400a804b01f20104021813a80ab023479b805101e643b402b81be8083012400a80f90081010e04887a1009a0c2c6f7404180b21cf40248f0500aa09fc079829701d606f2019c001003200bc02480030012017c09a8da1002a38740268033200e03e4875400380020064017808d0092000c7518043008200ec87590071c3a02140c28da0800701e4001804901c601f4111841d00b2024405680810106035c3e887a1177a0a7c14d829903da1bac57083a501ce0edc28784a710061f6468c8881039a1d2203ec0491d3e02146a08015013a390c27380f3035101e602483cd082a01f4021814110d606140538d40800300bc0089097003200040329093082a00540538d8c80cb424c0198e0c800301240328e8901f23fc40008f2080cb01946c68015028601f2032c41d014d00be008908f005e00646cc81ef00ca435c140811e80cb012c0f7804900ca01fc86c402f8022423c03c80490032004402586fb011e00bc52e816b0bf2019407a408f80f201240c28161011901e609080150092023409b80f9035d01260248011009d018e0148016809f07fc06a804980c601e414e804903fe001c027404980f2023403c804904f2018c04780a314ba030a051c29d09ce024c04ac1171e65023e02480c5011d024e01189010031023e03c804900c609e414e808f012a024c09d409584f2023c00a8094811f023c827409584f20a7408b8f41024602146b9409382460152047c1231fc501e60248063011e40d47068079012642540399099013e423a049c17700e617e484c81052135021e26d8086811f00546c68049003e021484740498092001c84880072086018c14e804f822e3cd2024c04f011e012400a8d8c811f023c027c04900c6013c086829d022e00546a9404f80c6024c097804f0219024e14e80890219012603181310126005c2fa8049053a052c0f78ab303ba1e243e280e9018e3cca024d08f212e0ee420a8a2f0f923c848c0804910be426c84a88c30145024e0318127012a42640828f210126423a04ac29d012a0432031c0631f5204440608d61010a3e92060c0631f523e1c7d2807d018a3de400a8cd0817f424c03cc2792139018e7d2811100223e641e681270066037a006c14f01b602fc0064017802e049c031908f217e3e940678f3280c704c400b8127009e) (ReplayFast.packedGroup 4 0x5c006808d0049003600c800d002e007c0258009000604ec0a28c4907de02443d0802b041600f40c590088057384c3f7917d1c3d0066012802b0012007400b8025003e0124046805f026e001403780371a690036012802b0092007c0048003001a00640218ffe8033005c0018025005601240068009003100ae0048032804b001c86780070012385c00f807300b6438a00fc0090002386c00390df009e434c05b9005003a43a401f80d0803b05fc0014017809e002400f804f0081002600b8025009e00248498015000242546c680c9211d005e027801f0013009400e8015000e005c2fe802b001205d408a90e48013005400e8025002e17f4015804f0012049c53f90d902523662004c017002a0094015805f00920024028804f024e04d46a9402b8002430c01890c51b2e032485f4017802e00bc01590be805f009400b810d01b100ae00b802b053e0252015c01d21b1005e00a8025002e00740018001000e00ac018802f001a026401a906b02ba04248364035800e012c5a480a921c900be7b09071229a3bf46e140178006012400b90c88057009400e80150006002401585f5001a04b404c402b8056043402f8089026a0a7c6ed402580062404397889309b610f42738c490012018447580a1046a087c0358001017601b400a827900e6))) (q (ReplayFast.packedGroup 3 0xc400390cf0092004459b848d0006001c009800b171a385c79a827f002e438c01486ab21b9005e0248011166e123410a84cf009e001c03d80130012003400d800b0d2e01dc02e802721b90046008800c8027000400390df001200047508001218a000400b801921a617d40248107001e004c802803b1b3e061470d4019800243d200bc00100d243a48628009001a006c000800b050202d408a8395027a43da006c00b009e000484a908f001a09e4039909d2132195c790400d809e423c0048e89000e424400090952126071461c400b80460026004801f001a380c0058279003a0492005c009001a380c0059044801b) (q (ReplayFast.packedGroup 2 0x502003c009001e005404e40058016012400680051aa603cc08b8da5052e17e459b858700ae03d2002c00d001607bc0a8811e8003002c00680090002008474c8e710092001435381851c86019c6a040058016004c0068003001202443bf8e9900920084738925f1a8206146f180051d35000e00480071d3a) (ReplayFast.packedGroup 1 0x488059000a000c00090bf018a00b2001c0010006004c05680590fc204ac002c001036a00240248005000e06140078e15018a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40484 : (runProg 6 (evenMask 217) (s40484,get4 s40484 0) p40484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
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
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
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
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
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
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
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
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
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
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h67 h69 h74 h82 h85 h89 h98 h105 h107 h110 h115 h116 h117
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s40484 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3722,(R (R Z7425 u21 21) u85 85),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R Z1036 u82 82),Z4761,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1953,(R Z6034 u74 74),Z1953,Z1953⟩,⟨Z2959,Z6945,Z2959,Z2959⟩⟩,⟨⟨Z308,Z3885,(R Z7559 u82 82),Z308⟩,⟨Z1316,Z5071,Z1316,Z1316⟩,⟨(R u105 Z2128 105),Z6282,(R u105 Z2128 105),(R u105 Z2128 105)⟩,⟨Z3132,(R Z7091 u82 82),Z3132,Z3132⟩⟩,⟨⟨(R (R Z563 u67 67) u107 107),Z4211,(R (R Z7685 u21 21) u85 85),(R (R Z563 u67 67) u107 107)⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z5262 u107 107),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2364 48),(R Z6538 u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3323,(R (R Z7188 u74 74) u82 82),Z3323,Z3323⟩⟩,⟨⟨Z737,Z4486,Z737,Z737⟩,⟨(R u96 Z1651 96),(R Z5641 u107 107),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u49 Z2698 49),(R (R Z6796 u82 82) u98 98),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3498,Z7303,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z179,Z3773,Z7458,Z179⟩,⟨Z1154,Z4872,Z1154,Z1154⟩,⟨Z1999,(R (R Z6121 u21 21) u85 85),Z1999,Z1999⟩,⟨Z2992,(R (R Z6980 u21 21) u85 85),Z2992,Z2992⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4034,(R Z7579 u89 89),(R (R Z349 u67 67) u69 69)⟩,⟨Z1376,Z5122,Z1376,Z1376⟩,⟨Z2207,(R Z6372 u82 82),Z2207,Z2207⟩,⟨Z3176,(R (R Z7113 u21 21) u85 85),Z3176,Z3176⟩⟩,⟨⟨(R Z614 u74 74),Z4270,(R Z7710 u89 89),(R Z614 u74 74)⟩,⟨(R u96 Z1547 96),Z5306,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2436 112),Z6624,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3375,(R (R (R Z7215 u21 21) u74 74) u85 85),Z3375,Z3375⟩⟩,⟨⟨Z768,Z4546,Z768,Z768⟩,⟨Z1765,Z5757,Z1765,Z1765⟩,⟨Z2776,(R (R Z6825 u21 21) u85 85),Z2776,Z2776⟩,⟨Z3561,Z7330,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3842,(R (R (R (R Z7502 u21 21) u82 82) u85 85) u98 98),(R u1 Z205 1)⟩,⟨(R Z1200 u85 85),Z4942,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2021,Z6160,Z2021,Z2021⟩,⟨(R Z3047 u115 115),(R Z7040 u74 74),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z389,Z4090,(R (R (R Z7634 u21 21) u85 85) u89 89),Z389⟩,⟨(R u32 Z1414 32),Z5152,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2279 112),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3232,(R Z7133 u98 98),Z3232,Z3232⟩⟩,⟨⟨(R Z643 u9 9),Z4354,(R Z7766 u98 98),(R Z643 u9 9)⟩,⟨(R u32 Z1578 32),Z5478,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2482 112),(R (R Z6736 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3424,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3424,Z3424⟩⟩,⟨⟨Z830,Z4614,Z830,Z830⟩,⟨Z1851,(R Z5858 u107 107),Z1851,Z1851⟩,⟨(R Z2810 u51 51),Z6852,(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3635,(R Z7351 u89 89),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z286,Z3868,(R (R Z7523 u82 82) u98 98),Z286⟩,⟨(R u96 Z1238 96),Z5027,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2045 48),(R Z6202 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u116 Z3092 116),Z7059,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4154,(R (R Z7656 u21 21) u85 85),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1452 96),Z5225,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2335,(R (R Z6480 u21 21) u85 85),Z2335,Z2335⟩,⟨Z3262,Z7166,Z3262,Z3262⟩⟩,⟨⟨Z671,Z4422,Z7850,Z671⟩,⟨(R u32 Z1628 32),Z5583,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u116 Z2669 116),(R (R Z6767 u21 21) u85 85),(R u116 Z2669 116),(R u116 Z2669 116)⟩,⟨Z3452,(R Z7262 u74 74),Z3452,Z3452⟩⟩,⟨⟨Z967,(R Z4690 u107 107),Z967,Z967⟩,⟨Z1894,(R Z5974 u82 82),Z1894,Z1894⟩,⟨(R Z2865 u52 52),Z6886,(R Z2865 u52 52),(R Z2865 u52 52)⟩,⟨Z3665,Z7396,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3756,(R (R Z7431 u21 21) u85 85),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z1113,Z4774,Z1113,Z1113⟩,⟨(R (R Z1971 u98 98) u110 110),(R Z6062 u98 98),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6956 u82 82),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z315,Z3982,(R Z7563 u82 82),Z315⟩,⟨Z1327,Z5083,Z1327,Z1327⟩,⟨(R u105 (R Z2134 u97 97) 105),Z6298,(R u105 (R Z2134 u97 97) 105),(R u105 (R Z2134 u97 97) 105)⟩,⟨Z3147,(R (R Z7095 u21 21) u85 85),Z3147,Z3147⟩⟩,⟨⟨Z568,Z4226,(R (R Z7693 u89 89) u98 98),Z568⟩,⟨Z1519,Z5266,Z1519,Z1519⟩,⟨(R u48 Z2404 48),(R Z6564 u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3327,(R Z7194 u74 74),Z3327,Z3327⟩⟩,⟨⟨Z745,Z4506,Z745,Z745⟩,⟨(R u96 Z1655 96),Z5662,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2743,(R Z6804 u82 82),Z2743,Z2743⟩,⟨Z3505,(R (R Z7309 u82 82) u89 89),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z184,Z3820,Z7480,Z184⟩,⟨Z1180,Z4910,Z1180,Z1180⟩,⟨Z2006,(R Z6125 u89 89),Z2006,Z2006⟩,⟨Z2999,(R Z6988 u89 89),Z2999,Z2999⟩⟩,⟨⟨Z354,Z4050,(R Z7585 u89 89),Z354⟩,⟨Z1395,(R Z5132 u107 107),Z1395,Z1395⟩,⟨(R Z2213 u41 41),(R Z6396 u82 82),(R Z2213 u41 41),(R Z2213 u41 41)⟩,⟨Z3182,(R (R Z7117 u21 21) u85 85),Z3182,Z3182⟩⟩,⟨⟨Z620,(R Z4290 u107 107),(R Z7728 u89 89),Z620⟩,⟨(R u96 Z1557 96),Z5386,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2458 48),Z6688,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3385,(R Z7222 u74 74),Z3385,Z3385⟩⟩,⟨⟨Z773,Z4558,Z773,Z773⟩,⟨(R (R Z1791 u3 3) u51 51),Z5794,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2780,(R (R Z6829 u89 89) u98 98),Z2780,Z2780⟩,⟨Z3595,(R (R Z7335 u21 21) u85 85),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z249,Z3852,(R (R (R Z7508 u21 21) u82 82) u85 85),Z249⟩,⟨(R u32 Z1209 32),Z4971,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2025,(R (R Z6178 u74 74) u82 82),Z2025,Z2025⟩,⟨Z3052,(R Z7045 u74 74),Z3052,Z3052⟩⟩,⟨⟨Z404,Z4110,(R (R (R Z7640 u21 21) u85 85) u89 89),Z404⟩,⟨(R u32 Z1424 32),Z5167,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2286 112),(R (R (R Z6456 u21 21) u85 85) u98 98),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3236,Z7140,Z3236,Z3236⟩⟩,⟨⟨Z648,Z4370,Z7789,Z648⟩,⟨(R u32 Z1582 32),Z5486,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 (R Z2487 u110 110) 112),Z6745,(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3432,(R (R Z7243 u74 74) u89 89),Z3432,Z3432⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4634,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u116 Z1864 116),Z5870,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2822,Z6860,Z2822,Z2822⟩,⟨Z3642,(R Z7361 u98 98),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z290,Z3872,(R (R Z7530 u82 82) u98 98),Z290⟩,⟨(R u96 Z1245 96),Z5058,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2058 112),(R Z6230 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3101,Z7065,Z3101,Z3101⟩⟩,⟨⟨Z522,Z4170,(R (R Z7662 u21 21) u85 85),Z522⟩,⟨Z1466,Z5237,Z1466,Z1466⟩,⟨(R u105 Z2340 105),(R (R Z6486 u21 21) u85 85),(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7170,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z680,Z4434,Z680,Z680⟩,⟨(R u32 Z1636 32),(R Z5592 u107 107),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u116 Z2673 116),Z6774,(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3460,(R Z7269 u74 74),Z3460,Z3460⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4718,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R Z5983 u21 21) u85 85),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u116 Z2872 116),Z6897,(R u116 Z2872 116),(R u116 Z2872 116)⟩,⟨Z3672,(R Z7403 u82 82),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3761,(R Z7435 u89 89),Z158⟩,⟨Z1137,Z4816,Z1137,Z1137⟩,⟨Z1977,Z6090,Z1977,Z1977⟩,⟨Z2979,Z6969,Z2979,Z2979⟩⟩,⟨⟨(R Z323 u3 3),Z3998,(R (R Z7569 u21 21) u85 85),(R Z323 u3 3)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5097,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2154,(R Z6310 u98 98),Z2154,Z2154⟩,⟨(R Z3156 u117 117),Z7103,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z588,Z4238,(R Z7697 u89 89),Z588⟩,⟨(R u32 Z1523 32),Z5280,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2408 48),Z6585,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3337,(R (R Z7202 u74 74) u82 82),Z3337,Z3337⟩⟩,⟨⟨Z749,Z4522,Z749,Z749⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5727,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2750,Z6809,Z2750,Z2750⟩,⟨Z3515,(R Z7316 u82 82),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3825,Z7485,(R Z188 u67 67)⟩,⟨Z1192,Z4919,Z1192,Z1192⟩,⟨Z2013,(R Z6132 u98 98),Z2013,Z2013⟩,⟨Z3018,Z7005,Z3018,Z3018⟩⟩,⟨⟨Z375,Z4066,Z7608,Z375⟩,⟨Z1405,Z5140,Z1405,Z1405⟩,⟨(R u48 Z2247 48),(R (R Z6402 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3193,(R Z7123 u89 89),Z3193,Z3193⟩⟩,⟨⟨Z627,Z4314,(R Z7732 u89 89),Z627⟩,⟨(R u96 Z1561 96),Z5427,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2466 48),Z6712,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3395,(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),Z3395,Z3395⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4582,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R (R Z1817 u67 67) u97 97) u107 107) u115 115),Z5812,(R (R (R (R Z1817 u67 67) u97 97) u107 107) u115 115),(R (R (R (R Z1817 u67 67) u97 97) u107 107) u115 115)⟩,⟨(R Z2784 u117 117),(R Z6837 u89 89),(R Z2784 u117 117),(R Z2784 u117 117)⟩,⟨Z3615,(R (R Z7341 u21 21) u85 85),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z261,Z3858,(R (R (R Z7512 u82 82) u89 89) u98 98),Z261⟩,⟨(R u32 Z1216 32),(R Z4985 u107 107),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2029,(R (R (R Z6186 u21 21) u74 74) u85 85),Z2029,Z2029⟩,⟨(R Z3074 u52 52),(R Z7051 u74 74),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z4126,(R (R (R Z7644 u21 21) u85 85) u98 98),(R u105 (R u65 Z450 65) 105)⟩,⟨(R u32 Z1431 32),Z5184,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2305,(R (R Z6461 u21 21) u85 85),Z2305,Z2305⟩,⟨Z3252,Z7147,Z3252,Z3252⟩⟩,⟨⟨Z656,Z4386,Z7814,Z656⟩,⟨(R u96 Z1602 96),Z5508,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2519 113),(R Z6751 u74 74),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3437,(R (R Z7249 u74 74) u98 98),Z3437,Z3437⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),(R Z4650 u107 107),(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1874,Z5879,Z1874,Z1874⟩,⟨(R (R Z2835 u115 115) u117 117),Z6875,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3649,Z7375,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3876,(R Z7536 u82 82),(R Z294 u69 69)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5063,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u112 Z2067 112),Z6244,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3114,(R (R Z7070 u21 21) u85 85),Z3114,Z3114⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4182,(R (R Z7666 u21 21) u85 85),(R (R Z536 u3 3) u9 9)⟩,⟨Z1479,Z5245,Z1479,Z1479⟩,⟨(R u48 Z2350 48),(R (R Z6491 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7175 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z705,Z4454,Z705,Z705⟩,⟨(R u96 Z1643 96),Z5623,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u116 (R Z2677 u115 115) 116),(R Z6779 u82 82),(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,⟨Z3465,(R Z7289 u74 74),Z3465,Z3465⟩⟩,⟨⟨(R Z1014 u52 52),Z4734,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1929,(R Z5992 u98 98),Z1929,Z1929⟩,⟨(R u113 Z2921 113),(R (R Z6906 u74 74) u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3683,(R (R Z7411 u21 21) u85 85),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3765,(R Z7443 u89 89),(R (R Z163 u2 2) u3 3)⟩,⟨(R (R Z1144 u82 82) u85 85),Z4860,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1992,Z6106,Z1992,Z1992⟩,⟨Z2986,(R (R Z6974 u21 21) u85 85),Z2986,Z2986⟩⟩,⟨⟨Z336,Z4014,(R (R Z7575 u21 21) u85 85),Z336⟩,⟨Z1362,Z5110,Z1362,Z1362⟩,⟨(R u105 Z2165 105),(R (R (R Z6356 u21 21) u82 82) u85 85),(R u105 Z2165 105),(R u105 Z2165 105)⟩,⟨Z3164,(R (R (R Z7107 u21 21) u85 85) u89 89),Z3164,Z3164⟩⟩,⟨⟨Z600,Z4254,(R Z7703 u89 89),Z600⟩,⟨(R u32 Z1533 32),(R Z5298 u107 107),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2429 112),Z6612,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3353,(R (R Z7206 u74 74) u82 82),Z3353,Z3353⟩⟩,⟨⟨Z764,Z4535,Z764,Z764⟩,⟨(R Z1734 u2 2),Z5744,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R Z2759 u50 50),(R (R (R Z6819 u21 21) u85 85) u98 98),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3553,(R (R Z7320 u21 21) u85 85),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3829,(R (R Z7491 u82 82) u98 98),(R Z192 u67 67)⟩,⟨(R Z1196 u85 85),Z4927,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2017,Z6154,Z2017,Z2017⟩,⟨Z3026,Z7032,Z3026,Z3026⟩⟩,⟨⟨Z380,Z4078,Z7628,Z380⟩,⟨(R Z1409 u89 89),Z5144,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2255 48),Z6414,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3210 u110 110),(R Z7127 u89 89),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z634,Z4330,(R Z7762 u98 98),Z634⟩,⟨(R u32 Z1574 32),Z5459,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2474 112),Z6726,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3413,(R (R (R Z7233 u21 21) u74 74) u85 85),Z3413,Z3413⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4602,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1822,Z5816,Z1822,Z1822⟩,⟨Z2796,(R Z6845 u98 98),Z2796,Z2796⟩,⟨Z3619,(R Z7345 u89 89),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3862,(R (R Z7518 u82 82) u89 89),(R Z269 u2 2)⟩,⟨(R u96 Z1229 96),Z5002,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2038 48),(R (R Z6192 u74 74) u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u116 Z3080 116),Z7055,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z478,Z4142,(R (R (R Z7650 u21 21) u85 85) u98 98),Z478⟩,⟨(R u96 Z1445 96),Z5197,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2319,(R (R Z6473 u21 21) u85 85),Z2319,Z2319⟩,⟨Z3258,Z7151,Z3258,Z3258⟩⟩,⟨⟨(R Z666 u69 69),Z4406,Z7846,(R Z666 u69 69)⟩,⟨(R u96 Z1606 96),Z5541,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2553 113),(R Z6756 u74 74),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3445,(R (R Z7255 u74 74) u98 98),Z3445,Z3445⟩⟩,⟨⟨(R Z958 u51 51),(R Z4674 u107 107),(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1886,Z5951,Z1886,Z1886⟩,⟨Z2840,Z6880,Z2840,Z2840⟩,⟨Z3658,Z7391,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3880,(R Z7544 u82 82),(R Z298 u69 69)⟩,⟨Z1309,(R Z5067 u107 107),Z1309,Z1309⟩,⟨(R u112 Z2074 112),(R (R Z6248 u21 21) u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3126 u57 57),(R (R Z7084 u82 82) u89 89),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z550,Z4198,(R (R Z7681 u21 21) u85 85),Z550⟩,⟨(R Z1490 u21 21),Z5258,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2360 48),(R Z6524 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3319,(R Z7180 u74 74),Z3319,Z3319⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4470,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u96 Z1647 96),Z5631,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u49 Z2686 49),Z6789,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3491,(R (R Z7295 u21 21) u85 85),Z3491,Z3491⟩⟩,⟨⟨(R u116 Z1024 116),Z4743,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1936,Z6020,Z1936,Z1936⟩,⟨(R u113 (R u105 Z2933 105) 113),(R Z6932 u82 82),(R u113 (R u105 Z2933 105) 113),(R u113 (R u105 Z2933 105) 113)⟩,⟨Z3715,Z7419,Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3724,(R (R Z7426 u21 21) u85 85),(R u65 Z21 65)⟩,⟨Z1095,Z4763,Z1095,Z1095⟩,⟨Z1954,(R (R Z6053 u21 21) u85 85),Z1954,Z1954⟩,⟨Z2962,(R (R (R Z6947 u21 21) u82 82) u85 85),Z2962,Z2962⟩⟩,⟨⟨Z309,Z3886,(R Z7560 u82 82),Z309⟩,⟨Z1317,Z5072,Z1317,Z1317⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u107 107),Z6284,(R (R u105 (R Z2130 u97 97) 105) u107 107),(R (R u105 (R Z2130 u97 97) 105) u107 107)⟩,⟨Z3134,(R Z7092 u82 82),Z3134,Z3134⟩⟩,⟨⟨(R (R Z564 u67 67) u107 107),Z4214,(R (R Z7686 u21 21) u85 85),(R (R Z564 u67 67) u107 107)⟩,⟨(R Z1516 u85 85),Z5263,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2401,(R Z6540 u98 98),Z2401,Z2401⟩,⟨Z3324,(R Z7189 u74 74),Z3324,Z3324⟩⟩,⟨⟨Z738,(R Z4490 u107 107),Z738,Z738⟩,⟨(R u96 Z1652 96),Z5649,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2734,(R Z6801 u82 82),Z2734,Z2734⟩,⟨Z3500,Z7305,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z181,Z3774,Z7463,Z181⟩,⟨Z1167,Z4874,Z1167,Z1167⟩,⟨Z2001,(R (R Z6122 u21 21) u85 85),Z2001,Z2001⟩,⟨Z2993,(R (R Z6981 u21 21) u85 85),Z2993,Z2993⟩⟩,⟨⟨(R Z351 u67 67),Z4038,(R Z7580 u89 89),(R Z351 u67 67)⟩,⟨Z1380,Z5123,Z1380,Z1380⟩,⟨Z2209,(R Z6384 u82 82),Z2209,Z2209⟩,⟨Z3179,(R (R Z7114 u21 21) u85 85),Z3179,Z3179⟩⟩,⟨⟨Z616,Z4274,(R Z7711 u89 89),Z616⟩,⟨(R u96 Z1548 96),Z5312,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2437 112),Z6628,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3378,(R (R Z7216 u74 74) u89 89),Z3378,Z3378⟩⟩,⟨⟨Z770,Z4547,Z770,Z770⟩,⟨Z1770,Z5759,Z1770,Z1770⟩,⟨Z2777,(R (R Z6826 u21 21) u85 85),Z2777,Z2777⟩,⟨Z3579,(R (R (R Z7332 u21 21) u85 85) u89 89),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3847,(R (R (R Z7503 u21 21) u82 82) u85 85),(R u1 Z207 1)⟩,⟨Z1201,Z4956,Z1201,Z1201⟩,⟨Z2022,Z6162,Z2022,Z2022⟩,⟨(R (R Z3049 u107 107) u115 115),(R (R (R Z7041 u21 21) u74 74) u85 85),(R (R Z3049 u107 107) u115 115),(R (R Z3049 u107 107) u115 115)⟩⟩,⟨⟨Z392,Z4094,(R (R (R Z7635 u21 21) u85 85) u89 89),Z392⟩,⟨(R u32 Z1418 32),(R Z5159 u107 107),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2280 112),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3233,(R Z7135 u98 98),Z3233,Z3233⟩⟩,⟨⟨(R Z644 u9 9),Z4358,(R Z7767 u98 98),(R Z644 u9 9)⟩,⟨(R u32 Z1579 32),Z5479,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2483 112),(R Z6737 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3427,(R (R (R Z7238 u74 74) u89 89) u98 98),Z3427,Z3427⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4615,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u116 Z1852 116),(R Z5862 u107 107),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2812 u51 51),Z6853,(R Z2812 u51 51),(R Z2812 u51 51)⟩,⟨Z3637,(R Z7352 u89 89),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z287,Z3869,(R (R Z7526 u82 82) u98 98),Z287⟩,⟨(R u96 Z1241 96),Z5052,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2047 48),(R Z6204 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u116 Z3093 116),Z7060,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z512,Z4158,(R (R Z7657 u21 21) u85 85),Z512⟩,⟨(R u96 Z1456 96),Z5230,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2336,(R (R Z6482 u21 21) u85 85),Z2336,Z2336⟩,⟨Z3264,Z7167,Z3264,Z3264⟩⟩,⟨⟨Z676,Z4426,Z7851,Z676⟩,⟨(R u32 Z1629 32),Z5586,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u116 Z2670 116),(R Z6768 u89 89),(R u116 Z2670 116),(R u116 Z2670 116)⟩,⟨Z3454,(R Z7263 u74 74),Z3454,Z3454⟩⟩,⟨⟨(R Z984 u115 115),Z4694,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1896,Z5978,Z1896,Z1896⟩,⟨(R Z2866 u52 52),(R (R Z6889 u21 21) u85 85),(R Z2866 u52 52),(R Z2866 u52 52)⟩,⟨Z3666,(R (R (R Z7399 u21 21) u82 82) u85 85),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3758,(R (R Z7432 u21 21) u85 85),(R u65 Z62 65)⟩,⟨Z1114,Z4779,Z1114,Z1114⟩,⟨(R (R Z1972 u98 98) u110 110),(R Z6064 u98 98),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6957 u82 82),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z316,Z3986,(R Z7566 u82 82),Z316⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5091,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R (R u105 (R Z2135 u97 97) 105) u107 107),(R (R Z6301 u21 21) u85 85),(R (R u105 (R Z2135 u97 97) 105) u107 107),(R (R u105 (R Z2135 u97 97) 105) u107 107)⟩,⟨(R Z3152 u117 117),(R Z7096 u89 89),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z569,(R Z4230 u107 107),(R (R Z7694 u89 89) u98 98),Z569⟩,⟨(R u32 Z1520 32),Z5267,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2405 48),(R Z6566 u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3328,(R Z7197 u74 74),Z3328,Z3328⟩⟩,⟨⟨Z746,Z4510,Z746,Z746⟩,⟨(R u96 Z1656 96),Z5678,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2744,(R Z6805 u82 82),Z2744,Z2744⟩,⟨Z3506,(R (R Z7310 u82 82) u98 98),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z185,Z3821,Z7482,Z185⟩,⟨Z1181,Z4911,Z1181,Z1181⟩,⟨Z2007,(R Z6126 u89 89),Z2007,Z2007⟩,⟨Z3005,(R Z6989 u89 89),Z3005,Z3005⟩⟩,⟨⟨Z366,Z4054,(R Z7586 u89 89),Z366⟩,⟨Z1396,Z5133,Z1396,Z1396⟩,⟨Z2214,(R Z6398 u82 82),Z2214,Z2214⟩,⟨Z3184,(R (R Z7118 u89 89) u98 98),Z3184,Z3184⟩⟩,⟨⟨Z621,Z4298,(R Z7729 u89 89),Z621⟩,⟨(R u96 Z1558 96),Z5388,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2461 48),Z6704,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3392,(R Z7223 u74 74),Z3392,Z3392⟩⟩,⟨⟨Z774,(R Z4566 u107 107),Z774,Z774⟩,⟨(R (R (R Z1812 u97 97) u107 107) u115 115),(R Z5803 u107 107),(R (R (R Z1812 u97 97) u107 107) u115 115),(R (R (R Z1812 u97 97) u107 107) u115 115)⟩,⟨(R Z2781 u117 117),(R Z6834 u89 89),(R Z2781 u117 117),(R Z2781 u117 117)⟩,⟨Z3596,(R (R Z7338 u21 21) u85 85),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z250,Z3854,(R (R (R Z7509 u21 21) u82 82) u85 85),Z250⟩,⟨(R u32 Z1210 32),Z4979,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2026,(R (R Z6180 u74 74) u82 82),Z2026,Z2026⟩,⟨Z3055,(R Z7048 u74 74),Z3055,Z3055⟩⟩,⟨⟨Z405,Z4114,(R (R (R Z7641 u21 21) u85 85) u89 89),Z405⟩,⟨(R u32 Z1425 32),Z5173,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2287 112),(R (R Z6457 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3248,Z7141,Z3248,Z3248⟩⟩,⟨⟨Z650,Z4374,Z7792,Z650⟩,⟨(R u96 Z1599 96),Z5501,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z6746,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3433,(R (R Z7245 u74 74) u89 89),Z3433,Z3433⟩⟩,⟨⟨Z894,Z4638,Z894,Z894⟩,⟨(R Z1866 u98 98),Z5871,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2823,Z6861,Z2823,Z2823⟩,⟨Z3644,Z7368,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z291,Z3873,(R Z7531 u82 82),Z291⟩,⟨(R u96 Z1247 96),Z5059,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2061 112),(R Z6232 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3105,Z7066,Z3105,Z3105⟩⟩,⟨⟨Z531,Z4171,(R (R Z7663 u21 21) u85 85),Z531⟩,⟨Z1472,Z5240,Z1472,Z1472⟩,⟨Z2341,(R (R Z6488 u21 21) u85 85),Z2341,Z2341⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7171,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z692,Z4438,Z692,Z692⟩,⟨(R u32 Z1638 32),Z5597,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u116 Z2674 116),Z6775,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3462,(R Z7284 u74 74),Z3462,Z3462⟩⟩,⟨⟨Z989,Z4722,Z989,Z989⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R Z5984 u21 21) u85 85),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u116 Z2878 116),Z6899,(R u116 Z2878 116),(R u116 Z2878 116)⟩,⟨Z3675,(R Z7406 u82 82),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3762,(R Z7439 u89 89),Z159⟩,⟨Z1141,Z4826,Z1141,Z1141⟩,⟨Z1978,Z6092,Z1978,Z1978⟩,⟨Z2983,(R (R (R Z6971 u21 21) u85 85) u89 89),Z2983,Z2983⟩⟩,⟨⟨(R Z326 u3 3),Z4002,(R (R Z7570 u21 21) u85 85),(R Z326 u3 3)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z5100,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2156,Z6334,Z2156,Z2156⟩,⟨(R Z3157 u117 117),Z7104,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z590,Z4242,(R Z7700 u89 89),Z590⟩,⟨(R u32 Z1530 32),Z5283,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2409 48),Z6586,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3339,(R (R (R (R Z7203 u21 21) u74 74) u82 82) u85 85),Z3339,Z3339⟩⟩,⟨⟨Z761,Z4526,Z761,Z761⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5733,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2754,Z6814,Z2754,Z2754⟩,⟨Z3528,(R Z7317 u82 82),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3826,Z7488,(R Z189 u67 67)⟩,⟨Z1193,Z4923,Z1193,Z1193⟩,⟨Z2014,Z6149,Z2014,Z2014⟩,⟨(R (R Z3021 u51 51) u57 57),Z7007,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z377,Z4070,Z7609,Z377⟩,⟨Z1406,Z5141,Z1406,Z1406⟩,⟨(R u48 Z2248 48),(R (R Z6404 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3205 u110 110),(R Z7124 u89 89),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z628,Z4318,(R Z7745 u98 98),Z628⟩,⟨Z1570,Z5429,Z1570,Z1570⟩,⟨(R u48 Z2468 48),(R Z6714 u74 74),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3397,(R (R (R (R Z7228 u21 21) u74 74) u85 85) u98 98),Z3397,Z3397⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4586,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1818,Z5813,Z1818,Z1818⟩,⟨(R Z2785 u117 117),(R Z6839 u98 98),(R Z2785 u117 117),(R Z2785 u117 117)⟩,⟨Z3616,(R (R Z7342 u21 21) u85 85),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z262,Z3859,(R (R Z7513 u82 82) u89 89),Z262⟩,⟨(R u32 Z1218 32),Z4987,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2030,(R (R (R Z6187 u21 21) u74 74) u85 85),Z2030,Z2030⟩,⟨Z3075,(R Z7052 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z471,Z4130,(R (R (R Z7647 u21 21) u85 85) u98 98),Z471⟩,⟨(R u32 Z1432 32),Z5185,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2311,(R (R Z6462 u21 21) u85 85),Z2311,Z2311⟩,⟨Z3254,Z7148,Z3254,Z3254⟩⟩,⟨⟨Z657,Z4390,Z7815,Z657⟩,⟨(R u96 Z1603 96),Z5511,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117),(R (R (R Z6752 u21 21) u74 74) u85 85),(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117)⟩,⟨Z3439,(R (R Z7252 u74 74) u98 98),Z3439,Z3439⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4658,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1875,Z5883,Z1875,Z1875⟩,⟨(R (R Z2836 u115 115) u117 117),Z6876,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,⟨Z3651,Z7376,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3877,(R Z7537 u82 82),(R Z295 u69 69)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5064,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u112 Z2070 112),(R (R Z6245 u21 21) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3115,Z7079,Z3115,Z3115⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4186,(R (R Z7678 u21 21) u85 85),(R (R Z538 u3 3) u9 9)⟩,⟨Z1482,Z5247,Z1482,Z1482⟩,⟨(R u48 Z2351 48),(R (R Z6492 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7176 u21 21) u74 74) u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4458,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u96 Z1644 96),Z5624,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u116 (R Z2678 u115 115) 116),(R (R Z6781 u21 21) u85 85),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,⟨Z3467,(R Z7290 u74 74),Z3467,Z3467⟩⟩,⟨⟨(R Z1015 u52 52),Z4737,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1930,Z5994,Z1930,Z1930⟩,⟨(R u113 Z2924 113),(R Z6914 u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3684,(R Z7412 u89 89),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3767,(R Z7448 u98 98),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R Z1146 u82 82) u85 85),Z4861,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1993,(R Z6114 u82 82),Z1993,Z1993⟩,⟨Z2988,(R (R Z6977 u21 21) u85 85),Z2988,Z2988⟩⟩,⟨⟨Z346,Z4018,(R (R Z7576 u21 21) u85 85),Z346⟩,⟨Z1371,Z5116,Z1371,Z1371⟩,⟨(R (R (R Z2188 u74 74) u98 98) u110 110),(R (R Z6360 u82 82) u89 89),(R (R (R Z2188 u74 74) u98 98) u110 110),(R (R (R Z2188 u74 74) u98 98) u110 110)⟩,⟨Z3166,(R (R (R Z7108 u21 21) u85 85) u98 98),Z3166,Z3166⟩⟩,⟨⟨Z601,Z4258,(R Z7707 u89 89),Z601⟩,⟨(R u32 Z1534 32),Z5303,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2430 112),Z6616,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3357,(R (R Z7210 u74 74) u82 82),Z3357,Z3357⟩⟩,⟨⟨Z765,Z4538,Z765,Z765⟩,⟨(R (R Z1735 u2 2) u50 50),Z5745,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨Z2771,(R (R Z6820 u21 21) u85 85),Z2771,Z2771⟩,⟨Z3555,Z7324,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3830,(R Z7493 u82 82),(R u1 Z195 1)⟩,⟨(R Z1197 u85 85),Z4929,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2018,Z6155,Z2018,Z2018⟩,⟨Z3029,(R Z7037 u74 74),Z3029,Z3029⟩⟩,⟨⟨Z382,Z4082,Z7629,Z382⟩,⟨(R Z1410 u89 89),Z5145,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u48 Z2259 48),Z6444,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3211,(R Z7128 u98 98),Z3211,Z3211⟩⟩,⟨⟨Z638,Z4334,(R Z7763 u98 98),Z638⟩,⟨(R u32 Z1575 32),Z5463,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2475 112),(R Z6731 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3417,(R (R (R Z7234 u21 21) u74 74) u85 85),Z3417,Z3417⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4606,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1843 u52 52),Z5833,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2797,(R Z6846 u98 98),Z2797,Z2797⟩,⟨Z3620,(R Z7348 u89 89),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3863,(R (R Z7519 u82 82) u89 89),(R Z270 u2 2)⟩,⟨(R u96 Z1232 96),Z5007,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2039 48),(R (R Z6194 u74 74) u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3081,(R (R Z7056 u21 21) u85 85),Z3081,Z3081⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4146,(R (R (R Z7651 u21 21) u85 85) u98 98),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1446 96),Z5203,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u105 Z2332 105),(R (R Z6474 u21 21) u85 85),(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3259,Z7163,Z3259,Z3259⟩⟩,⟨⟨(R Z668 u69 69),Z4410,Z7847,(R Z668 u69 69)⟩,⟨(R u96 Z1607 96),Z5543,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u116 Z2666 116),(R Z6759 u74 74),(R u116 Z2666 116),(R u116 Z2666 116)⟩,⟨Z3446,(R Z7257 u74 74),Z3446,Z3446⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R Z4678 u107 107),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1887,Z5954,Z1887,Z1887⟩,⟨Z2844,Z6881,Z2844,Z2844⟩,⟨Z3660,Z7393,Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z300,Z3881,(R Z7545 u82 82),Z300⟩,⟨Z1312,Z5068,Z1312,Z1312⟩,⟨(R u112 Z2076 112),(R Z6252 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3127 u57 57),(R (R Z7085 u82 82) u98 98),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R Z559 u67 67),Z4202,(R (R Z7682 u21 21) u85 85),(R Z559 u67 67)⟩,⟨Z1502,Z5259,Z1502,Z1502⟩,⟨(R u48 Z2361 48),(R Z6528 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3320,(R Z7184 u74 74),Z3320,Z3320⟩⟩,⟨⟨Z724,Z4474,Z724,Z724⟩,⟨(R u96 Z1648 96),(R Z5632 u107 107),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u49 Z2687 49),Z6790,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3493,(R Z7296 u89 89),Z3493,Z3493⟩⟩,⟨⟨(R u116 Z1025 116),Z4751,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1941,Z6022,Z1941,Z1941⟩,⟨(R u113 (R u105 Z2936 105) 113),(R (R Z6934 u21 21) u85 85),(R u113 (R u105 Z2936 105) 113),(R u113 (R u105 Z2936 105) 113)⟩,⟨Z3716,Z7421,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R (R Z7429 u21 21) u85 85),(R u65 Z22 65)⟩,⟨Z1107,Z4772,Z1107,Z1107⟩,⟨Z1960,(R (R Z6054 u21 21) u85 85),Z1960,Z1960⟩,⟨Z2965,(R (R Z6948 u82 82) u89 89),Z2965,Z2965⟩⟩,⟨⟨Z310,Z3974,(R Z7561 u82 82),Z310⟩,⟨Z1322,Z5077,Z1322,Z1322⟩,⟨(R (R u105 (R Z2131 u97 97) 105) u107 107),Z6288,(R (R u105 (R Z2131 u97 97) 105) u107 107),(R (R u105 (R Z2131 u97 97) 105) u107 107)⟩,⟨Z3135,(R Z7093 u82 82),Z3135,Z3135⟩⟩,⟨⟨Z565,Z4218,(R (R Z7687 u21 21) u85 85),Z565⟩,⟨(R (R Z1517 u85 85) u89 89),Z5264,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2402 48),(R Z6552 u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3325,(R (R (R Z7190 u21 21) u74 74) u85 85),Z3325,Z3325⟩⟩,⟨⟨Z739,Z4498,Z739,Z739⟩,⟨(R u96 Z1653 96),Z5652,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2738,(R Z6802 u82 82),Z2738,Z2738⟩,⟨Z3501,Z7306,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z182,Z3810,Z7465,Z182⟩,⟨(R Z1172 u21 21),Z4903,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2002,(R (R Z6123 u21 21) u85 85),Z2002,Z2002⟩,⟨Z2994,(R Z6984 u89 89),Z2994,Z2994⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4042,(R Z7583 u89 89),(R (R Z352 u67 67) u69 69)⟩,⟨Z1385,Z5127,Z1385,Z1385⟩,⟨(R Z2211 u41 41),(R Z6390 u82 82),(R Z2211 u41 41),(R Z2211 u41 41)⟩,⟨Z3180,(R (R Z7115 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨(R Z617 u74 74),Z4278,(R Z7724 u89 89),(R Z617 u74 74)⟩,⟨(R u96 Z1549 96),Z5342,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2453 u107 107),Z6680,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3380,(R (R Z7217 u74 74) u98 98),Z3380,Z3380⟩⟩,⟨⟨Z771,Z4550,Z771,Z771⟩,⟨(R (R Z1788 u3 3) u51 51),Z5788,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2778,(R (R Z6827 u21 21) u85 85),Z2778,Z2778⟩,⟨Z3589,(R (R (R Z7333 u21 21) u85 85) u98 98),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3848,(R (R (R Z7504 u21 21) u82 82) u85 85),(R u1 Z212 1)⟩,⟨(R u32 Z1203 32),Z4957,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2023,Z6166,Z2023,Z2023⟩,⟨(R (R Z3050 u107 107) u115 115),(R (R Z7042 u74 74) u89 89),(R (R Z3050 u107 107) u115 115),(R (R Z3050 u107 107) u115 115)⟩⟩,⟨⟨Z398,(R Z4098 u107 107),(R (R (R Z7638 u21 21) u85 85) u89 89),Z398⟩,⟨(R u32 Z1419 32),Z5160,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2281 112),(R (R (R Z6453 u21 21) u85 85) u98 98),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3234,(R Z7136 u98 98),Z3234,Z3234⟩⟩,⟨⟨Z645,Z4362,Z7773,Z645⟩,⟨(R u32 Z1580 32),Z5480,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2484 112),Z6743,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3428,(R (R Z7239 u74 74) u89 89),Z3428,Z3428⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4618,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u116 Z1854 116),Z5868,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2813 u51 51),Z6858,(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3639,(R Z7354 u98 98),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z288,Z3870,(R (R Z7527 u82 82) u98 98),Z288⟩,⟨(R u96 Z1242 96),Z5056,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2048 48),(R Z6216 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3094,Z7063,Z3094,Z3094⟩⟩,⟨⟨Z518,Z4162,(R (R Z7658 u21 21) u85 85),Z518⟩,⟨(R u96 Z1457 96),Z5235,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u105 Z2338 105),(R (R Z6484 u21 21) u85 85),(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7168,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z678,Z4430,Z678,Z678⟩,⟨(R u32 Z1632 32),Z5587,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u116 Z2671 116),Z6770,(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3455,(R Z7264 u74 74),Z3455,Z3455⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4710,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1897,(R (R Z5981 u21 21) u85 85),Z1897,Z1897⟩,⟨(R u116 Z2867 116),Z6893,(R u116 Z2867 116),(R u116 Z2867 116)⟩,⟨Z3668,(R (R Z7400 u82 82) u89 89),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z3759,(R (R Z7433 u21 21) u85 85),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨Z1115,Z4783,Z1115,Z1115⟩,⟨(R Z1974 u110 110),Z6066,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6959 u21 21) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z320,Z3990,(R (R (R Z7567 u21 21) u85 85) u89 89),Z320⟩,⟨(R (R Z1355 u82 82) u89 89),Z5093,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2136,(R (R Z6302 u21 21) u85 85),Z2136,Z2136⟩,⟨(R Z3153 u117 117),Z7099,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z580,Z4234,(R (R Z7695 u89 89) u98 98),Z580⟩,⟨(R u32 Z1521 32),Z5269,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2406 48),(R Z6568 u98 98),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3333,(R Z7199 u74 74),Z3333,Z3333⟩⟩,⟨⟨Z747,Z4514,Z747,Z747⟩,⟨(R u96 Z1657 96),Z5712,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2748,(R (R Z6806 u21 21) u85 85),Z2748,Z2748⟩,⟨Z3510,(R Z7312 u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z186,Z3823,Z7483,Z186⟩,⟨Z1184,Z4912,Z1184,Z1184⟩,⟨Z2009,(R Z6127 u89 89),Z2009,Z2009⟩,⟨Z3006,(R Z6990 u89 89),Z3006,Z3006⟩⟩,⟨⟨Z372,Z4058,(R Z7595 u98 98),Z372⟩,⟨Z1403,Z5138,Z1403,Z1403⟩,⟨Z2242,(R Z6400 u82 82),Z2242,Z2242⟩,⟨Z3189,(R Z7119 u89 89),Z3189,Z3189⟩⟩,⟨⟨Z622,Z4302,(R Z7730 u89 89),Z622⟩,⟨(R u96 Z1559 96),Z5417,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2462 48),Z6708,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3393,(R Z7224 u74 74),Z3393,Z3393⟩⟩,⟨⟨Z775,Z4574,Z775,Z775⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z5805 u107 107),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R Z2782 u117 117),(R Z6835 u89 89),(R Z2782 u117 117),(R Z2782 u117 117)⟩,⟨Z3613,(R (R Z7339 u21 21) u85 85),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z256,Z3855,(R (R (R Z7510 u21 21) u82 82) u85 85),Z256⟩,⟨(R u32 Z1212 32),Z4981,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2027,(R Z6182 u74 74),Z2027,Z2027⟩,⟨Z3056,(R Z7049 u74 74),Z3056,Z3056⟩⟩,⟨⟨(R u65 Z443 65),Z4122,(R (R (R Z7642 u21 21) u85 85) u89 89),(R u65 Z443 65)⟩,⟨(R u32 Z1426 32),(R Z5178 u107 107),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2292 u107 107),(R (R Z6458 u21 21) u85 85),(R Z2292 u107 107),(R Z2292 u107 107)⟩,⟨Z3249,Z7142,Z3249,Z3249⟩⟩,⟨⟨Z651,Z4378,Z7794,Z651⟩,⟨(R u96 Z1600 96),Z5503,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2508 113),(R Z6748 u74 74),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3434,(R (R Z7246 u74 74) u89 89),Z3434,Z3434⟩⟩,⟨⟨(R Z905 u50 50),Z4642,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1871,Z5872,Z1871,Z1871⟩,⟨Z2833,Z6862,Z2833,Z2833⟩,⟨Z3645,Z7373,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z292,Z3874,(R Z7534 u82 82),Z292⟩,⟨Z1255,Z5060,Z1255,Z1255⟩,⟨(R u112 Z2064 112),(R Z6238 u82 82),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3108,Z7067,Z3108,Z3108⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4174,(R (R Z7664 u21 21) u85 85),(R (R Z533 u3 3) u9 9)⟩,⟨Z1473,(R Z5241 u107 107),Z1473,Z1473⟩,⟨(R Z2345 u110 110),(R (R Z6489 u21 21) u85 85),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7172,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z695,Z4442,Z695,Z695⟩,⟨(R u32 Z1640 32),Z5603,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u116 (R Z2675 u115 115) 116),Z6777,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,⟨Z3463,(R Z7285 u74 74),Z3463,Z3463⟩⟩,⟨⟨Z990,Z4726,Z990,Z990⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z5986 u89 89),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u116 Z2885 116),(R (R Z6903 u74 74) u82 82),(R u116 Z2885 116),(R u116 Z2885 116)⟩,⟨Z3677,(R Z7408 u82 82),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3763,(R Z7441 u89 89),Z160⟩,⟨(R (R Z1142 u82 82) u85 85),Z4828,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1989,Z6100,Z1989,Z1989⟩,⟨Z2984,(R (R (R Z6972 u21 21) u85 85) u98 98),Z2984,Z2984⟩⟩,⟨⟨Z334,Z4006,(R (R Z7573 u21 21) u85 85),Z334⟩,⟨(R (R Z1359 u74 74) u82 82),Z5104,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R Z2159 u41 41),(R (R (R Z6353 u21 21) u82 82) u85 85),(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨Z3158,Z7105,Z3158,Z3158⟩⟩,⟨⟨Z591,Z4246,(R Z7701 u89 89),Z591⟩,⟨(R u32 Z1531 32),Z5287,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2410 48),Z6588,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3351,(R (R (R Z7204 u74 74) u82 82) u89 89),Z3351,Z3351⟩⟩,⟨⟨Z762,(R Z4530 u107 107),Z762,Z762⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5738 u107 107),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2755 u50 50),Z6816,(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3534,(R Z7318 u82 82),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3827,(R (R (R Z7489 u21 21) u82 82) u85 85),(R Z190 u67 67)⟩,⟨Z1194,Z4924,Z1194,Z1194⟩,⟨Z2015,Z6150,Z2015,Z2015⟩,⟨(R (R Z3023 u51 51) u57 57),Z7027,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z378,Z4071,Z7611,Z378⟩,⟨(R Z1407 u89 89),(R Z5142 u107 107),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u48 Z2249 48),(R Z6408 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3207 u110 110),(R Z7125 u89 89),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z632,Z4322,(R Z7759 u98 98),Z632⟩,⟨Z1572,Z5434,Z1572,Z1572⟩,⟨(R u48 Z2471 48),(R (R Z6719 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3399,(R (R (R Z7229 u21 21) u74 74) u85 85),Z3399,Z3399⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4590,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1819,Z5814,Z1819,Z1819⟩,⟨Z2787,(R Z6840 u98 98),Z2787,Z2787⟩,⟨Z3617,(R (R Z7343 u89 89) u98 98),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z263,Z3860,(R (R Z7514 u82 82) u89 89),Z263⟩,⟨(R u32 Z1219 32),Z4989,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2032 48),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3077 u52 52),Z7053,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z472,Z4134,(R (R (R Z7648 u21 21) u85 85) u98 98),Z472⟩,⟨(R u96 Z1440 96),Z5186,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2315,(R (R Z6463 u21 21) u85 85),Z2315,Z2315⟩,⟨Z3255,Z7149,Z3255,Z3255⟩⟩,⟨⟨Z660,Z4394,Z7817,Z660⟩,⟨(R u96 Z1604 96),Z5537,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R (R Z6753 u74 74) u89 89),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,⟨Z3441,(R (R Z7253 u74 74) u98 98),Z3441,Z3441⟩⟩,⟨⟨Z936,Z4662,Z936,Z936⟩,⟨Z1880,(R (R Z5907 u21 21) u85 85),Z1880,Z1880⟩,⟨(R Z2838 u115 115),Z6877,(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3654,Z7388,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3878,(R Z7538 u82 82),(R Z296 u69 69)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5065,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u112 Z2071 112),(R (R Z6246 u21 21) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3120,(R Z7082 u82 82),Z3120,Z3120⟩⟩,⟨⟨Z539,Z4190,(R (R Z7679 u21 21) u85 85),Z539⟩,⟨Z1485,(R Z5252 u107 107),Z1485,Z1485⟩,⟨(R u48 Z2352 48),(R (R Z6494 u89 89) u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3317,(R (R Z7177 u74 74) u89 89),Z3317,Z3317⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4462,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u96 Z1645 96),Z5625,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u116 (R Z2679 u115 115) 116),Z6785,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,⟨Z3488,(R Z7293 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u116 Z1022 116),Z4739,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1931,Z6014,Z1931,Z1931⟩,⟨(R u113 (R u105 Z2927 105) 113),(R (R Z6920 u21 21) u85 85),(R u113 (R u105 Z2927 105) 113),(R u113 (R u105 Z2927 105) 113)⟩,⟨Z3708,(R Z7413 u98 98),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3769,(R Z7449 u98 98),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1147 u82 82),(R Z4862 u107 107),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z1996,(R Z6115 u82 82),Z1996,Z1996⟩,⟨Z2989,(R (R Z6978 u21 21) u85 85),Z2989,Z2989⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R Z4026 u107 107),(R (R Z7577 u21 21) u85 85),(R (R Z347 u67 67) u69 69)⟩,⟨Z1374,Z5117,Z1374,Z1374⟩,⟨Z2197,(R (R Z6362 u82 82) u98 98),Z2197,Z2197⟩,⟨Z3167,(R (R Z7109 u21 21) u85 85),Z3167,Z3167⟩⟩,⟨⟨(R Z612 u74 74),Z4262,(R Z7708 u89 89),(R Z612 u74 74)⟩,⟨(R u32 Z1535 32),Z5304,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2431 112),Z6618,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3359,(R (R Z7211 u74 74) u82 82),Z3359,Z3359⟩⟩,⟨⟨Z766,Z4542,Z766,Z766⟩,⟨(R (R Z1736 u2 2) u50 50),Z5746,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨Z2774,(R (R Z6821 u21 21) u85 85),Z2774,Z2774⟩,⟨Z3559,Z7328,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3831,(R Z7499 u82 82),(R u1 Z199 1)⟩,⟨(R Z1198 u85 85),Z4932,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2019,Z6156,Z2019,Z2019⟩,⟨Z3032,(R Z7038 u74 74),Z3032,Z3032⟩⟩,⟨⟨Z383,Z4083,Z7630,Z383⟩,⟨(R Z1412 u89 89),Z5146,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u48 Z2260 48),Z6446,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3222,(R Z7129 u98 98),Z3222,Z3222⟩⟩,⟨⟨(R Z639 u9 9),Z4338,(R Z7764 u98 98),(R Z639 u9 9)⟩,⟨(R u32 Z1576 32),Z5473,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2476 112),Z6732,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3418,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3418,Z3418⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4610,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1844 u52 52),Z5837,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2807,Z6848,Z2807,Z2807⟩,⟨Z3632,(R Z7349 u89 89),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3864,(R (R Z7520 u82 82) u89 89),(R Z272 u2 2)⟩,⟨(R u96 Z1235 96),Z5012,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2041 48),(R (R Z6196 u74 74) u98 98),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u116 Z3086 116),(R Z7057 u89 89),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4147,(R (R Z7652 u21 21) u85 85),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1450 96),Z5211,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u105 Z2333 105),(R (R Z6476 u21 21) u85 85),(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨Z3260,Z7164,Z3260,Z3260⟩⟩,⟨⟨(R Z669 u69 69),Z4414,Z7848,(R Z669 u69 69)⟩,⟨(R u96 Z1608 96),Z5557,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u116 Z2667 116),(R Z6761 u74 74),(R u116 Z2667 116),(R u116 Z2667 116)⟩,⟨Z3447,(R Z7260 u74 74),Z3447,Z3447⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R Z4682 u107 107),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1892,(R Z5962 u74 74),Z1892,Z1892⟩,⟨(R Z2861 u52 52),Z6882,(R Z2861 u52 52),(R Z2861 u52 52)⟩,⟨Z3661,Z7394,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z302,Z3883,(R Z7557 u82 82),Z302⟩,⟨Z1313,Z5069,Z1313,Z1313⟩,⟨Z2079,(R Z6254 u98 98),Z2079,Z2079⟩,⟨(R Z3130 u57 57),(R Z7087 u82 82),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R Z560 u67 67) u107 107),Z4206,(R (R Z7683 u21 21) u85 85),(R (R Z560 u67 67) u107 107)⟩,⟨Z1508,Z5260,Z1508,Z1508⟩,⟨(R u48 Z2362 48),(R Z6532 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3321,(R Z7185 u74 74),Z3321,Z3321⟩⟩,⟨⟨Z735,Z4478,Z735,Z735⟩,⟨(R u96 Z1649 96),Z5634,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u49 Z2692 49),(R (R (R Z6794 u21 21) u82 82) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3495,(R Z7297 u98 98),Z3495,Z3495⟩⟩,⟨⟨(R u116 Z1034 116),Z4757,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1943,Z6026,Z1943,Z1943⟩,⟨Z2946,Z6942,Z2946,Z2946⟩,⟨Z3719,(R (R (R Z7423 u21 21) u85 85) u89 89),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3735,(R (R Z7430 u21 21) u85 85),(R u65 Z31 65)⟩,⟨Z1112,Z4773,Z1112,Z1112⟩,⟨Z1966,(R (R Z6056 u21 21) u85 85),Z1966,Z1966⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6954 u82 82),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z314,Z3978,(R Z7562 u82 82),Z314⟩,⟨Z1324,Z5078,Z1324,Z1324⟩,⟨(R (R u105 (R Z2133 u97 97) 105) u107 107),Z6290,(R (R u105 (R Z2133 u97 97) 105) u107 107),(R (R u105 (R Z2133 u97 97) 105) u107 107)⟩,⟨Z3141,(R Z7094 u82 82),Z3141,Z3141⟩⟩,⟨⟨Z567,Z4222,(R (R Z7692 u89 89) u98 98),Z567⟩,⟨(R (R Z1518 u85 85) u89 89),Z5265,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2403 48),(R Z6560 u98 98),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3326,(R (R Z7191 u74 74) u89 89),Z3326,Z3326⟩⟩,⟨⟨Z740,Z4502,Z740,Z740⟩,⟨(R u96 Z1654 96),Z5658,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2742,(R Z6803 u82 82),Z2742,Z2742⟩,⟨Z3503,(R (R (R Z7308 u21 21) u82 82) u85 85),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z183,Z3813,Z7467,Z183⟩,⟨Z1173,Z4904,Z1173,Z1173⟩,⟨Z2004,(R (R Z6124 u21 21) u85 85),Z2004,Z2004⟩,⟨Z2996,(R Z6987 u89 89),Z2996,Z2996⟩⟩,⟨⟨Z353,Z4046,(R Z7584 u89 89),Z353⟩,⟨Z1394,Z5128,Z1394,Z1394⟩,⟨(R Z2212 u41 41),(R Z6392 u82 82),(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨Z3181,(R (R Z7116 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z618,Z4282,(R Z7726 u89 89),Z618⟩,⟨(R u96 Z1556 96),Z5368,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2456 48),Z6686,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3384,(R Z7219 u74 74),Z3384,Z3384⟩⟩,⟨⟨Z772,Z4554,Z772,Z772⟩,⟨(R (R Z1789 u3 3) u51 51),Z5792,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z2779,(R (R Z6828 u21 21) u85 85),Z2779,Z2779⟩,⟨Z3591,(R (R Z7334 u21 21) u85 85),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z247,Z3849,(R (R (R Z7507 u21 21) u82 82) u85 85),Z247⟩,⟨(R u32 Z1206 32),Z4964,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2024,(R Z6172 u74 74),Z2024,Z2024⟩,⟨(R (R Z3051 u107 107) u115 115),(R (R Z7043 u74 74) u98 98),(R (R Z3051 u107 107) u115 115),(R (R Z3051 u107 107) u115 115)⟩⟩,⟨⟨Z403,Z4106,(R (R (R Z7639 u21 21) u85 85) u89 89),Z403⟩,⟨(R u32 Z1420 32),Z5163,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2285 112),(R (R (R Z6454 u21 21) u85 85) u98 98),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3235,Z7137,Z3235,Z3235⟩⟩,⟨⟨Z647,Z4366,Z7774,Z647⟩,⟨(R u32 Z1581 32),Z5484,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2485 112),Z6744,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3430,(R (R Z7240 u74 74) u89 89),Z3430,Z3430⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4626 u107 107),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u116 Z1863 116),Z5869,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2821,Z6859,Z2821,Z2821⟩,⟨Z3641,(R Z7360 u98 98),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z289,Z3871,(R (R Z7528 u82 82) u98 98),Z289⟩,⟨(R u96 Z1244 96),Z5057,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2050 48),(R Z6224 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u116 Z3098 116),Z7064,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z519,(R Z4166 u107 107),(R (R Z7659 u21 21) u85 85),Z519⟩,⟨(R u96 Z1458 96),Z5236,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u105 Z2339 105),(R (R Z6485 u21 21) u85 85),(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7169,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z679,Z4431,Z679,Z679⟩,⟨(R u32 Z1633 32),Z5591,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u116 Z2672 116),Z6771,(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3456,(R Z7268 u74 74),Z3456,Z3456⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4714,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1899,(R (R Z5982 u21 21) u85 85),Z1899,Z1899⟩,⟨Z2869,Z6896,Z2869,Z2869⟩,⟨Z3670,(R (R Z7401 u82 82) u98 98),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3760,(R (R Z7434 u89 89) u98 98),Z141⟩,⟨(R Z1119 u21 21),Z4804,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R Z1976 u98 98) u110 110),Z6084,(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨Z2978,Z6966,Z2978,Z2978⟩⟩,⟨⟨(R Z322 u3 3),Z3994,(R (R (R Z7568 u21 21) u85 85) u98 98),(R Z322 u3 3)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5095,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2151,(R (R Z6304 u21 21) u85 85),Z2151,Z2151⟩,⟨(R Z3155 u117 117),Z7102,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z586,Z4235,(R (R Z7696 u89 89) u98 98),Z586⟩,⟨(R u32 Z1522 32),Z5272,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2407 48),Z6572,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3335,(R Z7201 u74 74),Z3335,Z3335⟩⟩,⟨⟨Z748,Z4518,Z748,Z748⟩,⟨(R u96 Z1658 96),Z5720,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2749,(R Z6807 u89 89),Z2749,Z2749⟩,⟨Z3514,(R Z7315 u82 82),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z187,Z3824,Z7484,Z187⟩,⟨Z1191,Z4916,Z1191,Z1191⟩,⟨Z2010,(R Z6130 u98 98),Z2010,Z2010⟩,⟨Z3009,(R Z6993 u98 98),Z3009,Z3009⟩⟩,⟨⟨Z374,Z4062,Z7603,Z374⟩,⟨Z1404,Z5139,Z1404,Z1404⟩,⟨(R u48 Z2243 48),(R (R Z6401 u21 21) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3191,(R Z7120 u89 89),Z3191,Z3191⟩⟩,⟨⟨Z626,Z4310,(R Z7731 u89 89),Z626⟩,⟨(R u96 Z1560 96),Z5422,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2465 48),Z6710,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3394,(R Z7225 u74 74),Z3394,Z3394⟩⟩,⟨⟨Z777,Z4578,Z777,Z777⟩,⟨(R (R (R (R Z1815 u67 67) u97 97) u107 107) u115 115),Z5811,(R (R (R (R Z1815 u67 67) u97 97) u107 107) u115 115),(R (R (R (R Z1815 u67 67) u97 97) u107 107) u115 115)⟩,⟨(R Z2783 u117 117),(R Z6836 u89 89),(R Z2783 u117 117),(R Z2783 u117 117)⟩,⟨Z3614,(R (R Z7340 u21 21) u85 85),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z257,Z3856,(R (R (R Z7511 u21 21) u82 82) u85 85),Z257⟩,⟨(R u32 Z1215 32),Z4984,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2028,(R (R (R Z6185 u21 21) u74 74) u85 85),Z2028,Z2028⟩,⟨(R Z3073 u52 52),(R Z7050 u74 74),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z4123,(R (R (R Z7643 u21 21) u85 85) u98 98),(R u105 (R u65 Z447 65) 105)⟩,⟨(R u32 Z1430 32),Z5183,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2295,(R (R Z6460 u21 21) u85 85),Z2295,Z2295⟩,⟨Z3250,Z7143,Z3250,Z3250⟩⟩,⟨⟨Z654,Z4382,Z7813,Z654⟩,⟨(R u96 Z1601 96),Z5506,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2510 113),(R (R Z6750 u74 74) u82 82),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3436,(R (R Z7247 u74 74) u89 89),Z3436,Z3436⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4646,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1873,Z5875,Z1873,Z1873⟩,⟨(R (R Z2834 u115 115) u117 117),Z6874,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z3647,Z7374,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z293,Z3875,(R Z7535 u82 82),Z293⟩,⟨(R Z1275 u9 9),Z5062,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u112 Z2065 112),(R Z6240 u82 82),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3109,Z7069,Z3109,Z3109⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4178,(R (R Z7665 u21 21) u85 85),(R (R Z534 u3 3) u9 9)⟩,⟨Z1476,Z5242,Z1476,Z1476⟩,⟨(R u48 Z2349 48),(R (R Z6490 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7174 u74 74) u82 82),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z697,(R Z4446 u107 107),Z697,Z697⟩,⟨(R u32 Z1642 32),Z5621,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u116 (R Z2676 u115 115) 116),Z6778,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,⟨Z3464,(R Z7288 u74 74),Z3464,Z3464⟩⟩,⟨⟨Z992,Z4730,Z992,Z992⟩,⟨Z1924,(R Z5990 u98 98),Z1924,Z1924⟩,⟨Z2890,(R (R (R Z6905 u21 21) u74 74) u85 85),Z2890,Z2890⟩,⟨Z3680,(R Z7409 u82 82),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3764,(R Z7442 u89 89),Z161⟩,⟨(R (R Z1143 u82 82) u85 85),Z4854,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1990,(R Z6102 u74 74),Z1990,Z1990⟩,⟨Z2985,(R (R Z6973 u21 21) u85 85),Z2985,Z2985⟩⟩,⟨⟨Z335,Z4010,(R (R Z7574 u21 21) u85 85),Z335⟩,⟨Z1360,Z5105,Z1360,Z1360⟩,⟨Z2162,(R (R (R Z6354 u21 21) u82 82) u85 85),Z2162,Z2162⟩,⟨Z3163,Z7106,Z3163,Z3163⟩⟩,⟨⟨Z599,Z4250,(R Z7702 u89 89),Z599⟩,⟨(R u32 Z1532 32),Z5293,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2411 48),Z6590,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3352,(R (R (R Z7205 u74 74) u82 82) u98 98),Z3352,Z3352⟩⟩,⟨⟨Z763,Z4534,Z763,Z763⟩,⟨Z1723,Z5743,Z1723,Z1723⟩,⟨(R Z2757 u50 50),(R (R (R Z6818 u21 21) u85 85) u89 89),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3540,(R Z7319 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3828,(R (R Z7490 u82 82) u89 89),(R Z191 u67 67)⟩,⟨(R Z1195 u85 85),Z4926,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2016,Z6151,Z2016,Z2016⟩,⟨(R (R Z3025 u51 51) u57 57),Z7028,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z379,Z4074,Z7627,Z379⟩,⟨(R Z1408 u89 89),Z5143,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2254 48),(R Z6410 u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3208 u110 110),(R Z7126 u89 89),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z633,Z4326,(R Z7760 u98 98),Z633⟩,⟨(R u32 Z1573 32),Z5439,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2473 112),(R Z6720 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3412,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3412,Z3412⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z4598 u107 107),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1820,Z5815,Z1820,Z1820⟩,⟨Z2795,(R Z6844 u98 98),Z2795,Z2795⟩,⟨Z3618,(R Z7344 u89 89),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z267,Z3861,(R (R Z7517 u82 82) u89 89),Z267⟩,⟨(R u32 Z1221 32),(R Z4996 u107 107),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2035 48),(R (R Z6190 u74 74) u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3078 u52 52),(R Z7054 u82 82),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z475,Z4138,(R (R (R Z7649 u21 21) u85 85) u98 98),Z475⟩,⟨(R u96 Z1444 96),Z5192,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2316 u41 41),(R (R Z6464 u21 21) u85 85),(R Z2316 u41 41),(R Z2316 u41 41)⟩,⟨Z3256,Z7150,Z3256,Z3256⟩⟩,⟨⟨(R Z665 u69 69),(R Z4398 u107 107),Z7844,(R Z665 u69 69)⟩,⟨(R u96 Z1605 96),Z5540,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R (R Z6754 u74 74) u98 98),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨Z3443,(R (R Z7254 u74 74) u98 98),Z3443,Z3443⟩⟩,⟨⟨Z941,Z4666,Z941,Z941⟩,⟨Z1881,Z5943,Z1881,Z1881⟩,⟨(R (R Z2839 u115 115) u117 117),Z6878,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,⟨Z3656,Z7390,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3879,(R Z7542 u82 82),(R Z297 u69 69)⟩,⟨Z1307,Z5066,Z1307,Z1307⟩,⟨(R u112 Z2073 112),(R (R Z6247 u21 21) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3121,(R (R (R Z7083 u21 21) u82 82) u85 85),Z3121,Z3121⟩⟩,⟨⟨Z544,Z4194,(R (R Z7680 u21 21) u85 85),Z544⟩,⟨Z1489,Z5253,Z1489,Z1489⟩,⟨(R u48 Z2359 48),(R Z6516 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3318,(R (R Z7178 u74 74) u98 98),Z3318,Z3318⟩⟩,⟨⟨(R Z721 u110 110),Z4466,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u96 Z1646 96),(R Z5626 u107 107),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u49 Z2682 49),Z6788,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3489,Z7294,Z3489,Z3489⟩⟩,⟨⟨Z1023,Z4741,Z1023,Z1023⟩,⟨Z1934,Z6018,Z1934,Z1934⟩,⟨(R u113 Z2930 113),Z6930,(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3710,Z7418,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨Z178,Z3771,(R Z7450 u98 98),Z178⟩,⟨Z1148,Z4863,Z1148,Z1148⟩,⟨Z1997,Z6118,Z1997,Z1997⟩,⟨Z2991,(R (R Z6979 u21 21) u85 85),Z2991,Z2991⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4030,(R (R Z7578 u89 89) u98 98),(R (R Z348 u67 67) u69 69)⟩,⟨Z1375,Z5118,Z1375,Z1375⟩,⟨Z2206,(R Z6366 u82 82),Z2206,Z2206⟩,⟨Z3175,(R (R Z7110 u21 21) u85 85),Z3175,Z3175⟩⟩,⟨⟨(R Z613 u74 74),Z4266,(R Z7709 u89 89),(R Z613 u74 74)⟩,⟨(R u96 Z1546 96),Z5305,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2435 112),Z6620,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3372,(R (R Z7213 u74 74) u82 82),Z3372,Z3372⟩⟩,⟨⟨Z767,Z4545,Z767,Z767⟩,⟨(R (R Z1737 u2 2) u50 50),Z5752,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨Z2775,(R (R Z6824 u21 21) u85 85),Z2775,Z2775⟩,⟨Z3560,Z7329,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3832,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),(R u1 Z201 1)⟩,⟨Z1199,Z4939,Z1199,Z1199⟩,⟨Z2020,Z6158,Z2020,Z2020⟩,⟨(R (R Z3046 u107 107) u115 115),(R (R Z7039 u74 74) u82 82),(R (R Z3046 u107 107) u115 115),(R (R Z3046 u107 107) u115 115)⟩⟩,⟨⟨Z386,Z4086,(R (R (R (R Z7633 u21 21) u85 85) u89 89) u98 98),Z386⟩,⟨Z1413,Z5147,Z1413,Z1413⟩,⟨(R u48 Z2261 48),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3228,(R Z7132 u98 98),Z3228,Z3228⟩⟩,⟨⟨(R Z640 u9 9),(R Z4346 u107 107),(R Z7765 u98 98),(R Z640 u9 9)⟩,⟨(R u32 Z1577 32),Z5477,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2481 112),Z6735,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3420,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3420,Z3420⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4613,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u116 Z1850 116),Z5852,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2808 u51 51),Z6851,(R Z2808 u51 51),(R Z2808 u51 51)⟩,⟨Z3633,(R Z7350 u89 89),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z284,Z3866,(R (R Z7522 u82 82) u98 98),Z284⟩,⟨(R u96 Z1236 96),Z5025,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2044 48),(R Z6198 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u116 Z3087 116),(R Z7058 u98 98),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4150,(R (R Z7655 u21 21) u85 85),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1451 96),Z5217,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u105 Z2334 105),(R (R Z6477 u21 21) u85 85),(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3261,Z7165,Z3261,Z3261⟩⟩,⟨⟨(R Z670 u69 69),Z4418,Z7849,(R Z670 u69 69)⟩,⟨(R u32 Z1627 32),Z5582,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u116 Z2668 116),Z6766,(R u116 Z2668 116),(R u116 Z2668 116)⟩,⟨Z3451,(R Z7261 u74 74),Z3451,Z3451⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R Z4686 u107 107),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1893,(R Z5964 u74 74),Z1893,Z1893⟩,⟨Z2864,(R Z6884 u74 74),Z2864,Z2864⟩,⟨Z3663,Z7395,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z303,Z3884,(R Z7558 u82 82),Z303⟩,⟨Z1315,Z5070,Z1315,Z1315⟩,⟨(R u105 Z2116 105),Z6274,(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨(R Z3131 u57 57),(R Z7090 u82 82),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R (R Z562 u67 67) u107 107),Z4210,(R (R Z7684 u21 21) u85 85),(R (R Z562 u67 67) u107 107)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5261,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2363 48),(R Z6536 u98 98),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3322,(R Z7186 u74 74),Z3322,Z3322⟩⟩,⟨⟨Z736,Z4482,Z736,Z736⟩,⟨(R u96 Z1650 96),Z5636,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u49 Z2693 49),(R (R Z6795 u82 82) u89 89),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3496,Z7302,Z3496,Z3496⟩⟩,⟨⟨(R u116 Z1035 116),Z4758,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1948,Z6028,Z1948,Z1948⟩,⟨Z2958,Z6943,Z2958,Z2958⟩,⟨Z3721,(R (R (R Z7424 u21 21) u85 85) u98 98),Z3721,Z3721⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40484 ok40484)
