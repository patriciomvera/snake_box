import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s16395 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 17247928356) (lf 548875) (lf 548875)) (lf 855785096552431766) (lf 66527500509225) (lf 981871586225709086)) (node (node (lf 97316510998665) (lf 82472499068936) (lf 97316510998665) (lf 97316510998665)) (lf 2105505) (lf 69827243630683) (lf 6862963500321660567580)) (node (node (lf 85837127663781805736280076) (lf 891795194289356822) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 16174948553) (lf 3293461) (lf 9150512897748741242926)) (node (node (lf 1351112876781576204) (lf 135251071254566) (lf 1351112876781576204) (lf 1351112876781576204)) (lf 12765696389844770185298) (lf 3408207) (lf 88519813898248))) (node (node (node (lf 110512261111941) (lf 17247830066) (lf 110512261111941) (lf 110512261111941)) (lf 16711622809) (lf 8523751531) (lf 7379409277394614468624)) (node (node (lf 30238650343447) (lf 137448081276936) (lf 30238650343447) (lf 30238650343447)) (lf 14362984647) (lf 16980599005) (lf 9297996768450533867548)) (node (node (lf 8191210140627843104910) (lf 137449020801046) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 64327135158341) (lf 3178789) (lf 9372026952319524274228)) (node (node (lf 3288703017) (lf 950340) (lf 3288703017) (lf 3288703017)) (lf 6241755165) (lf 3539297) (lf 945844441561317384))) (node (node (node (lf 95118293049477) (lf 1157540566243360838) (lf 95118293049477) (lf 95118293049477)) (lf 4094009373) (lf 1675407238955171892) (lf 6715371531134182948888)) (node (node (lf 5972893719) (lf 108861046964236) (lf 5972893719) (lf 5972893719)) (lf 972891882211819656) (lf 2105597) (lf 7822230222052832739358)) (node (node (lf 1315079681447600162) (lf 9076689881661633511450) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 65426781003799) (lf 3227955) (lf 9298086856935755857978)) (node (node (lf 1378133375436873762) (lf 137453047332946) (lf 1378133375436873762) (lf 1378133375436873762)) (lf 8523603999) (lf 3277173) (lf 141296774037518))) (node (node (node (lf 113811198713999) (lf 17249026170) (lf 113811198713999) (lf 113811198713999)) (lf 12819292319) (lf 1144050661371592886) (lf 6641539521041959993372)) (node (node (lf 50031738707979) (lf 945833992576860174) (lf 50031738707979) (lf 50031738707979)) (lf 114363102445710) (lf 3514795) (lf 9371927861033094037534)) (node (node (lf 57727112241161) (lf 115454224400420) (lf 57727112241161) (lf 57727112241161)) (lf 9076798001593970114710) (lf 3506497) (lf 9150548944137946316878)) (node (lf 30239992635415) (lf 2105567) (lf 3277179) (lf 1157560354231730198)))) (node (node (node (node (lf 9463472261) (lf 11141390374) (lf 9463472261) (lf 9463472261)) (lf 3825655849) (lf 1621361843598065704) (lf 1116992771199623222)) (node (node (lf 10403111059) (lf 945830694041714696) (lf 10403111059) (lf 10403111059)) (lf 680003) (lf 13946297033705294348346) (lf 7379508363183486566428)) (node (node (lf 1302559) (lf 91269531746326) (lf 1302559) (lf 1302559)) (lf 1522263958689046594) (lf 3293463) (lf 9371765743541136310324)) (node (node (lf 1548461) (lf 13288128562) (lf 1548461) (lf 1548461)) (lf 138003407855771) (lf 3277139) (lf 725156514947497992))) (node (node (node (lf 900812294115631236) (lf 108862456250436) (lf 900812294115631236) (lf 900812294115631236)) (lf 67623924949019) (lf 8523751471) (lf 7822320286348798918672)) (node (node (lf 1252047977422454807) (lf 7748272099076415275020) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 40136939708425) (lf 8523833439) (lf 8043744272225569259548)) (node (node (lf 270361) (lf 10335059994) (lf 270361) (lf 270361)) (lf 7852433477) (lf 3326245) (lf 9297996782744185028662)) (node (node (lf 7583703057) (lf 7785480260) (lf 7583703057) (lf 7583703057)) (lf 14832853149) (lf 3260771) (lf 725162012774154252))) (node (node (node (lf 918828891648401540) (lf 14094180434) (lf 918828891648401540) (lf 918828891648401540)) (lf 12685107357) (lf 66528440148023) (lf 7600869289869380583448)) (node (node (lf 972878685320454294) (lf 135249326424076) (lf 972878685320454294) (lf 972878685320454294)) (lf 1495245659191222284) (lf 3187075) (lf 7822257243650597011486)) (node (node (lf 1324087979945549858) (lf 135250265948186) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 135804250415303) (lf 3359031) (lf 9371909862027747311674)) (node (node (lf 7852171315) (lf 16778215540) (lf 7852171315) (lf 7852171315)) (lf 14967070879) (lf 3211639) (lf 10805690382))) (node (node (node (lf 113261375783055) (lf 10805477480) (lf 113261375783055) (lf 113261375783055)) (lf 516153) (lf 66528440393833) (lf 7526983236581629083676)) (node (node (lf 102814874558611) (lf 115458251046926) (lf 102814874558611) (lf 102814874558611)) (lf 5436465229) (lf 3293449) (lf 7822320299542938452008)) (node (node (lf 89464347826477860678582280) (lf 852004) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 5973385289) (lf 3195205) (lf 9371927887421373104206)) (node (lf 65425170161687) (lf 2105565) (lf 3473789) (lf 891801247240732698)))) (node (node (node (node (lf 40133852274697) (lf 1157560355305472038) (lf 40133852274697) (lf 40133852274697)) (lf 8120639513) (lf 1974445) (lf 1144031961552699427)) (node (node (lf 3557007385) (lf 945830694041829384) (lf 3557007385) (lf 3557007385)) (lf 1630279) (lf 140204578660539) (lf 7379517370382741323804)) (node (node (lf 34636696870927) (lf 82471157268502) (lf 34636696870927) (lf 34636696870927)) (lf 118211795902611) (lf 3490073) (lf 7822347327737772490804)) (node (node (lf 3154436111) (lf 16509747250) (lf 3154436111) (lf 3154436111)) (lf 1126021967399051418) (lf 3391835) (lf 88519813136392))) (node (node (node (lf 1812045835) (lf 2105412) (lf 1812045835) (lf 1812045835)) (lf 16845889723) (lf 8523472943) (lf 7379400274593406222360)) (node (node (lf 118209782210711) (lf 9395535884) (lf 118209782210711) (lf 118209782210711)) (lf 44535120437257) (lf 1153061709118619870) (lf 9371927859933582409756)) (node (node (lf 1319065) (lf 91269800181786) (lf 1319065) (lf 1319065)) (lf 14497259730) (lf 3309863) (lf 8855401025763917086774)) (node (node (lf 16174686383) (lf 13288505414) (lf 16174686383) (lf 16174686383)) (lf 14832738461) (lf 3211625) (lf 747686058225090572))) (node (node (node (lf 17043571204107) (lf 1056872) (lf 17043571204107) (lf 17043571204107)) (lf 4228341807) (lf 1684412239320891446) (lf 8043618169236979400728)) (node (node (lf 32437673631771) (lf 675618016410648590) (lf 32437673631771) (lf 32437673631771)) (lf 1695823) (lf 3260675) (lf 9371783745845017919518)) (node (node (lf 11678318759) (lf 11140382756) (lf 11678318759) (lf 11678318759)) (lf 135804116164759) (lf 3391803) (lf 9371927876426256826426)) (node (lf 12617973941) (lf 14966972575) (lf 3342711) (lf 88520752660502))) (node (node (node (lf 26939175854089) (lf 1157562559697469558) (lf 26939175854089) (lf 26939175854089)) (lf 2105535) (lf 140754200232120) (lf 8855148809891132719132)) (node (node (lf 981886983952629915) (lf 137448483930126) (lf 981886983952629915) (lf 981886983952629915)) (lf 5436448785) (lf 3244303) (lf 9371873823335123632168)) (node (node (lf 101166882300070) (lf 115456506216484) (lf 101166882300070) (lf 101166882300070)) (lf 14564384969) (lf 3162439) (lf 9372081013107238862932)) (node (lf 93696104730989123407757334) (lf 1777825) (lf 3383707) (lf 88521021751322)))) (node (node (node (node (lf 92918464454789) (lf 1318962) (lf 92918464454789) (lf 92918464454789)) (lf 16711622839) (lf 2072781) (lf 5829873768000938803216)) (node (node (lf 151736094523416) (lf 115457848393736) (lf 151736094523416) (lf 151736094523416)) (lf 1468220762757849154) (lf 138555311210682) (lf 7822257242551085383708)) (node (node (lf 105014031999119) (lf 115458787917846) (lf 105014031999119) (lf 105014031999119)) (lf 117661972979858) (lf 3473693) (lf 8855392017465150701620)) (node (node (lf 11745419407) (lf 7785480242) (lf 11745419407) (lf 11745419407)) (lf 8389369947) (lf 3440993) (lf 891801246032773128))) (node (node (node (lf 24740957921293) (lf 13288128545) (lf 24740957921293) (lf 24740957921293)) (lf 4094124061) (lf 140753663295664) (lf 7379409281792660979736)) (node (node (lf 963870386419859607) (lf 9076545758776975998988) (lf 963870386419859607) (lf 963870386419859607)) (lf 119310502125705) (lf 1056893) (lf 8043555122140730982430)) (node (node (lf 417827) (lf 84670180524058) (lf 417827) (lf 417827)) (lf 48934106587207) (lf 3457325) (lf 9372080996614564446262)) (node (node (lf 32439284441139) (lf 945864781184254022) (lf 32439284441139) (lf 32439284441139)) (lf 6376087583) (lf 3285391) (lf 10805673996))) (node (node (node (lf 43432789811215) (lf 16509747233) (lf 43432789811215) (lf 43432789811215)) (lf 4228243487) (lf 136905775308983) (lf 8043681219631762702360)) (node (node (lf 50031738724379) (lf 9529868302) (lf 50031738724379) (lf 50031738724379)) (lf 12322848423588720590862) (lf 3326211) (lf 8043744273325080887326)) (node (node (lf 26940786663461) (lf 6979731492) (lf 26940786663461) (lf 26940786663461)) (lf 8191327264458147414166) (lf 3375425) (lf 9371873840927309676616)) (node (lf 1499191) (lf 106390194915959185433296928) (lf 3539321) (lf 1157533965952270358))) (node (node (node (lf 82209907429036952849072136) (lf 639585917232857096) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1515681) (lf 69827377979451) (lf 6641584557038233780252)) (node (node (lf 1946378253) (lf 693636808403271702) (lf 1946378253) (lf 1946378253)) (lf 14027448521) (lf 3490065) (lf 9150404811357684154414)) (node (node (lf 1425580) (lf 108862791794726) (lf 1425580) (lf 1425580)) (lf 16711885001) (lf 3342663) (lf 9372081016405773746266)) (node (lf 105015642742935) (lf 194620672196642) (lf 711654507528044572) (lf 10805084196))))) (node (node (node (node (node (lf 141841429446666) (lf 141298384650278) (lf 141841429446666) (lf 141841429446666)) (lf 1107989974287311014) (lf 1621361844068098120) (lf 1116985074618228776)) (node (node (lf 7674638256168252850316) (lf 7305604282303086018568) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 9445588753034933305504) (lf 69827243630651) (lf 8043555121041219354652)) (node (node (lf 121506572230797) (lf 10066624534) (lf 121506572230797) (lf 121506572230797)) (lf 14027399313) (lf 3326229) (lf 9150548926545760272430)) (node (node (lf 11879686285) (lf 137450094542886) (lf 11879686285) (lf 11879686285)) (lf 12765696389844770185242) (lf 3490127) (lf 88520082333708))) (node (node (node (lf 110512261243017) (lf 17247928370) (lf 110512261243017) (lf 110512261243017)) (lf 1531963) (lf 7584178255) (lf 8043492064049366286352)) (node (node (lf 47830836387863) (lf 945830695518486536) (lf 47830836387863) (lf 47830836387863)) (lf 1646665) (lf 1153060609606779068) (lf 9371783744745506291740)) (node (node (lf 8191210140627843072142) (lf 945838392099880982) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 5704933445) (lf 3195173) (lf 9372080995515052818484)) (node (node (lf 3288702993) (lf 16509747268) (lf 3288702993) (lf 3288702993)) (lf 8389369885) (lf 3162467) (lf 88519813693448))) (node (node (node (lf 112711552835717) (lf 108862456528966) (lf 112711552835717) (lf 112711552835717)) (lf 8389107757) (lf 2023543) (lf 7379454317788934766616)) (node (node (lf 84628054252200188107210760) (lf 115458116829196) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 118761216090248) (lf 2105593) (lf 8043591150937750011934)) (node (node (lf 1368103) (lf 115459056353306) (lf 1368103) (lf 1368103)) (lf 65426780905495) (lf 3277107) (lf 9371873833230728282170)) (node (node (lf 33538661834789) (lf 950376) (lf 33538661834789) (lf 33538661834789)) (lf 14967070935) (lf 3309941) (lf 88520216051726))) (node (node (node (lf 113811198828687) (lf 115459526393938) (lf 113811198828687) (lf 113811198828687)) (lf 12819226783) (lf 136356019486902) (lf 6715326497336932417564)) (node (node (lf 10404224882845128286218) (lf 108861181181966) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 122059751022734) (lf 3547567) (lf 7379508369780556333096)) (node (node (lf 26940786647049) (lf 7785185316) (lf 26940786647049) (lf 26940786647049)) (lf 5973401685) (lf 3522881) (lf 9298122896727891165262)) (node (lf 65424633258023) (lf 1826977) (lf 3375485) (lf 1157562553255018518)))) (node (node (node (node (lf 9396355205) (lf 17248337958) (lf 9396355205) (lf 9396355205)) (lf 3825655833) (lf 1007723) (lf 1117002666804314179)) (node (node (lf 14161207443) (lf 91268592222216) (lf 14161207443) (lf 14161207443)) (lf 1459208065542299714) (lf 13946306040904549089338) (lf 7822230220953321111580)) (node (node (lf 17044242358287) (lf 82467935895574) (lf 17044242358287) (lf 17044242358287)) (lf 1522266157712302146) (lf 3326231) (lf 8043618184630142189620)) (node (node (lf 1417357) (lf 14093533234) (lf 1417357) (lf 1417357)) (lf 1126021967399051474) (lf 3293523) (lf 725157614459142152))) (node (node (node (lf 900812294652502148) (lf 557089) (lf 900812294652502148) (lf 900812294652502148)) (lf 11585104751533025091610) (lf 7583948847) (lf 5829873772398985314328)) (node (node (lf 1252047979033067543) (lf 6124994649384040972300) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 57729796874311) (lf 8523833407) (lf 8855419025868775440412)) (node (node (lf 270353) (lf 945840589646364698) (lf 270353) (lf 270353)) (lf 120960776315090) (lf 3162407) (lf 7896134305132256542774)) (node (node (lf 11879702701) (lf 137447141703748) (lf 11879702701) (lf 11879702701)) (lf 14832804045) (lf 3309923) (lf 725164211797442572))) (node (node (node (lf 918828892453732493) (lf 17248698450) (lf 918828892453732493) (lf 918828892453732493)) (lf 16980091067) (lf 69826975031351) (lf 7822230218754297856024)) (node (node (lf 972878685320454280) (lf 137448349712396) (lf 972878685320454280) (lf 972878685320454280)) (lf 14027432077) (lf 3195139) (lf 8043618172535514284062)) (node (node (lf 1324087980348203042) (lf 945840591123136538) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 122609976631495) (lf 3506487) (lf 8855419042361449857082)) (node (node (lf 7852171301) (lf 137455463252086) (lf 7852171301) (lf 7852171301)) (lf 17114587351) (lf 3252619) (lf 9530515470))) (node (node (node (lf 113261375897743) (lf 17247928424) (lf 113261375897743) (lf 113261375897743)) (lf 96718788214909369626001440) (lf 113643749955258445145505848) (lf 7600770212876601507868)) (node (node (lf 120409073901723) (lf 9530310670) (lf 120409073901723) (lf 120409073901723)) (lf 7583965263) (lf 3326217) (lf 7896134297435675148328)) (node (node (lf 97318121824393) (lf 950308) (lf 97318121824393) (lf 97318121824393)) (lf 5973385241) (lf 3260741) (lf 9150666037728258162766)) (node (lf 65424633159703) (lf 1810593) (lf 3506557) (lf 10805788698)))) (node (node (node (node (lf 1188972293469110281) (lf 10805084210) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 12416639157) (lf 16980517069) (lf 1117024657037197379)) (node (node (lf 5704491033) (lf 74774575726600) (lf 5704491033) (lf 5704491033)) (lf 12027664488512367419458) (lf 139654890217690) (lf 8043600157037493141532)) (node (node (lf 52228882915343) (lf 108861718052886) (lf 52228882915343) (lf 52228882915343)) (lf 120410819158163) (lf 3522841) (lf 8855364995867386429492)) (node (node (lf 11879702695) (lf 16778215474) (lf 11879702695) (lf 11879702695)) (lf 1810525) (lf 3318163) (lf 747686057956655112))) (node (node (node (lf 1812062219) (lf 115459526115396) (lf 1812062219) (lf 1812062219)) (lf 16845856923) (lf 1648386739964330030) (lf 8043483061248158040088)) (node (node (lf 819742003801809042) (lf 7305658327697637818380) (lf 819742003801809042) (lf 819742003801809042)) (lf 57730333745221) (lf 1153061709118423230) (lf 7379454321087469649950)) (node (node (lf 1319057) (lf 84666959151130) (lf 1319057) (lf 1319057)) (lf 14765695186) (lf 3326247) (lf 9298122883533751631926)) (node (node (lf 11879686313) (lf 135253218738246) (lf 11879686313) (lf 11879686313)) (lf 16980353181) (lf 3309929) (lf 88520081686540))) (node (node (node (lf 25839664226315) (lf 2105448) (lf 25839664226315) (lf 25839664226315)) (lf 4228341791) (lf 1684415537855774774) (lf 7527172385566955733016)) (node (node (lf 50029859676187) (lf 84671925010446) (lf 50029859676187) (lf 50029859676187)) (lf 5436465167) (lf 3285391) (lf 8043681222930297585694)) (node (node (lf 12215189671) (lf 91267250044964) (lf 12215189671) (lf 12215189671)) (lf 135804653068487) (lf 3506491) (lf 9372080998813587701818)) (node (lf 1507509) (lf 17114587295) (lf 3424633) (lf 1157516373765963798))) (node (node (node (lf 26939175837705) (lf 5534653800828964536328) (lf 26939175837705) (lf 26939175837705)) (lf 1548473) (lf 2056315) (lf 9150296715071022415900)) (node (node (lf 981886983818403986) (lf 945833994053369870) (lf 981886983818403986) (lf 981886983818403986)) (lf 5436416017) (lf 3375377) (lf 9372080988917983051816)) (node (node (lf 828759099802173576) (lf 11140481062) (lf 828759099802173576) (lf 828759099802173576)) (lf 14564368585) (lf 3211591) (lf 9298140915524447191126)) (node (lf 101717107859607) (lf 2105553) (lf 3539327) (lf 1157560354500165658)))) (node (node (node (node (lf 110510650499205) (lf 1056818) (lf 110510650499205) (lf 110510650499205)) (lf 12416622761) (lf 2072749) (lf 6862891436130552741904)) (node (node (lf 151738242203672) (lf 9127657480) (lf 151738242203672) (lf 151738242203672)) (lf 118211393167559) (lf 139654822838458) (lf 8043618171436002656284)) (node (node (lf 7010483411371519295630) (lf 10067181590) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 119860996235410) (lf 3490077) (lf 9150539922645040398388)) (node (node (lf 12819226767) (lf 13288128580) (lf 12819226767) (lf 12819226767)) (lf 6241869853) (lf 3473761) (lf 9127075848))) (node (node (node (lf 42333143965709) (lf 13288874054) (lf 42333143965709) (lf 42333143965709)) (lf 8389107771) (lf 68727597867061) (lf 7822131139562495524888)) (node (node (lf 963870386419851410) (lf 9395650572) (lf 963870386419851410) (lf 963870386419851410)) (lf 118761216090310) (lf 1056889) (lf 8043564129339985739806)) (node (node (lf 29140078370853) (lf 1107970178647883802) (lf 29140078370853) (lf 29140078370853)) (lf 52232641470535) (lf 3506477) (lf 8043699252721969889338)) (node (node (lf 11289668611578937106466) (lf 14093713490) (lf 11289668611578937106466) (lf 11289668611578937106466)) (lf 6376054863) (lf 3457393) (lf 945844441829752844))) (node (node (node (lf 43433863667727) (lf 16509837430) (lf 43433863667727) (lf 43433863667727)) (lf 12819325111) (lf 140204310192311) (lf 8043735262827291246616)) (node (node (lf 32437673615371) (lf 78073110609934) (lf 32437673615371) (lf 32437673615371)) (lf 114912858267791) (lf 3350935) (lf 8855419026968287068190)) (node (node (lf 31338833174565) (lf 7785037860) (lf 31338833174565) (lf 31338833174565)) (lf 9076798002144061571222) (lf 3408193) (lf 9372081006510169096264)) (node (lf 65424767508503) (lf 1827037) (lf 3187075) (lf 10805755926))) (node (node (node (lf 82209907429036952849055752) (lf 7305550239107557474312) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 2105529) (lf 68727732002907) (lf 6862945485923151052828)) (node (node (lf 6241361947) (lf 84672461881366) (lf 6241361947) (lf 6241361947)) (lf 16174948559) (lf 3522833) (lf 7600959373956556062766)) (node (node (lf 1523884) (lf 115459861659686) (lf 1523884) (lf 1523884)) (lf 14564270233) (lf 3391821) (lf 9372063014101892137072)) (node (lf 135802505322663) (lf 66528037642313) (lf 837755297094647836) (lf 1318948))))) (node (node (node (node (node (lf 1204357) (lf 91270270189606) (lf 1204357) (lf 1204357)) (lf 1107989974287310998) (lf 1621361844068098088) (lf 1116988373153112110)) (node (node (lf 7674638256168252850312) (lf 74770146426888) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 565315) (lf 69827243499579) (lf 6862972507520915324956)) (node (node (lf 990895282853224602) (lf 945838390623109142) (lf 990895282853224602) (lf 990895282853224602)) (lf 16174948497) (lf 3211543) (lf 9371909855430677545006)) (node (node (lf 1450157) (lf 557106) (lf 1450157) (lf 1450157)) (lf 138003542139091) (lf 3162451) (lf 141300532297761))) (node (node (node (lf 756688309946753156) (lf 141303753916466) (lf 756688309946753156) (lf 756688309946753156)) (lf 67624059232307) (lf 7584178223) (lf 7822230214356251344912)) (node (node (lf 47832447000599) (lf 639588116256112652) (lf 47832447000599) (lf 47832447000599)) (lf 44535120453701) (lf 2089087) (lf 8043699236229295472668)) (node (node (lf 1318945) (lf 945838392905187350) (lf 1318945) (lf 1318945)) (lf 7852433491) (lf 3260709) (lf 7896044233139708969014)) (node (node (lf 3288670225) (lf 16778215492) (lf 3288670225) (lf 3288670225)) (lf 14832853205) (lf 3195235) (lf 88519813791752))) (node (node (node (lf 774704907479523460) (lf 1157560357452955718) (lf 774704907479523460) (lf 774704907479523460)) (lf 8389107741) (lf 69827109511255) (lf 7379472332187444281368)) (node (node (lf 101715094462601) (lf 9396092940) (lf 101715094462601) (lf 101715094462601)) (lf 1679437) (lf 2105585) (lf 6863008537417445982238)) (node (node (lf 10846928735012546469922) (lf 10335617050) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 119311441748167) (lf 3309875) (lf 8043744288718243676218)) (node (node (lf 3557187621) (lf 16509747304) (lf 3557187621) (lf 3557187621)) (lf 14967070927) (lf 3342709) (lf 141296774184974))) (node (node (node (lf 95668115996815) (lf 1157560358258262098) (lf 95668115996815) (lf 95668115996815)) (lf 17114325167) (lf 1144050661371592886) (lf 6862900449926877265948)) (node (node (lf 10404368998033204142090) (lf 891790799330131982) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 999913480378695822) (lf 3178761) (lf 7822230227550390878248)) (node (node (lf 31338833158153) (lf 13288128548) (lf 31338833158153) (lf 31338833158153)) (lf 5973401673) (lf 3547567) (lf 9371909873022863589454)) (node (lf 65424633258007) (lf 1810649) (lf 3416479) (lf 88521021095962)))) (node (node (node (node (lf 1122313) (lf 1157540564095877158) (lf 1122313) (lf 1122313)) (lf 8120639543) (lf 2072817) (lf 1117005965339246659)) (node (node (lf 14161240211) (lf 7748380183268449107976) (lf 14161240211) (lf 14161240211)) (lf 1459212463588810818) (lf 140204713140411) (lf 8043591149838238384156)) (node (node (lf 34636696870935) (lf 10066739222) (lf 34636696870935) (lf 34636696870935)) (lf 1522266157846519874) (lf 3424537) (lf 7822320306140008218676)) (node (node (lf 11879686285) (lf 852018) (lf 11879686285) (lf 11879686285)) (lf 999920078253867162) (lf 3342675) (lf 725162012505718792))) (node (node (node (lf 900812294652559497) (lf 1318980) (lf 900812294652559497) (lf 900812294652559497)) (lf 12685107355) (lf 8523702351) (lf 6715317487938654404632)) (node (node (lf 1252047979033116695) (lf 82472767504396) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 57729259986953) (lf 8523800671) (lf 9150566931048665137180)) (node (node (lf 1319071) (lf 84670180261914) (lf 1319071) (lf 1319071)) (lf 120960776315090) (lf 3211559) (lf 8855364996966898057270)) (node (node (lf 11879702697) (lf 115462009143366) (lf 11879702697) (lf 11879702697)) (lf 16980353237) (lf 3342691) (lf 88520081571852))) (node (node (node (lf 918828892453707908) (lf 852001) (lf 918828892453707908) (lf 918828892453707908)) (lf 12684992669) (lf 1684415537923154006) (lf 8043591147639215128600)) (node (node (lf 1269787) (lf 945832894541742092) (lf 1269787) (lf 1269787)) (lf 14832738445) (lf 3219847) (lf 9150422816960100646942)) (node (node (lf 100617059377319) (lf 945840591928442906) (lf 100617059377319) (lf 100617059377319)) (lf 135804116164807) (lf 3522871) (lf 9150566947541339553850)) (node (node (lf 12617973941) (lf 115456506396754) (lf 12617973941) (lf 12617973941)) (lf 14967038111) (lf 3277175) (lf 17248141326))) (node (node (node (lf 1187857) (lf 141303753916520) (lf 1187857) (lf 1187857)) (lf 1564857) (lf 140754200477912) (lf 7895918118056491204636)) (node (node (lf 837756402579759250) (lf 9530408974) (lf 837756402579759250) (lf 837756402579759250)) (lf 5436465169) (lf 3293453) (lf 8855364989270316662824)) (node (node (lf 101716168335497) (lf 16509747236) (lf 101716168335497) (lf 101716168335497)) (lf 8120901657) (lf 3293509) (lf 9298239990318203011150)) (node (lf 93694038668630720082395158) (lf 1777873) (lf 3539325) (lf 17248239642)))) (node (node (node (node (lf 1188989886728896521) (lf 141300532297778) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 12416639145) (lf 16980517037) (lf 1144050653250650179)) (node (node (lf 5704687641) (lf 9127362568) (lf 5704687641) (lf 5704687641)) (lf 1468216364308684866) (lf 139654890217658) (lf 7379535384781250838556)) (node (node (lf 86441664369572614550798350) (lf 891795196571336726) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 120410953375891) (lf 3244315) (lf 9150512901047276126260)) (node (node (lf 11879702671) (lf 115455700910130) (lf 11879702671) (lf 11879702671)) (lf 6241869909) (lf 3375457) (lf 88519813251080))) (node (node (node (lf 1155085) (lf 10805379140) (lf 1155085) (lf 1155085)) (lf 1126004373065261210) (lf 1974385) (lf 6641539518842936737816)) (node (node (lf 963857191877664914) (lf 91268860657676) (lf 963857191877664914) (lf 963857191877664914)) (lf 57729259970569) (lf 1153061708849987774) (lf 8043537107742221467678)) (node (node (lf 303139) (lf 10335174682) (lf 303139) (lf 303139)) (lf 14765719765) (lf 3424553) (lf 9298140897932261146678)) (node (node (lf 16174686377) (lf 137452242026566) (lf 16174686377) (lf 16174686377)) (lf 6376087639) (lf 3342697) (lf 88520081833996))) (node (node (node (lf 43431850270731) (lf 1319028) (lf 43431850270731) (lf 43431850270731)) (lf 8523341883) (lf 140204444672215) (lf 7822320290746845429784)) (node (node (lf 32437539397643) (lf 9529753614) (lf 32437539397643) (lf 32437539397643)) (lf 5302181903) (lf 3293443) (lf 8043699237328807100446)) (node (node (lf 12215238823) (lf 4563812388) (lf 12215238823) (lf 12215238823)) (lf 135804116066455) (lf 3522875) (lf 8855365006862502707272)) (node (lf 1540277) (lf 778333) (lf 3449251) (lf 141297310908438))) (node (node (node (lf 82208726765350394861289480) (lf 76974940848136) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1548449) (lf 69827377979499) (lf 9297870667660967264284)) (node (node (lf 981886983952621714) (lf 945833994858676238) (lf 981886983952621714) (lf 981886983952621714)) (lf 7583965201) (lf 3440913) (lf 7379508373079091216430)) (node (node (lf 101166882300040) (lf 11140628518) (lf 101166882300040) (lf 101166882300040)) (lf 16711885013) (lf 3260743) (lf 9371927891819419615318)) (node (lf 135802102669479) (lf 1712289) (lf 1116971880478695440) (lf 10804936740)))) (node (node (node (node (lf 92919001325701) (lf 2105394) (lf 92919001325701) (lf 92919001325701)) (lf 12416524441) (lf 16980222125) (lf 7379400270195359711248)) (node (node (lf 151738242203676) (lf 9127755784) (lf 151738242203676) (lf 151738242203676)) (lf 13826064583) (lf 2072701) (lf 8855274910680699322396)) (node (node (lf 8191075032088930599054) (lf 10067279894) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 119861130453138) (lf 3522845) (lf 9371900851529957670964)) (node (node (lf 105015105872015) (lf 14093533252) (lf 105015105872015) (lf 105015105872015)) (lf 6241820749) (lf 3490145) (lf 10805641224))) (node (node (node (lf 9887797112474236461066) (lf 13288611910) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 4094074925) (lf 1675407239156768852) (lf 8043492068447412797464)) (node (node (lf 1253401) (lf 945832893065084940) (lf 1253401) (lf 1253401)) (lf 114362699792520) (lf 1056881) (lf 7379508364282998194206)) (node (node (lf 1315075283132653602) (lf 108861986488346) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 65426781003847) (lf 3162419) (lf 7896134307331279798330)) (node (node (lf 1378131176279400482) (lf 14093811794) (lf 1378131176279400482) (lf 1378131176279400482)) (lf 8523604055) (lf 3482023) (lf 1125988426924900364))) (node (node (node (lf 9961448981879765196810) (lf 17248993398) (lf 9961448981879765196810) (lf 9961448981879765196810)) (lf 17114325179) (lf 139654621749462) (lf 9372080980121890029592)) (node (node (lf 50029859659787) (lf 1107963581577969678) (lf 50029859659787) (lf 50029859659787)) (lf 122609439662223) (lf 3449251) (lf 9150566932148176764958)) (node (node (lf 22542605918217) (lf 135247849472036) (lf 22542605918217) (lf 22542605918217)) (lf 9076770979996205891734) (lf 3440961) (lf 8043744299713359953998)) (node (lf 34638307680295) (lf 1827033) (lf 3219847) (lf 17248206870))) (node (node (node (lf 79724190736521) (lf 78074452492296) (lf 79724190736521) (lf 79724190736521)) (lf 1450145) (lf 68727732002875) (lf 7379454319987958022172)) (node (node (lf 33537051025421) (lf 693636812966674454) (lf 33537051025421) (lf 33537051025421)) (lf 14027448465) (lf 3178773) (lf 7896134300734210031662)) (node (node (lf 1523886) (lf 11140923430) (lf 1523886) (lf 1523886)) (lf 1794139) (lf 3457357) (lf 9372081028500401651824)) (node (lf 135802505322647) (lf 66528037642281) (lf 981870486714081308) (lf 2105380))))) (node (node (node (node (node (lf 1196164) (lf 1157533967026012198) (lf 1196164) (lf 1196164)) (lf 3825655861) (lf 1621357445551554600) (lf 900818886352986164)) (node (node (lf 7674638256168252833928) (lf 9127100424) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 581699) (lf 67627146502203) (lf 7379481341585722294300)) (node (node (lf 990895282853224588) (lf 82471157006358) (lf 990895282853224588) (lf 990895282853224588)) (lf 1728595) (lf 3277079) (lf 9372062977818008420398)) (node (node (lf 12684992653) (lf 115454224400434) (lf 12684992653) (lf 12684992653)) (lf 138003676356819) (lf 3195219) (lf 1319041))) (node (node (node (lf 900803498022609028) (lf 141304022384690) (lf 900803498022609028) (lf 900803498022609028)) (lf 67624193450011) (lf 8523751503) (lf 8855247882485865283600)) (node (node (lf 47832447049751) (lf 78074720927756) (lf 47832447049751) (lf 47832447049751)) (lf 57729259987013) (lf 8523833463) (lf 8043708243428550230044)) (node (node (lf 270365) (lf 84666959036442) (lf 270365) (lf 270365)) (lf 6241820741) (lf 3309861) (lf 8043618185729653817398)) (node (node (lf 7583703081) (lf 115456506216516) (lf 7583703081) (lf 7583703081)) (lf 14832853197) (lf 3228003) (lf 725157614727577612))) (node (node (node (lf 918820095555379332) (lf 1157562556476244038) (lf 918820095555379332) (lf 918820095555379332)) (lf 12685107373) (lf 69827109511223) (lf 7379508360984463310872)) (node (node (lf 119307280507017) (lf 9396191244) (lf 119307280507017) (lf 119307280507017)) (lf 1495245659191222340) (lf 3162371) (lf 8043600158137004769310)) (node (node (lf 1324083581899038754) (lf 10335715354) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 119311441748119) (lf 3326259) (lf 9298122885732774887482)) (node (node (lf 64324987412517) (lf 16778215528) (lf 64324987412517) (lf 64324987412517)) (lf 17114587355) (lf 3162487) (lf 9529729038))) (node (node (node (lf 113260302041231) (lf 1157562557281550418) (lf 113260302041231) (lf 113260302041231)) (lf 17114325151) (lf 2039929) (lf 7379409283991684235292)) (node (node (lf 10404369013426366930954) (lf 9076689875064563744782) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 122059683840142) (lf 3211529) (lf 7600959370658021179432)) (node (node (lf 57727112224777) (lf 14093533220) (lf 57727112224777) (lf 57727112224777)) (lf 5973401625) (lf 3178821) (lf 9298140911126400680014)) (node (lf 34638307581975) (lf 1810641) (lf 3441021) (lf 88521021358106)))) (node (node (node (node (lf 22541666230281) (lf 141298385092646) (lf 22541666230281) (lf 22541666230281)) (lf 3825541145) (lf 1974477) (lf 1135024762163740707)) (node (node (lf 115459056910483) (lf 9127215112) (lf 115459056910483) (lf 115459056910483)) (lf 1459212463857246274) (lf 139105067032763) (lf 6863008536317934354460)) (node (node (lf 52228882915351) (lf 10066886678) (lf 52228882915351) (lf 52228882915351)) (lf 120410953392339) (lf 3473689) (lf 7896107282434980642868)) (node (node (lf 1433647) (lf 950322) (lf 1433647) (lf 1433647)) (lf 9224371956933029675162) (lf 3359067) (lf 725164211529007112))) (node (node (node (lf 1006739467) (lf 1056836) (lf 1006739467) (lf 1006739467)) (lf 16845873339) (lf 7181295663) (lf 6862891440528599253016)) (node (node (lf 100615985488019) (lf 84671790792716) (lf 100615985488019) (lf 100615985488019)) (lf 57729796874309) (lf 115457138711704186634616894) (lf 9298140883638609985564)) (node (node (lf 1319069) (lf 7305658335394219212826) (lf 1319069) (lf 1319069)) (lf 120960776315090) (lf 3260711) (lf 9150512902146787754038)) (node (node (lf 11879702673) (lf 13288407110) (lf 11879702673) (lf 11879702673)) (lf 14832803997) (lf 3178857) (lf 141296639705100))) (node (node (node (lf 1171471) (lf 1319016) (lf 1171471) (lf 1171471)) (lf 4228341815) (lf 1684415537923153974) (lf 7379517368183718068248)) (node (node (lf 17044376608779) (lf 82472901722126) (lf 17044376608779) (lf 17044376608779)) (lf 120960239378572) (lf 3227907) (lf 9297996769550045495326)) (node (node (lf 100067236446375) (lf 9076743924857162055706) (lf 100067236446375) (lf 100067236446375)) (lf 118211661586583) (lf 3359035) (lf 9298140900131284402234)) (node (lf 12617973941) (lf 17114587343) (lf 3309943) (lf 88520216346638))) (node (node (node (lf 9346855575561) (lf 141304022384744) (lf 9346855575561) (lf 9346855575561)) (lf 1564833) (lf 1153058410315055288) (lf 8043492070646436053020)) (node (node (lf 981871590655615122) (lf 135249460641806) (lf 981871590655615122) (lf 981871590655615122)) (lf 5436448841) (lf 3211535) (lf 9150512894450206359592)) (node (node (lf 828759099802173576) (lf 16778215460) (lf 828759099802173576) (lf 828759099802173576)) (lf 14564384981) (lf 3342661) (lf 9372062995410194464846)) (node (lf 93696104730989123407855654) (lf 2105561) (lf 3359103) (lf 141297579786266)))) (node (node (node (node (lf 1188989886728962057) (lf 409633) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 12416639129) (lf 16174915757) (lf 7379382255796850196496)) (node (node (lf 5704687645) (lf 108860778528776) (lf 5704687645) (lf 5704687645)) (lf 1468220762355195970) (lf 1144052860663316666) (lf 7527109337371195686940)) (node (node (lf 87421577519247) (lf 891795197376643094) (lf 87421577519247) (lf 87421577519247)) (lf 119861130461395) (lf 3293467) (lf 8043735278220454035508)) (node (node (lf 12819226791) (lf 115456506216498) (lf 12819226791) (lf 12819226791)) (lf 6241869901) (lf 3408225) (lf 88519813398536))) (node (node (node (lf 42333143932939) (lf 137449758998596) (lf 42333143932939) (lf 42333143932939)) (lf 4094124077) (lf 13577380161131920359472) (lf 6862900447727854010392)) (node (node (lf 963870386017198226) (lf 7748380185467472363532) (lf 963870386017198226) (lf 963870386017198226)) (lf 114912455614601) (lf 1056895) (lf 6862963501421172195358)) (node (node (lf 319523) (lf 10335322138) (lf 319523) (lf 319523)) (lf 1761367) (lf 3391789) (lf 9372062982216054931510)) (node (node (lf 16174686353) (lf 945864780378947654) (lf 16174686353) (lf 16174686353)) (lf 8523604059) (lf 3244399) (lf 891801246301208588))) (node (node (node (lf 25840603766799) (lf 2105460) (lf 25840603766799) (lf 25840603766799)) (lf 4228309023) (lf 140204444672183) (lf 7896107267041817853976)) (node (node (lf 50029725442059) (lf 91268994875406) (lf 50029725442059) (lf 50029725442059)) (lf 6375989263) (lf 3318163) (lf 8043708244528061857822)) (node (node (lf 1384489) (lf 409636) (lf 1384489) (lf 1384489)) (lf 9076798002144061571270) (lf 3350935) (lf 9150512912042392404040)) (node (lf 12617973941) (lf 778329) (lf 3506553) (lf 88520752922646))) (node (node (node (lf 82209907429036952849072140) (lf 5534662808028219293704) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 2105533) (lf 69827377979483) (lf 9371657643955939688476)) (node (node (lf 1286173) (lf 78073111052302) (lf 1286173) (lf 1286173)) (lf 14027448525) (lf 3457297) (lf 7896026214343152943150)) (node (node (lf 12483674284) (lf 91267250290726) (lf 12483674284) (lf 12483674284)) (lf 14564368537) (lf 3293511) (lf 9298239996915272777818)) (node (lf 135802102669463) (lf 9445732885817342951584) (lf 900803493190197272) (lf 17247387684)))) (node (node (node (node (lf 110511187370117) (lf 141301337702450) (lf 110511187370117) (lf 110511187370117)) (lf 16711622825) (lf 138554572898476) (lf 8043483056850111528976)) (node (node (lf 1237015) (lf 135249057988616) (lf 1237015) (lf 1237015)) (lf 14362935495) (lf 14020102025499227422780) (lf 9150422815860589019164)) (node (node (lf 8191210140627843104918) (lf 135249997512726) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1744981) (lf 3408159) (lf 9150548929844295155764)) (node (node (lf 855780697969049742) (lf 852036) (lf 855780697969049742) (lf 855780697969049742)) (lf 8389369933) (lf 3514795) (lf 9127862280))) (node (node (node (lf 95117487743109) (lf 17248600134) (lf 95117487743109) (lf 95117487743109)) (lf 4094074909) (lf 1675405039931916340) (lf 6641584554839210524696)) (node (node (lf 1677910025) (lf 9395798028) (lf 1677910025) (lf 1677910025)) (lf 118760746303624) (lf 2105599) (lf 7600869293167915466782)) (node (node (lf 1315079681179164706) (lf 891797395594592282) (lf 1315079681179164706) (lf 1315079681179164706)) (lf 47834326425623) (lf 3195187) (lf 8043708259921224646714)) (node (node (lf 1378133375302656034) (lf 135254024044626) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 6375989279) (lf 3178869) (lf 88520215789582))) (node (node (node (lf 9961593105864873598986) (lf 16778535034) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 12819292335) (lf 139654621749430) (lf 6346391615862070296604)) (node (node (lf 50031738740763) (lf 9530015758) (lf 50031738740763) (lf 50031738740763)) (lf 122059751022790) (lf 3482023) (lf 9298140884738121613342)) (node (node (lf 57727112241189) (lf 557092) (lf 57727112241189) (lf 57727112241189)) (lf 9076798002144061472918) (lf 3473729) (lf 8855401038958056620110)) (node (lf 34638307680279) (lf 1827025) (lf 3244411) (lf 1157540563022135318))) (node (node (node (lf 97316511015049) (lf 639585920856735752) (lf 97316511015049) (lf 97316511015049)) (lf 2105521) (lf 68727731871803) (lf 8043537106642709839900)) (node (node (lf 51129237069837) (lf 693636813771980822) (lf 51129237069837) (lf 51129237069837)) (lf 14027432137) (lf 3277077) (lf 8855364992568851546158)) (node (node (lf 1417261) (lf 11141021734) (lf 1417261) (lf 1417261)) (lf 67626072694811) (lf 3539277) (lf 9372081032898448162936)) (node (lf 135801968320663) (lf 62129453998121) (lf 810734798842003486) (lf 17247830052))))))
set_option maxRecDepth 524288 in
private def p16395 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb7c0db882710e2078c39641b7828609c413d820310ba129c0db81cf08561c8c37b41c18ee60702232c4c3097e0fbc1f0827b04e208041ac84648a5b130c25f85730a5a0a643b289d08e470cf439147498e021d6c3a446ff90de1bfc410476b86860a623b4c3f307de0aea3abc28705122102267c033099d1cbe26184bf0e5e279c0e7472f888a112c39746ff8ed21bfa3aac46908a11b9e26286e70eae10041fe87548eaf1314261876b07fe1d5a3b2c33703b211822e6c5b90b99050609a81408bc316e42f0476384f609dc0e684c5098613043b5876d10021c4a39ec4c50986130425f873d0ebe1d943b087630dd60ff423c886e8e571cac3b2401d803a05d2373c4c509861b9a3bfc8470efe21c23e9c2d5107d1dfe19e88668efb04e40e04295850e0a52290c3f9144614823bdc13514591de6425837f0fd91cd61f483e1072202341c547038e06197439a4777894e217239ac4c1039e1c0c23c87348ebb1314260854d0eee11e43a54749850e28644e84747898212fc3b1876508ee1d72383c4c1097e1c1c32e874908ee1d1a398c1cf084e1cc23a2c9d30ad11c1e26084bf0e0e1d123bac13913d91dce50b85468ed308a43f7474384e209ec1018847108a201c3a188148ecf078c40e475b8eb61da4422475b8ece1d6a390c72108c11cb6262872c8dfb10a43b546f7898a12fc37b86fc8e5b27fc39681ce8ee3063c4ff472b8e56111c3b0476990820d043ec4767867a0d0c3ef47018e021f4c40881e510051d6e432833f0fc11d0e2538a2a8e83022408b80ba8e7f022408b80f48e4307644f64705850e276a380c81103c607ac3ea46ff901e1c844ff88208ddf281c0a446ed90ba20fc25f83ef07c21ca43ee835f06861c12373c6ed0dde0fec3734433894e10ca0dbc4c3097e06da37dc4c509861c0437f83fb0df51bde3b284290ebd06de0db873f088e111437b473f897e130c0db81cf08921c12394c11700d51c8e0f1881e8e0f1dcc23c87748b5b16b41fc47038982073c39384770e511976242847f0cb91be6218876908f21d9a218c4c1097e1cfc3a184770e8110ae218842b0a9913c609b8778899f042c02f8003099e13c2182c3e907de0cd413d827703ae130c429885d10621ff442b81cb065211a438d42bf849a041a0dbc6f90e0e1c0a042c305036e021215ec2bd07da0afa083c12f020d1bce122849e8d6306640be465d8eb6130425f84c30efe15341f783e904fe09ec13b81d70d621c8c1fe86f302ea008c19a865d012a1dc23adc4c1097e130c3bf854d0eb60fec358c86b0ffe130425f827b04ee075c0e5872289f3167c27c46a382fe013233bc34f0169146e2cf851a8b7716ec35886a301be19da2ddc77b0da2034c3a844378b7610da3bdc0d901a21b82390c80f10da078c41045d9861e0cb2286c5d50a19153626284bf09821df4261877b04f609dc0e688010e4105c60b8802489eb14342ea84f489c717640f884e30a9915262f885488baf175c288c59f0a2113de1ec850d0baa166226fc4df09ed28be22989f98a7e17262ee85c88fef04d409c87f6902320944fc8810945b0a3c384813e89f7138c27d49d793ae0fe2515c1e3039d168e2d183f89453062c20f4a278012001a411c089000d1ce64f085708e6f007c00347098a4e15b62c9856c839f12fc261873709821ce413d8277039e1c24400c43b10460714400451389c6144a512c021000d288e2ed85a2944309dc1388a0b0469162618684d1800616242dc84d0943f045c07744e58bb6139250ec1e113fd286e1a782a08f5f023400345ef83960502082c12f0209156e2ad826a8ba7138c2d0459d829a080226ec4dd0ba514de2f2853689c313842ce83d88a7314e42de85e88b9717c42f745058bba141228ac5cb0a291eb63d787ad0505046e096811a8a9f17c42a745bb84d616ec2de855e8bbf172c2ef4779940e051a3a9c5a507f1141e29784818b72141a23ac4c1097e11d423e8483090e1de223ac4c1097e11d43a8847b0ea511d624084750e9d15de2c985768a6727cc29544db89b614ca50cc533142f0a6426d857889df177427749ff826e27fc0a545438aee164c29844d38a86134c50ac4d10005284e08480ba94230a641868a0f8ae617742c34a0b898212fc50584928acf0a3c264c5670992131e263800293ef04dc4fb452989b614a2185c289061528364f0858493bb000c4ee814089fb176c27e4a0b87d20f84266838c81cf00c407c80e68e5b10c4214872c93cb04dc4f2458b8b26162a504c5b90b11281e1fc852d0bba1692502c289061a0704501c58b0b2615124f2c191029513360a184c1097e12541118a01103a04dc42e81e3038214fc266852d13ca05224f6c3f913da0702500c4c3097e09ec138845d08be0d4410049ff8a5a133429f81c093fb03e404e41bb826e06ec0a589fb93a614fa4fcc1e10fc127de0f181c08b5316a41fc49f58a7a27ce2ed852093e327bc4f683f893df071c0df49ed8b5227ae2dc8542899f172c26749e980fa01a2383c44b0e0d279e224876e93cb1ff40af885293c7133c00149e18bb6159a4efc4c3097e0d3422e49d993b214b226bc3f90b56135626b84d50005277629085db098d276e14c857313b31334265c4cb0005275e2d289d58bba15ca2d3c5cb0b4d274e2ee852c93a304dc0a549cf827206ea0dec1390379) (q (ReplayFast.packedGroup 6 0x3bc097810307ed163e19283088b0707942b2457d82ba04f22bdc505015913ae27585ce8ae7275c14b4565838e06f22b1c2a7052d158615682968abf055c0a9455d88d210fa2acc4eb07f1155e14b8555941e0c222a8c0ab090228522a6c4d50a8f15140de4535842a0812296c1c90379147e15482968a3b0c8c4b1451783b20552285c1c50a01142619281c90612280c0de4503838e14060de84ff93ea0502276c321061113ae2c58308837306e40a044b789721bca257c2150b390a3e142828e88d712ec2354101824e0402095c4b7095d01d60958074851b0a14146428b850a0a2a09ec13502790a4e1438292852f0a1c14b413f826a04fa03dc12b00f501de0958076818704a4061449f8972127a274c5650aa9139e2b2851c89b3167c2c140038aae000a266c5570a8d13162ab850a8983155c28144b58aae13aa259c5930a2d12c62c98500895b164c27644a38b2613a224ac5bd0af911d62f2859088e317942bd446f8be2163a236c5b90b8111962dc84fe88c317742d844398bba139a219c5db0b7d10ae2ed85ae87f316ac1fc43d98b420f62214c59b07b10fce2cc83d887df165c1ec43e98b2a0f62135c56104d50f862af826a80071364001430985120c22186c289061901e6095807886bf04e44f741bf827206fa0a4c1370291051609b8144828f04dc0a34299850e0a6215fc041057d0d6609a85ee810704cc0414123825a048a08fc12d023d0b9e2628438819704c406540c982620322170c4c308e10a0625f84b484ff130c237427b898611b208ec12d02390486096812084ef12fc2594271897e12c20e7c4c109450216099808482d305a4135855d0baa14d20e0c49d093106de13583d90ba6158a0bbc55904d5052e13585650ac504561fc85a70b6d02be17383df05c101ae0c882d5099d00fe2058432803b088c0bf817a803320fc01f801d098612fc22e8351066e117c0ec828705020fcc1f082710032073c50082230466047c16f806b02ee0a642b985dd0a7e1df440e406b833201aa00cc03f003a280400c84c3097e117419b817710c2102c14382990ae617742d287f707f100661f783e904fe09ec13b827103321ac40a88235011a05d4003801900ca0cd4075831a807f007408a84c3098212fc1f783e1007e073c249845f08ba088c1be81d9066e0d640ff8803101a021e09c8a04807f007426184bf07de0f8401f808706b207fc22f4087803a00fc04384bf098611840ff83e107e60b941f4838b02ee02bc111814b10ce1f8c19f84750ded02be0ec8287015e219c41387e302720cfc0e040af83b20a1c2058775050e130425f881f0faa0cfc50882990ae617742d283f90c1e11dc3084087803a130c25f83ef07c200fc1c781ff06b2117201fc1151015007601f8115098212fc14083f307de0f8413882df1016021c057817710c2124c1c4812110ba10ac1af8315003a214c1f983ef036e053415d86e6836f054413f827b000e06dc0ba80210df610a43b1401d84fe09ec00e442b8ed2214c23284c509861b9c215814d0dee1bec22286fc810f045401f880b07e60f8416f84c1097e021c0bb84ad099a08cc24a44cd807e0fcc1f082df022a202c0438177095a12fc26083e9071a124a256c3ef07c20d5c26284c310e221bc3bf84650ec21bdc3af83fd029a1baa043c3f307c20b7c26084bf07d2021c1c6849310c111d60a6873c815f09fc13d827103320e3c035806902a208140578007003205d2232c72f098612fc395401d800e054c00e80b28857130c25f854d0ede0fec3ac403f88e60f8421583f305be0454405803f02ee052c39a8464807f09ec1388199071e01ac01f80af040910ae08a842b07e60f8416f880b08e609dc1388235010e05dc046846590a61ddc0dbc4c3097e0fcc1f7854d0ede0ff41fd86f1036e1d62218c18b02f505de3e987cc810f09ec138838f0862081201fc28107e609fc0cc806902ee0544003803f0032021a215c3ef07c20d5c239811507d20e2c405842b10ba0cf4425443183321ca2215c3f307c20b7c239827704e21d1c38387d3085608d43e6885d0332129c376438f83320552160c23302f906de51282c0822b04540db8861039f130425f8494836f0454510823310c1045641f81150286280423281b707d20f84239838b07e60b7c0a587d3103a1f3439f83e907c211cc1c584bf0ef21fb43ae8229084e1d420a5c4310cba052a0dbc3e1028628041f982df0eae119426184bf044606dc215881d13fe076422f41b788e609dc13882350446102c09b84c3097e0fe42d285dd0ae614b414c818f03220cdc39487210f81052e26084bf0df1045608a84cd10c221740a1827104f6080c2538767039d04561f783e106ae050c09b84c104fe09ec13881b704060e3c066817d031e067c02787410e021d6c0e7814b0e4a1ccc298825508f208ec2c9822b0a1215442f2851f08ea21143c287d9095a0454056447582861c04138827b04060fbc1f083570eb61314396438f82860fbc1f083570eae282c3a1817d031e1bfc43083e107d2282c1c7814304e209ec10184c5098611d438387030e461fcc432882504520dfc3a6874b07fa13c20dbc3ef07c20d5c0a184c504fe09ec1388203144208cc3a181b7031e067c3a087010eb61cb63988748836f2884119822302860fbc1f083570e8609c413d820307e6) (ReplayFast.packedGroup 6 0x15a44e98575034a003c1078279025a09d404a862103ce196602881cd0d79079e3c0812500ea13e413581e713a11886099812d031e014c032878a8abf00140a280090aea003c2a88279025e09d42af87948b231d0c3c54095850a1b94099812f0006131c2c9856f13e60b14146804b012a05fc0a045758aa209e4097827d0fb205d433e455f839a0714344455184f204cc096812f04fa04c43c880bf001e1f4405985510cce19f40b7814d00ca157c3434551826204b43c880bf0fa202cc0078279026609f404885510dc61af40b7814d00ca1bd42afc0570f7d154613c82750399051613c8133025a04bc13a827d04de1ed42a881450c42199c2ba8798828b15443da8285000a1b9413c8133025a04bc13a827d04de051411187e101da18743d5857501b6196426341458aa21ed4099812f028a18742af80930f6616443818544828b15443da827904ea09f413787d50aea1acc3d887d30d2207640a2852b0cb319643d646b38aa215d43da8279026609d413e826f02621ba43c4802d0f5a1f64359814d0d211ba62a887b5050a1b94374855f0de21f7c2a247a789a61df2378c5910f6519664f089f3051a025409f45918122273a2bac1330262055c007802d0f1115463da8285000a04cc096812f0262185c31886390fa6157c327857503fe1ea42a88337053e1edc19f87bb06320c7c2c886f10ae1164614a8133025a0b4402c80670f4d154637287dd0aa115d6098812f0c6204b431c87e10abe193c3d9865906fa001413c826f040a02d419b80870f760d3c3db82970b2215d23f0c005025a04bc11180d101da1eaa2afc7d303b2157c0028131025a076405987a90fa61ed414286e504f204cc13a827d04de1eb43ec86170c72196405386570bb2195404b813f0a4e1f7e26a87dd80a21d1c3d347d98126024439747d5826604b43ec47d3826604c43e9802d001517661f883eb0bb11966098812d0c72001409780ef0cb2034c3d5420386a2080a3e9c7b1000a04b409887d303b202cc3d481e10f651f4e0ab8133025a04c43e986170c721f543ecc18f00ae01943d347d58f6a09e413a827d04de1eb40a285310a5615b44f9828d012e04fa3e9c1570f6a09e413a827d04de1e6604980910e5e1eb2374c00d04f204cc097827d02621874318800f0cfa1acc3e98691826204bc318812d0cce0014059869101421ea2359c12f025a199c099861d00ca1a1c02b87a68c8700141f88279025a04bc1f5827d026220143cb87f902de057433e86b30c86033c05f80930fce1f5c37480ef0bb202d210dc2b5054e1e62030c2fd00c1084e10d821302a51d9615a8469051a1d9420444f581da0d861d4810686bb08441b680c309ea01e210ac36107ba0d720d6c215035a1f4e0a6817287a70f4c09147cd850a266a3e2c37306de0a7a3e1c3db07ce0b8a3e0c3210f0b0c243bfca0d05191d962b685b28b4b1d942d282e68ef30a741508371058506c60d886790eca0a7200ac4e500291dde19f83088ee70ca4146809b0edf13042b743b3876604123b6c2c3053d1da646c876785aa2622030c1af00c2020a3a4c25f0e911cc6398855c8ecb0c04173476386aa02da25ac4b50add1d860c5804885ef0bdc171421f843e05d23afc25b04e51d7605f801680470dec011475b854e0a32123c17d048e05e21e7c3cf04ed093611680ed049a05ea3acc4a708a5096e0c4822f845e05ea0d9c17904b608540d9475782a208540be825b0ea31d440be40b184c202c41e6c3cd02451d460bc81b38366091c139474f826a04e44ab474b86520a323a4c25b02f91d1e099812d0e87066403246e5827204d43fa467985f606c4173463f81160d4418c4537843e0b821fbc53703010eae1aa82a0874f18fc37280930cf1040e1d383ab0635006600c8102850700641fb427380320a0a0eac1d503a709cc0e9473d85ce06c439dc18502f11326264828c8897112c1864735844605f226ec4dd0dbd1a8606986a08e6700bc26a47318b16170a397c28d0e1204fa35cc28509ad18b633180a30c591a9635286d501a21cea35bc08d071203ba32fc65f0d72036435b472d80fa009a395c23302f5146626f85188e4b055c20446ef826e1bba0b0c161028d1abe00487ae8a4307840de44dd8e9e0344357443b869e0c721f9c1350876148409f411589ba0fca01fc115007d1c8e190828c8e4316a4383c9eb03791c0e2b6828c8b3316641464701831e05e2368c137140e279223bc4770da11bfe221812a8dfb090c0db44c382be051a25fc1cb027d0c16506830880330c1400c89df097e130c22e833708be076440e88570a12212a308c611037d1bee0af813d0a66051a37cc56f0def13341af46f3846610c2378c9e105191bb62aa8298889b11a422645e18bc2122a375c191028d1b9e01984d48b3f167c146465d831605e2308ca030615183e29189d3029117c60c582ce8bdf1ce414a45e584c60482011c023043a032a2eec7c30f8a0fda2edc389011a0c6a202c469080917562c5830c8a2f063c28b45d3867a0a622e0c31f06fa0c6a2dfc1d902a516f618f83188b7307943be45b783c605122d8c321088116be0f181bc8b57173429745a7867a0a5a2d2c2fb05391686184859f85460cdc14f459d866e0a622cdc21904fd1666384813c8b2f0a9c1454595831e27422c9c4c9051516464f5877c8207))) (q (q (ReplayFast.packedGroup 6 0x3c404880d1025a04cc311850901fe0b9403b82510d76093c1b386c6807303c4048850901a203fc1728077025a04bc12886bb049e1b1c09986230472103431480390836197a01cc2f50072060429d84f900f60d9e006800f035a1ad2172c133025a03c404880d10c4604bc25e84b90c521b7c20984150daa012c01d878281ff04cc09680f10122034431183e3025e09bc0d181a90cbe18a420a8569026604b4078809101a2188c0d48629025e068c32f84170daa00ec20a84dd092e11dc21887bc80ef04b4078809101a208e42848125025e09d41f5807707ae0d9c1b686d90a3a115429b85bb0296176423981cf09fd01de09680f101220344284812f00ee082c10886c70a3a115c2dd80fb09ba146427f84b70bc6172c07f83bd0db211642ba40ff8256110c31040fb84ea0fac24d81ce80ef04cc09680f10122034431182390a1204941f0855b04d612542af83f700ee03ec078809101a204b436983d5009e04b4078809101a204cc31183e3025e0fd413782d70dae0b9414d86d9077a16ec13b849908321b5401d82c880ef049404882390ab60fdc0a585ed07c2137c099812d01e2034431183e3025e09bc07f807707aa00e401d865f0d4a107426e849f08e611fa1fbc133025a03c404880d10c4608e409782f105ea1a9431484170cbe00e41fb40ff87c206dc26f80ff00ed18c61fa827d05cd18be1f8827905c1024613a81310ca209e404881d10e1518b624a82c8886f06a417a84368c5304b409786ab01a21b6a310c3f104f209fa28ec0f10a3a1d3226ec0f1025a04bc26e461d93fa13f4263451d825a04bc28e461781e204b409787270d8a034c3474607825a04c400280b489d313a42f640f1825a04bc07887ea8bef0d3418e45df804a1e3a2eec3e304de09da23fc27708ef11dc23f84790dc111de23b86ca8aa313ec2a840fb81f606da2afc4f90abd14de1f8812d041e14dc35a45d987e209e42f9859b8256110c13f445587c609bc22a82808b2304b4097824f04aa1b1c22b85ba8aeb0fc42cd445787c609bc22b82808ae70f8c1378569893209da2afc01105e6154607c807a8a8304b409786cd01a61a7a272c12d025e1392297c12d025e04c431780d30c6d147635680d10db9146606883a30dbd1426096812f026218f40688632822b12ec108836d022a11aa27fc12d025e121423c84dc89cb1a8436744c9867a163a1d4c3a9020912ae14e82a105460cdc3c24301864a147217fc2c306020bfc20f44a985f21db2072c51501c9122e14382a70ae512261bb80ca887306640a8438b8066000a17cc29f05f20a821b4c2fb05cd0c9e50a846513d6027416fc0d9037d0ac60028a1e83370c842ae41958336065413940e9800a03a40264241838a08fe0a0801d037d0806111817a83cf0c8c185409788ca1492028c37d026209bc1f5812f025a04cc13c83e300a20c1c1c6838b03ce1d0c1198819058203b40c7808904021f6c04b880883cf014418383eb07c60e2c1c6872b03161f2401787b882e3050429989d0812f07844e885310a5e162c4f5830d061606f404b862c82df27443be8165831e1cd20b1c223037d05361f583f507c60fc42ee803500120b0c3c582b5008505160e3872e812b0cfc0f08508805b0fc409983f502620aec016405180a204b4097837d10921f2401780330f721fac35b808d0ff6217c07682231032102c3c38125029a0b140a280090f3a20b40e281bf012a151429e85410ada27cc2ef828f051604fc245848906d20c9c158816502c612ac25486fc828b04cc097814500890536099812f009605160bf813b838a025627f81be80a304cc096806700ca0f8c1fa874705be063c096812f1092202406787db012a1ee401887eb011a03b41118050812b033c13c813304fa04c404a800902e1033e0968131011619da04ac7db0ff6202413c827d04de04c43ce816f02ba080440c81e1017e1902028ca1d1031010e1f88133025e0fac09880430c3a185c04983350c51010e0a2800907e20f8c099812d07ea0fac09880950c72053402880430c861d0c2ee4043826204b404a8639025e18c40a2814d019e0144002827904ea010c3f287bf01de154412087d1025a04bc07781310c7209e413785d90cae029c32787470401010e04a81450012010c09d828d0ade130404d81c50f2904ee098812f099218c2021c131025a025431c812f0c6205140a680cf00a209e413a81e7051a15a42b784390982005c04d81a5047e04ec32280430ca60e8417881010a3201da264c27904ea079a0a6c00909ca04c409786310bee1b940a680970991053613c827502620532272c1310bee1b943cb87f9098e139400b816710691546098812f0c6209e40968275016a1764120c65503cf025c0a6c1cd0c8d02560a28009000a154404a8797017e1f5c0a681e7038a204a0f3c131025a02cc0ec86e504f209d440981cd0c0e15320a6c005026204b404a814500121e5c05f87d70166003c2a883f107c609e4099827507ea0fac3218813039a071435e86e300a2053403285dc812b00140a280090aa204b40988575001e157c0498091051a15a44e981e70f1a02cc0ec80950c4209044e8879283cf051400280090aa2157c0488575001e079c3c98095048304cc096859104f204b413a865883cf157c0028145001215440488093051a15bc29481410482) (ReplayFast.packedGroup 6 0x238c1f281cb119e1034146872f0ade15ac0ab84cd1412054c0ec81ff037a132446e440d854e23aa1fbc22308610f963bb83e511d50fa64f989e1086604fc1468401087d0f96153877e87c3149c1ecc54507af0f1c09f43d582820f4e00e835e878f055c2df81bc878316142c689f3076f133412042ed85da0e5619488ec866704d42d6852907810bb617688d5072a235c47684310666088c37c88d8866723ac0af8333066e0d341a788ef076e233a1e0c15d0afa0d74278439591aa0e5446b43b985520a32176c8d711aa23a41ca82ed11da0ee4475856f02be14a407888d887730a3415188cf00f60ccc477833707710bb604f88ed08621974111818f05da23621cac39511c50ef6293813e877323ac0af84690612161c2c2846113e627842198405027a0a3c21e843502fe0b1424e841e876f07ac0a485ab0ea90e66194832311e90e5647582f105c90e062f7828c86d3022c513436782ba15f40a3835d82fe1c021abc3a505050cce14682a3053d0cc64f9853d06bd08060bf8201139d0bd60e3852085e70ccc1f2833085e3063c32e42ed86be27fc29f81e113a6130c46842e5854e130c3a2828c857f07840b7427f82be0a9c397426989b61dd4133c16513a1097e4f989eb047d096619b81d908ce118a117c2230ded061e0c3822e84af08a41bf861084ab02741ac80f70d45094e09c872084a30a242ac423982721622113c13513e104560948114841704e41c54205826a13520f6c2850ef506b63ab81548353002439641a5850e1daa03ac36d00e9068e045843a82e70e8c25b414b84be12ba03bc25d00ed04ae13383d2824b0a1c3e64113875e0afa088c3210b4e0cf42aa40ff856a0a3207dc21d019103c60e2813e81230e74164407983fe055203bc491078e09da03ac21108d500e61f1812d025e09bc07880390b7615a420d817a807301d4078803900ee03640968131025e037c315821106da04cc30c84bb024a12141db825500f219d41cc823b093e17ac2f684e102960bc417a81a30cd219c420b865e80f301dc12a8039076e121403a80f101b204b4098812f01be18ac10881330c3212ec1f8812507ea01e41cb866908261074338865f035208dc21b814b07f617cc333812b084e111415d866b053619b203cc0f1007201dc06c80df012209541db848500ea04b4098812f0c560db407084bb024a01e433383e90b9611bc0958443088a19b407d8307070103ee096812f0bf21b941f883e306ae0a6c335842d09ad02460978133025a186417882f50cd2104c338407980ee095401c83b7090a01d407880d9025a04c409780df0c5608441b681330c3212ec13c812504de004417983e907b2172c289812b0186110c223809f040a198a03bc07501e200e4297821106da12ec0998125025e02441dc80d30c3618c434e81a905ea01dc340807901f60e641cb84e5083a1a5a03cc03901e20244069812f0a5e04cc03c407781e200e403b809101a604bc1ca869901430fc41f5833480f3186c1f883f5022501de099812f007203c404880d30c3618c434e82f5035217ec1dc80dd00ea14bc108836d09761b9409280ff07d20f64270867b0a9213ec088826b047a01dc0508685084a135a03bc07700f10286097803901e2034c2fd80dd00ea14bc10886e504f209f40068173035a13540a186170a8a02840df81ec822301d407880390a5e0db4099812f0122034c30d86310d3a0bd425d83b9024a0f6427d821101fe19ec0d4811104b2095c03c86850c2e00340d64113801a0044161869481ff003c0d280fb80ee0f6427d8078812303c401c852f07e204b409783eb0cca024c19a86c880eb03c401c807501b204b4069862f0d9901d601c80f107e209e4170807480f70d5414f4075825a04bc2a080df0ce500e601c807501e204bc34d81330c3e06a4318862880ef042c08984f7018501d6096812f0072024409780390d3603c4096866f01b617f4372807508e617742dd848309ad01d6098812f007218cc099861f00ea003c33f800d04f209f40ba407587e209e403a8227025e04cc01c861f00ee04b433781310c6609e4137835d013e0284102869280eb04bc09980390c3e01dc03c84f30b9613e434d812d0cde094c098863301e2110c03a851d06ba0284051810f0d261aa4095845b0b7501d603a812f00721a6c096866f04a6049403d80fb04d608dc20d868281f704bc01c869b01e212f4206862880f704c409780390c66082c349845701f501d603b812f00721a6c078812d0cde036c12981330c3e137403d83d5073e01d42b985bb092e03fc128807909e608e42e586fe84a304c409786330266187c2fe86e50022164c41b4239825e00e434d84dd047612e4096866f04a604c431983f104f2049427c826b0422089e13f851c81ff04b40978039012319bc099861f07c60fd4027805905c61a9a03dc4dd00f601d623983e304de04b409780f109ba00e403a869a80f704bc01c869b047612e4096866f04a604c431980f107e209e4092849f0bc617b42e5814b04160844349851d08ae16ec1e0859a80ef04bc01c869b0266187c078827d05ea0bb431483690d4d01d623c82770b7500e607886e5026604b4048850901a2188c30080ff05ca01dc134822704a2164428e836d0072137428c84b70bce17a42f6850d09be01ec2a880c301f20bb4267807480f7)) (q (ReplayFast.packedGroup 6 0x10fc19c833b042212e41cd830705220a1c179899f0b5a11ec0b985e70bd6143427080c30556003415e870c819303544d040af892a10a2053c13909e5029606a890e812b02540ea81c501aa0a4406d818d0af20bd44ba84350a3a02940de853d13e604fc057815705aa054c14a83ff08021c4c38a873d04320fb417040a5813e0a440ec815502a6065c05782d50532029405386490d7e087406483dd0245025604a84871385025606a8521012a12dc4ba858b08b1148606a89c309ca25fc22c857706de0b5428ec43511bd144e22a877c882f04e420b42a5838e109a0c6c1c701b6163425b82a5019a144c0c6897c8a27050c2894519811a2672289c0d5027225d449b843508b211bc46f450992ce022c481450192ce023449444ff89fe023404588fc89ff252c044892289ef247404589bc89d3246c04589ba825304a4046808b11f504a64a180891231049e0938129013101d603a85d701850a964a2808d1375045627b808d011623fa06ac11502720a1c15282a709d2259c4b5808d0652072406a892889d30a9408a82a7090e126e194849a890f26f4046808b128e247427f843789ca25fa06ac28d0ade13042668003013a03540df42a5822a04e400289c312d20ca40e480db090a15bc25883b1051a026c15180bd1376226c0468027128a27f423788c500fa23aa08ac32302720a1c08a82a7051a15bc2b5856d09821334504846d07f2079c15281c9013a06f40df85b1048a093c24380d902e613a411542a5886e25aa08ac9c312d2072419180db078210dc22b856f0b8a13240f38309054a12c4147843f076a0e5c08a809a89ff04e421a845908de23b2100c5270a8a08040a044378646036c21b4171831e05c227dc8d3086a24c225dc329097513e619483e889ef2494044894c89a7071409a828709a5047e1e8811e89e7135424244f185a21672272c14902be137e29589f301e113760e580378652027401b828e89a7135411f44d1806204d40e5861c897b00c400142ed82720a1c176416f8a6215140b743df80660f7a25dc1c913f912de1928776896b0da40f344af86421d6a24ec03109a9126e381848485eb0bd44fd8148892f15140df44918c1e03c2035c28700d5123e215840884d309a42d64485838e08fa241c2c504a9105e0e3841688ff071c0c64477806627741ae84ce847f149c2a2823e829b07140a641c186fa070422041658a4614944e989eb098605940df446f850e1b9a230c15f0a4e14c422dc13d06ba130a22cc1c507c1115e2a28527048105260af814888ab15ec29f4447850e0e2a0a4c1e1029111160fa8154888702f404d44358e8e06ce0cc838f087206cc35844278a52133411f43b782ae009207dc0bf01f5036e29483b6810f161c043850501b602b2212c1e5145d10760ff8152882f16a412f85a2812f025c04d44158392026a1f3c07711c10f7e00183270b1a0c2a1edc167078f08141de43b38136025c25f43b185521d2a18bc529097d04161548321020900a618b83df07ba0aec03e800500510e56154829481f70aa43b94029835203ec014437583960ca404d876f051d0dce1548380802f0c8c0b380bf056a03fc25a801686df0cfc14c4255800a072c12a436981ae027218bc07d13d2019c131811e85db13443bb42e786460b961538105851a1ce408242cd854e057c172835d0b31041619f82968093011402483b102090b2e19b82a084ef0ad40b3872e849704bc0998044839f0dbc19a418d83c205360de85010a7e05fc4e9859502f101de0ea807682070aa43974077872a01da042c58313f21d52040c579052d01de03b83c7031610c432e81b10102235420b8102810319740d884310316001c004808501020fb41ee82e30ef102161f387c30ef1020620a834b010a0cd4165831b083e123c040410384460014046804d058a0a3c2b784cd037e2362026c41f009a092c1d94085800e021414180eb868a1f1418c4085829a1f3a040c24b039d01de1e382ed11aa01dc0458081063a0c6420a83db06ee02d405b81f9024203ac21840818116105c1a3808111d60da421a407785da0f1c46a8077010a0c7418b80050316040c19a82cd075e0132081c3db082e0fc41b98375083a118c0fd865d0326118c22e81f50ebe09da042c417084e0c441b78081884a0cd408183af075a02041738a2881030634025841f0102021221ec27303ea0c3a1edc3db07ba0cd2212c3e707da0cd2187c16d02a501de1e388d5082e01dc187843d062610541b98375083b1074467842511c510f620b8426886f15bc1464077878e235420b8437084e0c4c20a837508ba01dc218443b89a606fa21bc3c711aa0c3e20b830f084d10d615e870d054e0ad443d4427886202bc11187110ed223ac0df85450ada0a3415388e2884b0d0c477441d8e1e1c7c47582a711ca11a4473441b842e0322051c64b01461b0220ac319082a0c7220cc2630245105e0e581c511b510561d28334881b04fc383852481ef03dc02643c785da0f1c474840d11d9104e2b783d78a5213341eb440d91aa072c206856f0a52133409f815702a607640de88d8881b072c147828d058a0a8c14f829d066e10342c28308881b27cc219813f028211040ab817f093a054433c841e87cb071c1eb43c791d20bb446a83e511ca23dc15388db051a07142b7872f099a0f1a1f2c2ed11aa) (ReplayFast.packedGroup 6 0xa402689b881b7018407440c38a7a10cc2ae407380c200ac014891500c200ac0148901009a245a030c061005601cc19d409b82fe1caa039c061131a00ac030809b00660f7c039898f01b606ea04dc0c3013504061d5802300c601e206dc15f01b5026e030839b0135036e03984bf0a5200da061c32307ee01ca05cc13502be0b7204dc06100562432039c95700c301cc1fe80610116022405c802b09fe030c1948073038a126c06d82a30b8a01ec2ae894e80c3030c0398329038a02e401584ff07d214f41af822303aa001424d848501b603dc0be817b05460ad4258856d0b8a104414e809d01360a3c21f8061017a0fec0138627007621ca061c0b900560452039c0b9005608041838323006e121c25584c1099a170c09181c90a5a16c4179809d0136049c0df843f0422093c1b68223074608ec25c817d03aa01cc115847308f21c7413283ce80e7154c2a785110a3605dc061810100e600d40308624824700ac05c8123120d080605c802b043103de00284310316088c0df8545096215b404e80f7051d07b60f9830e821f04e40e48285087502e605c84870b8600dc26684c10056036c191896b12d207242d8843f04ae026c04e81bf04220db406c817303ce179c2c2850d13c203fc06140b9805613a427b8509009b0724194802b01b6121424d856f0b8a12c415782b3056a0a3c21f89fd013602741d0821101860b2424a850e804707fc1aa807b02a6008c05c4037864612da015c02900562594026802b12ae00ac0f0803712d503060f0854c806f1d3c1428329039214b429f85450a7a1414258856d09aa10cc04e809b024e0a3c146803708820e8406082a305de12e412282c9053e15fc238833709ce0fbc056810f0201074e32e851d0861058e0f087a6809b01340158950809b0134015843511aa10d40f6832903aa1d3c046802b02c60a1404f81d30a02255c019810b03920c9c36083130d8507b6015896a81d300a44b240a78392094a026c02b02c6259a015c285040200ac02680e9043a072c19484d10a5e22ec0f680a7111d07b6002807d03da0b143b041ed8652072c002837503da02f41db421d81d200ac0ddc8d9036725cc40c81b281d304d4142804d0066131c27e84d50a4e00ac100832909a2159c24188ba814f057405f83b2809b058c10e802b8402071c0dd8201009a00ac24284b1038e029c0ea845b09360ca4151809d053e035c18a83110e2d029e1428201009a10dc053404d8402071c0dd802b04020134053808d09f5029e100848509620a942b781c702c60a14002849b06520a8c04d80bd017e029c26e83e7086a223439688b6809b0a942b78285000a029c01780e9011a24c43f588af065206b4218818b051e06c4162804c81d30a14053802f054a15bc0b1894311860ca4218818b051e0b14074402b8402071c01581bb050a10dc29d402b8402121425882a50b8a071c0b18029000a11dc04687e909360ca449f82a3056a0fa42ae809b09ca220c29e8941017a24bc0df802b044605ac0bd817d031210f223bc2a50b8a071c01481d505e626dc24d832907d210fc29e83fb037e1c64111841102f5116e14280a687cf0f9c45444378066029a0ddc1e10a0605fc0bd81790446063c0dd4213856a1d72100c98f040213944e1420192fe116c21b8537040210d447641d3825a046c0cb81ac839b074c10981cc81ef0b1407b4201806604d414284d5038a116423b820105a20794150834d130114de22d853b050a00cc09a84d5005211644bc42dd93b21baa16dc2dd05b60a0a22dc947011a10de0b189bc87fb121c22b43f7826a0a1429b4399826a1ae215fc1930879058e1fb8163073223544b58321096e133426d8957086a0afc4a8439987ee058c1cc425184a215b42cf4399873210d41fe8321096e14a426d82a5131a25cc207c15f08b50d761ae813c87fb270c21b898e87330c1c46c839911da095615284b682c709544b5832107ee12dc26682850e9e255c001802f116210c40e4816284ab0c8c09a83f7060e0a1425b84c10a52000c017848701b60bcc0ea85c3131e263445d81cb097e095421f840f07fa1c6201fc40b007d0fde01483f712ca14ec4d784e513110fde1428029131225944d889af0642071c05383e9005e14f446083f706bd155601888a68aa305fc2a0c18f0df514ee01488e3086a25e221ec197087914de00184b68a5f01dc452452b8ada1212290c1790a3b088c3b844eb86820794275875489e7162c2e742b986920ae414f44b78b1a15bc07d448786460aae2b6858b01f71684146409583c22792014c029012a255a014c02901f602541ef40fb805202544c28095064624344c6898f054e12bc0e5856b04fe1cbc504897302ae13240a981ff132100a61558487012a0874066809f026a0a44143898f130a072c153832901f60a341c084d1111e15bc16888bb088e00a446c4487812a2632155c0950556261223dc325061510a616a88d487bf24341cdc08b13150cee486808912690af648580891265087610e898a85570b9c4c6421d811a24d206ac1e109aa05ba04ac0d5012a257a10cc219011a022c47c421992560224482418d846205f2091c0891259032609c83de812b03540648095014b022c4ce4095812a0292064c1c508ae12c409380db0b8a0f0404a80d50272032419281d50136027418583090882)))) (q (q (q (ReplayFast.packedGroup 6 0xb9c022802d006a0fc413c827d058605d41708869066a075c021402d87ea0fac01c802d059d006601c83f107c604cc096812f07ea0fac16782e7003200140224039905a00e402587eb025a04bc11980d280970a14025803106fe1454032803100221f2407c810b01c60a94068404b826604bc02587b881a3042c072837e807304b40978039105a034411180d3805603b2068c82d007203440288819050a0b7c2a283f9037d0346096812f005603ba01cc3e304ea0fac1378235072200e2016c00901a200b2025c18b00950346173824a802300443ed4065826604b43a18809026604b403280110fb6213c0c787fb0df605fc40c80cf83c20a02050c03105bd011e4e88543052d00b6099812f0012011a008c0111031009e4ea831280230044067883b07ea0fc400880cf057600b4013821b0142014404580d0804f04cc098802681a304b40988103016900b6099812d01be1d0c09681310022022c05981d90142181c19b8051019e06e4016815701a2034a0dcc28704360ad40dc87c884070b7c2a340a18022022c050831a83a3071420640d38f7e034c20641b987de0a4a081c33701c30a1c04040df8022022c13c812d04de04c430382030165034e0e287be81a30fbc17640938642040a01dc2df01c1004601d83f701120044096812f026202cc05a81d9066e06f42a2858b061a0df4077403b84ea09e40e883eb07e20cbc00883e3026604c401d87f103920c94312864b0fca0e3401c8223037e151429e858b13e60c2409f833702ae003c30385de807700441fb827504f207441f583f1065e0a24096812f0076024c33080d101be03740dc40d187c604bc1f5838d0d19024e1f1812d07d604c4049863501a60e34326403b825a04bc34586c101a603443084011825a04c400881d907f602ca008c83307e209e4099812f04ea0fac09888630656074429681c90652151434586250c9615b4147828d00760a8c00887bb0f42002401343fb805620ca040c00301010fe640c83f78392215210dc3f7043620a21fbc21b106a0ab43cb43ef85aa20ea1d3c295056b000c2bc41d784f209d40eb812f02620ad43c887a50652072c38d8401074d04ee111813a87670a1419483b287cf1d3c39941818e9e060206dc74f01b509963a7826481d31d3c074438b8e9e0e2a1eec74f13b90f3e3a7846e876f1d3c22343b38e9e159a06cc74f01b10e8e3a7848a87431d3c26b403f8e9e00fa1c7c74f09950e0e3a784c686ff1d3c4f143718e9e28521aec74f0b590d663a785a886771d3c2d143138e9e1d4a001c74f00050c463a784ce85db1d3c38242e787ea0fac2f842df8e9e135210dc21b0f460aa442142a586fa088c01c425189c611aa122c74f0ade15ac2b684cd08da0fe40df847d0881047613080b70239090e1f784750705060614484d482e70c9425f835913fa027422081a10486060429c817284730b7c1854215925225bc1bf896682df064c39d411f842a0d6c1b8829c80d3019408f806882730de413d4137878a0a0a070c53113c901ae09b806a81b30a1c26a408781b20b9c04380d9050a04e4475803301c104e6122819d1389021e06c808712f9036606c8285074204e421a88ed02de235209cc139044605f40c7823904832544128897e847307844e884db006d04e609c8321096e1334152835d0ef904e64bf81e10676074c46340d9827226bc4d980d9136104e64b28285047204e40198a1513d6131c4f98240847308e40ce88e2847325941c789b0833b06643a384450339058e18989fc810f0a1404340e186460bb2043c33f03c2058c04380e101ba144a0b1c1e1067e04e450a82390622058a060c13901810e861058036873707140de42598642071c21f830904b206f20cec439033206743a8438f88fe25e21aec1e112a10cee142803102c50c4e23284b10a4a0c4a193c3210aad0c563a783f88627151412043118902037c0564245867e0794122808701c2037422a85b8810f0cfc043830c85bb1d3c16e40d5826e0352115c54f04550c3e2168452833b07ec0ce815485bb0a1425e42c9871e10e43a485348567274c4f9840e845b00bc45d4189831208b40bd42018e9e0802138c3cb04e105360f1814c850314840bd426988162702133c0c30a590996142849c84bb057c12a425784ce27da12ac25513ee088c0bd817d02fe063c09e85330b6d095629f853d13a627cc1ae85b684a30c8412a42458682079409c8a15047212044f580ad01be16e206dc40b01b505be190816f096d08fe1908764837306e424b421d881625ba10cc1e1042307140de84cd006d08061428003006d06ee01988e8837304e426a41638272058a0b7c1c707ad03ee19080fa821f04e40874135838a0f5c01b41278112008a091c56d01fd025e04b813e822b136c294840e821f0f5c2d6410186fa1752074c033021603a450a40f783722742074c4810159036e2d485cd0eb1036619084ea81af0be425483dd05c501ce3a7807280f304dc134407386460a1412883f880c30974140404d83c605ba011c02300f204041d583d10bc900ae030804d005200ac044893c805700a4030802b12250136014804d00c22622026c061005201cc045804d1362036c4db81c9065208fc1e084b103ce027406b80d9021d0136039808b01b607140308029009a0c8c22b84b113fa03dc460404d80c2) (ReplayFast.packedGroup 6 0x4dc4c2400180020a140928259069a268c1a7890f06960a5c19b80511342267c13d84690c160a7406882fb05fa09d446f86130bea02b430483ff00ae180c0a58604801f0a144d289a1024a09641a689a3052e09c4253846904f61852000c125050a09641a7890f069a268c13a829b05460d2c14b83371342003c44a82b7133e04e40288469015a1d541c9860d015604242e785c7017a12b421584090806055c10782eb034e009400085f500b2019a000c285117e01b400d8001009e016c041860480030efc142882b105e0964000828705b21ebc2c084d9126e11c408682c704d603f401e4025850a096400487af004a24dc03e810b11bd003e142812504b20d3c487834d134609d414b8337001a0b0c14289a10546268c181899f027211a43aa80ab0bea171c007848e84eb0a140f2898480cf019c46f40ab815609d42284297850a0a240928345133906be1a081cb064a1cc42c740ef858209340d740d381de034a130c9571252259c043890284b30a244ce407f8096032c03f806883af023c2bb856d03ae0a5a057c0af117508ee27684f30ea902be11d88be812315bc2bc82a7052a0a5c2cb828d07760ba4048839d06c602ba11dc8c7116223140e3823b0aca13e429e423b918a22c40e384f9057a2314458823b02be055c0ec8153116614f42c2826103ca22e412b88b70562170c12c4261857a2314458823b02be055c0a988b3115606e445b826101f508ee19488c511620b1415781c7027e14944f5835f08da149c2b68285051e10fc220823b07e611f41cf849f0c5a17a2162c1c7027e149c2b6874a857b231414182618a5622c212bc08f04950946151807a84730aa439141f9887e093c1068250839b149c298836683830cc4162412b85aa069208dc1e304ad029611180a481930a2406440a583820c2a051c15f0255023e171802b04720b9c051832f0146023c11c82e7014a00cc01589a7011a24e2052c301038a07e40e280a3011e08e4173802b134e023404589391222042c0328197023607342ff40a38602023c015851905b60b8c05280a305ea00ac4ba40a585c6072c051802b126e075411c82e7013e00cc08580a503f30e0c16f89f307b102962ff82610236098c0aa40a3811e00ac052802b121d023e015830d0656023c16d80a3013e022406f82bd127624e4493817383920c942ae83d70b89028e015890f0056257c171832b05b605cc19284eb060e0bcc0e4802b061a08e40ea83d70b1a1714184843f066e119c14f80a3134505ce01589a0811f0c0419582e3051207141eb835d081608e417380330512023c0ab812b825603c2047c1c507ae17140668307011e00ac0a9815103b207e40f981bd0a8a14f425889f302e626ac0c9825b00950cae171823905ce00ac195832f9352258c4bb819102be0cb626f84c2865708e4173802b065614b429f89d313ca25d2195c1d9064a0724015832b0b1a1714184843f066e119c224846313450cae0e4802b084e257a186c02b0052266a11cc2e30056257c015830d047224da186c02b01122614487830d060300ac4af4239805608e44ce808b121e0c0416d4317886a25d211cc2db038a00ac21a842712ea16340af80f104722682186c2db00560c0621a897505ea2682173c02b11bd04ae102852681470cdc22e84630256028c1bd841a85c700ac4c2426183aa17fc130811a85c3065c02542398a4a27ac29384b1064a027611c809c85b700ac4cf42c5838e0b12167c0ab0a0e2742162c167027d049e14383a681870c9406140df824e037a0d8c1b102a10afe19f83a285770c94194898680eb07840f18074845707840e841fb845605da030c3cb00c106160c2804a83eb07ec0fa804a856b15bc0eb42b18ada162c07d42a580fa01a2089c113000d07be13183cc81df059c07741c389c206dc2a581c303dd0a4e0e5855d02be0c5c2e24283854e1d2a13ec289067506e604581b884f30a9c0eb856284930f440318418818f022c1a380c7016d041e0b5873f0492041a056c755015a09d626285d0804f0a9c01342738e5213c43a04081850e0a9c040426f800a092e1a68044846b102c18a421b88261d2a061c1c9018616ba10bc72b0aa20b020ffc423080d075e19b85bd0519044e2ed83890e5608cc08980f283730d3c02241af8326012a0d6c43f08660cea0cac195123e0d3c4d94195869a0d444894045808a0c72041c1af010505b61e282e282430f24090416b8562208a09bc4250b7104ce2f0835882630d4c1504027804e0a52097c1410e120a3208ec11d024104b61808961065225c2081c1c5131d03be0e281cb133103ae1e282a0803302d405d8377003103960f089d10a0e02b206fc1ff06aa037a071c40b0da1037e14f8153000e0084254837908c503760b5816d0095034e0e281cb1125004600882be81a3004416d40cb80220652032c01103590146008828280970044139404580220a841e282f9063203ac1ab40438b9e16cc23480430842101420181570546054c14f81d9066e1d52021c4690b9e16cc226844f066e076414f815305461c9201cc9e1067500b600883a5065a0d3417c81370541006610b80ca802300b4022805100321e7441683eb00720fc40218335058a00440968131065202fc1ba865b0c7603743f24045808620b401c82c50765010e1f583f500720b3c099812f105a)) (q (ReplayFast.packedGroup 6 0x9543978251023505660af81c50646095439782511191026e0e283230135052605a815d038a0c8c12a872f04a22712013c1c5064609da00bc027131a086410b806d0062005c4c240b5918a289c44d4017802e039a013c027131a26141668321131d028e132806c804f2624013898d130a039c08a83230ade03fa013c90d01222634051815f000e2614447832302920d5403d83ab0546007c2cc80b502fe009a0a4c3070291028e10b806d0062028a0a4c991130a040c149898e82430c944d0411b913e289c46440e781ce223a05cc5270a62151405c89ce820f00c445d410385760c8c4cb40f782d60ebc08340e7944e22ea04dc13f0e5e149c15184b1088606a202bc1cd013615b402b40c1838a142c0de817f0a8a05ec25884b3044627f42e080e68173088c0bd817d02fe063c07b40a38302073204dc2b30a3d0246047801880b300bc45f403b838a0c8c01685270a8a03c40a0815b02b200ea016c56d0b160a3c1468309005a0c2a01dc1bd037e07740fd40258a4e0092016c3b5072e0d941778242804b026c0a04019803201b40a1823305821cac37981890356067c13180588033023c012803b003200b447588df022a0b342bc831f0509015e19b85bd077100b601d887d11d623640518a270579006601d8025005a238c00680cd0032233c47584e511b100660d1834f070e0c6402b8019091209b4090402d80760094016887b10f221fc27281b910ed00b601d88e30076009401688ef11b207140f1840d02be23aa01dc03b0066024408885270172057407840b98146226a04cc4db099a046a01dc091004a00ec04c409d838a080a04cc033041e274c04e8099005a244c0a489ae813302640e280c0813b00cc0dc80b9135d0266155891e812308dc4c6402d8bee0d3415c802d0631017e45f8a2711290096012805f11d623640518031022a1f2c3e3809111bd01ae0ec81f703fa0a040c1804a80bf009401dc033041e13bc16a819100d602e401d82ed00be246c0ec83371425009604e81bb004a08644794025813a026451380250319027604e80990862088c47588d9144e21f40e088ec813b026401981810a8a10c411b8223131a0d7c4e14025828605740124099813a22fc04e88df013a0af44cd82270a8a26140eb84fd01f2071404c80c1040616bc05e890f03b21d8c4d1409d857a027408188bd01462332081c2bd1316028c14f409d857a06b450481d709fa04442a2810311760c8c0e2809c8207075c27e83230422040c4fe42bd8066155200ac01503ad01e60f18078856f096c02580cb0e750ace2bb81cc855f0da423d42ab838a078c10141ff83fe0a5200ec1110a8a071c00e835e853f06b423281c513fa0ca44e64259806203520c6c03304b101fe03f80cb031900ee019803a809b0444026425f8062086212cc2590dd508de0198219822211820fdc23703f5018605e806082cb05940e2825f0335007600e82188537071c1444297832e0372144c20507c10a1e06c83e0850b0c6419b8560821b0714086427f83b2051213dc1e5040509d6088852684e327540a8426b863e18fa133c1c501a10966088853080c705441598164804f018c0bc40018002009a051c0010145094e00083c6848b00041ed4235800208d2099c0010265038e00080e284070004101423b80020912050c0010141089e00083e681ab000406a40c18002030203cc00100f1036e00080da8173000405c40e9800203a2053c001014d086e000838a843300041ee421180021342105c001041500fe000803e840b0004102420f80020e3a0ebc001070506b60008370834f00041ae419b80020d620b2c00106750586000831482a3000418940038002000a0a5c0010621051600087748273000420b407586da01d209bc0010665044600082de81fb00041134083864a0724133406d926e01b44a38321125203f4088893d0106251415382e511f610740ab81451269044609c894681fb01b449b8929129204440ec894701fa24f419e823b128903f64a3894900da251415885c301fa066a088c937125201b40a58157128e04dc49e8111054e25120a5c153010504de0368137126904e603680830562149c2a283e5126904de19081c705560ef2092c00102a2054c0c781d9007e036c16882ca823b057c0e2816501e1020e498808300da24dc494811d127a251c19081cb04fe251208ec93700da00ac49a81c506460864108803711f6076426084430ec5043e00086ee81570aa40884039800200e41d8406d80da24f401480aa821b000408740ab926a250c49480ab00da24f418c831f128a071449b827f054e24c4209828c810725244948083126102ae055893681fb071c49a40ab928e01b449e8945066e02aa068c00104a502b60eb83e081570a9c2b1857113c21d2a04bc0010359020e0a6893480db01b449b403b800200ea036c935125225144a1806d01060a7c1518947038e086a041c94512520cdc1a7834d11f625240f28085128d01b6498894705ea06e447d406781fe1d140b04061838a025a02dc1e303c2247a02cc4f501e9015e08e80b480a300041d0404f85420be401ec16d0639009644688a302be2222000c285050e266c0008289133a023c022401b85ee0a72007c49900c2124a000c285133e003c0008285024a09641a689a3069e243c19b83850942124c24c84a50446) (ReplayFast.packedGroup 6 0x2f43b18902807b25a4061896a803300d400f83fd004601b401a80191346267c0af84e503a2243c0ec807b01121cdc3b14019803200d200fc005133a259c0158007007a26fc4dd800502be13940e8801f123100f60e28005002e27040f1840b01a100d6027802300da023c01e8053006a268c09a896c807b008c036804f00a601940cb818901ba054c0ec803d12d2020c4b5403d826a00f44cf4053848225d2027c02300da00144bd8967000a267400889bf009e10d4474404f800a00ac51388c3005e071413d891902de0624022c1ed05c2019201ac435006900460c4801100c900d603280df0022093420c82490261008e01a8023130a00ac51388bb05ba16342b780fb131d00fe20589928077033410a896f007625b201ec173134100ee114819b141205142258132804700d40478023007600f401f896b0642289c45884b7098212ea01fc035004600ec4af803d811e289c01e803f064212dc16e80ae807f023c51388c70062080201ec0170816269201dc03d0076023c51380af00620e6201dc08f001a0584050805e804700d401d802312a225d4010897f0642071c158897d07d215142e18585014a0d7a011c03f006a0334002895f12d20984011896b12da0ac4021403f806a04d4047800d00be00c414d89a0807700ec01ec03500e6257a01dc035021a25d40b082b112fd00d6002898b133a00ac01a840b1382289c4b389bd1186005c0e38031051225ea01ac005005605845138265118500664cf898504ba257a002c1b90009004e4be888b12a225d40098276800b095c00c8957000a006400b8993131a00762058062800b00640d980048033007400c891f03c227144b6801702be272c205810e803b006400282c91301006600c81e3003a0264140817f034e142c10e4019800a0b2400c40218816260a00ec01d0042001421a809c8043005c0f1806100da074c12c88b0803b001421a801980322424002843503ca25444be81c5037a14f4034897e80330c5c0024013838a0232004c0d70541001600e88d90012007404d8005006a2432004c01d013609bc002899112ae00244b98019013e264a004c09b003a255c1378991130a00840368061132604940ab8235022208d4251822d0012223c009805500a600fa010c817103609bc4c880050066042c10d820f03ae15bc277850513e6011419b80e9012202a40ec81e903b60b4416b82d302a6055414e8157031e0a8c0108253027a0174145828d111e08f4038839d06d606da00ec01d11aa007404d8005007600d4467403b803a026c0028045066e09bc47781e511da0214475401d8136007401d81b9120500ee137896d03ca001401d896f01b60cdc022403b800a0184022807500d9007604d826f000a007400c803b01c600d402d403b829a272a00ec03b003a06e4484401d8172007401e8920803b06e4030806d0066007448e403b813609bc027898103ca02544c1806100da00cc01d404f8136013c05a80b98816043205ac26f000a272c4e381e5008a0cdc04289c8809f09bc0028045066e013c051c06100d9013e019810b04160244074820f0ade0b4416b82d303b207940ef84ef0a0a0a740a981551346216c42c80a90546055c010818f051a0a2c129889f00ba0e741b58071009d027e0f580e2812b102c133403b813e0444298803b12ae02544a8403b802e260401d8972813f235c00b88d4813b240c00b89088137023c003409181d2145c0a5408d8392254a03fc12302c101f60e58276807b286c1a782f9011600f203ac33701d101a60e584f880af0f0c075404f840e070a024c20d00e900ee0f2809c806b0d3c0274017802e00ec4dd8061012200ec00b89bb006a01b4024807d038a01a40ec81e103c6246c4e2808d08ca06b401880b500ae267a034c1c5092201a40ae8031016901f64d7824b029a2712024c0050116246c0f081c50922057444d8069006223140c3807d00fe0124136817f02e20a92046c3510c7e02dc18f844280d3044405c4061811a044a01dc09b007600d4034809f02be03c429189d504ba12440ec8061066e06541a885631345018618c80b7063e018204fc035022601b40af80f10a46274c293809f098501a600b815f006a03c429189d30a4e130c10b818f00da0284034409b807600d400b812902be03c429189d30a4e026c0458147013f02840c7865d1159026e0af81470142063c034c65d118500ee2728035931a00ec01a8091013602340368219020e1184251808d02be001404f80690146223a034c18700fa01fc024826d02fe15040344013817e004a01dc98d006a00ec0af80e7039a128c051c213130900ee04d898d0226097c0364035802e0f7c486803b0136263401a89851176015c513888e806b024401a825f00da0e2407b85da8137005c4c5403b802e262c48681b91311005e0478016803f076400f4017802e00ec08e899e8077026c01d815f054e118408a85770b6a07fc0d3403b802e11cc428884d038a0c8c22b803b0962162c25a81108137005c0a4815f014600d404d8a27038a0c8c27282770235026e051814902be024400b81c50646026c13b88968147052400b80a3118213940ac88ac8147028c0a4401f80f6007c3b140a388c2085c0514149802e26bc0ad8149016a246c0ae822a82b72134428801708e6071419181630075046e44081c50646))) (q (q (ReplayFast.packedGroup 6 0x23b447581c7082612ba004c8df0003002400182910ed2006c4c28001003200fa000c00113190066379822d0031006e004800300da00cc1488769130a006601c812680130064001800909a600cc00d4019803a000c00484590aee162c1e7806d02de0624011804503ea00644df812b1231006619187770031007600e80028047054c14b8154803b115c06c83cf00b201b401586f31349006e017806d0d5e018401588ca8013002446c801b003a000c0048291111e26141548767005a0e042bb831f0bb600fc0b0401d8012223c001898505221d9c1ca857113c200c200ac165081623c2004c0150012006c4768061004e23c200ac01500060b54004801b00c2007407e8161044610c401d401d8816269400e832907010056004801b00c2272444e8003081605444ea802d134100260018009028623a4476887d006e237a004c003003600540048023133a226413482710059008e0a181c70046149c2a283d480470b540e385770ada008c14a836f003a102c13e80fd01a227cc1278225028204fc0d0820903e2010c2a4882b105e05da004c0250aee0b5414a8009133a00b444c40098ada11cc066800904720ab44cf4009912a1e7c3cd8008802b00544d0889d0de62724014802c802b050c00a803d01b200940204043806e22543cf879b095e05a2020c20f13aa0b5414a80510816007201ec02f00b221d401b88c2804b071c012403b85aa15dc0888295005e01641548874802b22744638015138500de15481c7012608e4190810501561f040b3856f0ad60ce4266846d06be07e42b24031931e262c11c8984803701b400d88d90006006c44783b70af200b44c24015855a0052016c2d5072900a62058270804f102c09c401d91420aa44d2401b8036000c01381c500da00740dd887d11be0aa4056402780da006c00e88ed038a0c9422b84b10b160aba00dc00300da0f3c22b40198046247a001c01f003226240158019000626d200cc019000a262c00d80110032009c447898d08160c8c03f40278032261200dc003132600660028003003202e44e040198006006200ac1670029006609a80b913490056017806f00290026190802c8007000c00c82e2800700644c4801911b200440028003130e259c4ca8891020601f44cb40038022009c0048337000601b4379816f045a255c13a801a800700cc001858d0612263c1908984803700241a98349006e096c0fa815302ae087c09e845f02fe05ec246841f05fe006a013c011004e01b41608233001200c401d81f302a6055c014895912aa22144ad823f12b900ee00281ef01ea015c08f835b07da05b2018c2c10326065c07781750162054a014c01100120cdc3958233005205fc0038041006203cc0808526804f255c019898d131e2644102804300a10066047801f0076006401e800510fa237c474802711d500f601d8019003a00cc003806d0de6002a01dc99b007611cc0e2803d135a20e441e88e3064603240168456807b071405188e3112e00cc12289ae8077238c01d8a27118100ee017801c80730a9c4c6403586460482018c13d01a60502015c40b02c9007e0068035006200ac00f8967110e25a44af800906460cdc18280fe806f06c40da85a4805710d44b3888712a2257c0158323005225a41788066806b00144b240318022007a014c00b000d007e4b2800d805200344af8957003e00d44a880610062289c4438969006e05e414080cf031e078c481806704d625b2018c06d116200c4026896d00720c7c31f80d5120500e616e856f0eb625a201ac06100da00e446a8429006600d4093403980c206644b48179006f0a9c036818b116200c416e82b5010100c601e806c801b00c44ab895f086a087401c800d12de25ac4a881c90652058411d80a7012e12c41418036807325ac01c8886803f257c0158967003e10a44af804b070200d61538968806310a44af821d000225a200fc96712ae257c00f833f010e01b401882c1031e08cc358895103c2039402382cf02120a8c15480bd049a03d4076888703520d82018c95f003e087415f8968803f007c01a8903033a257c4a8803104b6012401d804b0dda0cdc05d80b702320adc0628373110d012e190896a807706744a8825b009210bc4b482a700760cdc05d80b702320adc0628887025a019a01dc32712d500c60ce895112be00c4036816104ca22c40c3806b0cba032c01d8337016e08842314035803e00d4481404983b207dc0fe8185050100d610e895f02c2162c018821503cd00c60b08577022e093401880cb02fa09cc111827e8063045c0fb874101660cdc062851f110d007e01a801f006225b44a8833d03c602642bc85d1061e0a62018c96d00f2254200fc90303320b0403680310cba007a01dc3a312d100d610e8903007625bc4b6895103c602642e88034807706643588223028a05840ec857704e600ec03640318d6208c40cc824701ba053c0f982b6803f012444388b112d200c400f4049867a25b201ec0311161003e18e831b001e0eb40e740378092105201ac33d0eb1008e16a85d2803f0ab4070401d838a0a22008c019002225cc4c6801912ae005c00e8992802300644c68019004601b44ab8005131600440b78189132201940cb804b03da24340d7898e803300d400f801912be00f44b68323005600dc26084cd12d614b420a81d903c2) (ReplayFast.packedGroup 3 0x140ce8000800b25cc002897912ea25f415381c512fe0ca4034812f0a7a0f4a003c00312e6000c0038005802200144bd80350025001e001816512f22604003890903ca002c29f839a80170d0c4ea85c9061e0692003c003130225e4003897b078213244bf400780060594010806100da022c4bc8975001e0e14003825b075225fc0ea800d1116002c1d88431045e15ba006c97512fe0ca404581c5144e22d407c80c10d1607640638334800710d400140098ade15e413c400380060034000c00111b2002400080148013000446c800900c20004001806d11be23b403b81c7057a0a1a004c00111b20024000800311d2)) (q (ReplayFast.packedGroup 2 0x1e00280071312007c00580071316263400480008017001c4c24009822a0022002c01f002200040018005111d00260478008800f007c001c00302c9001609b8003800a000c20589c68007000c0028021007e08740af8007031e0cb2003c005043a00fc0bc817f027605f2002c001002e007a000c01f000e) (ReplayFast.packedGroup 0 0x3e001c002800100062612000c0010646000c4c482cd1319)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16395 : (runProg 6 (evenMask 217) (s16395,get4 s16395 0) p16395).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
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
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h37 h50 h51 h55 h57 h67 h69 h74 h85 h89 h101 h114 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u118 (R u114 (R u113 Z2549 113) 114) 118)
  have u122 := (R u118 (R u114 (R u113 Z2553 113) 114) 118)
  have u98 := (R u118 (R u114 (R u113 Z2554 113) 114) 118)
  have u82 := (R u118 (R u114 (R u113 Z2555 113) 114) 118)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s16395 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z6392 u82 82) u122 122),(R u1 Z14 1),(R u1 Z14 1)⟩,(R Z1407 u89 89),Z2648,Z4235⟩,⟨⟨Z391,(R (R Z6771 u37 37) u101 101),Z391,Z391⟩,(R u96 Z1657 96),Z3119,Z5091⟩,⟨⟨Z695,(R Z7311 u82 82),Z695,Z695⟩,(R u112 Z2073 112),Z3418,Z5563⟩,⟨⟨(R (R Z1119 u21 21) u54 54),(R (R Z7610 u37 37) u101 101),(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,(R Z2316 u37 37),Z3682,Z5875⟩⟩,⟨⟨⟨Z183,(R (R Z6512 u89 89) u116 116),Z183,Z183⟩,(R u96 Z1458 96),(R u55 Z2789 55),Z4774⟩,⟨⟨Z518,(R (R Z6862 u37 37) u101 101),Z518,Z518⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),(R u118 Z3192 118),Z5146⟩,⟨⟨Z774,(R (R Z7376 u37 37) u101 101),Z774,Z774⟩,Z2144,Z3488,Z5649⟩,⟨⟨(R u32 Z1212 32),(R (R (R (R Z7745 u37 37) u98 98) u101 101) u122 122),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u48 Z2363 48),Z3764,Z6002⟩⟩,⟨⟨⟨Z290,Z6576,Z290,Z290⟩,(R u32 Z1533 32),(R (R Z2971 u50 50) u57 57),Z4940⟩,⟨⟨(R u10 Z569 10),(R (R Z7001 u37 37) u101 101),(R u10 Z569 10),(R u10 Z569 10)⟩,(R Z1869 u116 116),(R u112 (R u96 Z3306 96) 112),Z5240⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z7459,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,Z2205,Z3557,Z5730⟩,⟨⟨(R (R Z1280 u9 9) u57 57),(R (R Z7802 u37 37) u101 101),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,(R u48 Z2411 48),Z3847,(R Z6128 u89 89)⟩⟩,⟨⟨⟨Z336,(R (R Z6628 u37 37) u101 101),Z336,Z336⟩,(R u96 Z1604 96),(R Z3048 u121 121),Z5060⟩,⟨⟨Z638,(R Z7130 u98 98),Z638,Z638⟩,(R (R Z2026 u101 101) u119 119),Z3337,Z5306⟩,⟨⟨Z999,(R (R Z7524 u82 82) u98 98),Z999,Z999⟩,Z2241,Z3618,Z5825⟩,⟨Z1374,(R u112 Z2475 112),Z3870,Z6288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z6418 u37 37) u101 101),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u32 Z1418 32),(R (R Z2652 u50 50) u51 51),Z4503⟩,⟨⟨(R u65 Z443 65),(R Z6799 u82 82),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u49 (R u1 Z1679 1) 49),(R Z3130 u57 57),Z5117⟩,⟨⟨Z724,(R (R Z7324 u37 37) u101 101),Z724,Z724⟩,(R (R Z2107 u9 9) u57 57),Z3428,Z5597⟩,⟨⟨(R u118 (R u85 Z1130 85) 118),(R (R (R Z7697 u37 37) u89 89) u101 101),(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,Z2340,Z3703,Z5954⟩⟩,⟨⟨⟨(R Z190 u67 67),(R Z6534 u98 98),(R Z190 u67 67),(R Z190 u67 67)⟩,Z1485,(R u55 Z2796 55),Z4861⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z6894,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,Z1822,(R u55 Z3225 55),Z5178⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z7403 u37 37) u82 82) u101 101),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u10 Z2156 10),Z3496,Z5661⟩,⟨⟨(R u32 Z1221 32),(R (R (R Z7756 u98 98) u116 116) u122 122),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2378 112),Z3771,Z6038⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z6602 u37 37) u101 101),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u96 Z1548 96),Z3009,Z4983⟩,⟨⟨(R Z614 u74 74),(R (R Z7014 u37 37) u101 101),(R Z614 u74 74),(R Z614 u74 74)⟩,(R (R Z1948 u37 37) u54 54),Z3318,Z5261⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R (R Z7466 u37 37) u101 101),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,Z2223,Z3572,Z5742⟩,⟨⟨(R u10 Z1317 10),(R (R (R Z7816 u37 37) u101 101) u122 122),(R u10 Z1317 10),(R u10 Z1317 10)⟩,(R u112 Z2431 112),Z3852,(R (R Z6138 u37 37) u101 101)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z6662 u116 116) u122 122),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u32 Z1628 32),Z3054,Z5064⟩,⟨⟨Z650,(R (R Z7145 u37 37) u101 101),Z650,Z650⟩,(R u48 Z2032 48),Z3357,Z5375⟩,⟨⟨Z1014,(R (R (R (R Z7540 u37 37) u82 82) u101 101) u116 116),Z1014,Z1014⟩,(R u48 Z2253 48),Z3633,Z5831⟩,⟨Z1379,(R u112 Z2479 112),Z3877,Z6314⟩⟩⟩,⟨⟨⟨⟨Z159,Z6444,Z159,Z159⟩,(R u32 Z1432 32),(R u118 (R u114 Z2773 114) 118),Z4689⟩,⟨⟨(R u10 Z471 10),(R Z6832 u89 89),(R u10 Z471 10),(R u10 Z471 10)⟩,Z1765,Z3147,Z5128⟩,⟨⟨Z738,(R (R Z7359 u98 98) u122 122),Z738,Z738⟩,Z2113,Z3437,Z5625⟩,⟨⟨(R u55 Z1167 55),(R (R (R Z7710 u37 37) u89 89) u101 101),(R u55 Z1167 55),(R u55 Z1167 55)⟩,(R Z2345 u101 101),Z3735,(R Z5974 u82 82)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R (R Z6540 u37 37) u98 98) u101 101),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u85 Z1507 85),(R u55 Z2807 55),Z4911⟩,⟨⟨Z557,(R (R (R Z6951 u37 37) u82 82) u101 101),Z557,Z557⟩,Z1831,(R Z3258 u119 119),Z5186⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z7415 u37 37) u101 101),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R (R (R Z2186 u74 74) u98 98) u122 122),Z3505,Z5694⟩,⟨⟨(R u96 Z1236 96),(R (R (R Z7773 u37 37) u101 101) u122 122),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 Z2389 112),Z3794,Z6050⟩⟩,⟨⟨⟨Z302,(R (R (R Z6607 u37 37) u101 101) u116 116),Z302,Z302⟩,(R u32 Z1574 32),(R (R Z3023 u51 51) u57 57),Z5007⟩,⟨⟨Z621,(R Z7062 u116 116),Z621,Z621⟩,Z1977,Z3323,Z5267⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z7493 u37 37) u82 82) u101 101),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,Z2231,Z3591,Z5746⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),(R u112 Z2436 112),Z3857,(R Z6238 u82 82)⟩⟩,⟨⟨⟨Z359,Z6712,Z359,Z359⟩,(R u96 Z1647 96),(R (R Z3104 u116 116) u122 122),Z5069⟩,⟨⟨(R Z668 u69 69),(R (R Z7151 u37 37) u101 101),(R Z668 u69 69),(R Z668 u69 69)⟩,(R u48 Z2045 48),Z3385,Z5396⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R (R Z7549 u82 82) u122 122),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,(R u112 Z2273 112),Z3642,Z5852⟩,⟨Z1385,(R u112 Z2483 112),Z3881,(R Z6338 u122 122)⟩⟩⟩,⟨⟨⟨⟨Z179,(R (R (R Z6502 u37 37) u89 89) u101 101),Z179,Z179⟩,(R u96 Z1446 96),(R u118 (R u114 Z2777 114) 118),Z4751⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),(R (R Z6856 u37 37) u101 101),(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,(R (R Z1791 u3 3) u51 51),(R (R Z3156 u117 117) u121 121),Z5141⟩,⟨⟨Z767,(R (R Z7370 u37 37) u101 101),Z767,Z767⟩,(R (R Z2133 u97 97) u121 121),Z3455,Z5634⟩,⟨⟨(R u85 Z1186 85),(R (R (R Z7720 u89 89) u116 116) u122 122),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u48 Z2351 48),Z3760,Z5994⟩⟩,⟨⟨⟨Z261,(R (R Z6569 u37 37) u101 101),Z261,Z261⟩,(R u32 Z1522 32),(R (R Z2891 u116 116) u119 119),Z4927⟩,⟨⟨(R Z563 u67 67),Z6969,(R Z563 u67 67),(R Z563 u67 67)⟩,Z1853,(R u48 (R u32 Z3280 32) 48),Z5217⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z7450 u98 98) u122 122),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2191,Z3531,Z5707⟩,⟨⟨Z1255,(R Z7779 u122 122),Z1255,Z1255⟩,(R u48 Z2405 48),Z3823,(R (R Z6070 u37 37) u101 101)⟩⟩,⟨⟨⟨Z309,(R (R Z6621 u37 37) u101 101),Z309,Z309⟩,(R u32 Z1580 32),Z3035,Z5016⟩,⟨⟨Z628,(R (R (R Z7120 u37 37) u89 89) u101 101),Z628,Z628⟩,(R Z1999 u37 37),Z3327,Z5298⟩,⟨⟨Z990,(R (R (R Z7516 u82 82) u89 89) u116 116),Z990,Z990⟩,Z2237,Z3614,Z5767⟩,⟨Z1360,(R u48 Z2471 48),Z3864,Z6260⟩⟩,⟨⟨⟨Z378,(R Z6737 u89 89),Z378,Z378⟩,(R u96 Z1653 96),Z3109,Z5075⟩,⟨⟨(R u10 Z676 10),(R Z7293 u82 82),(R u10 Z676 10),(R u10 Z676 10)⟩,(R u112 Z2061 112),Z3397,Z5529⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R Z7597 u37 37) u101 101),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,(R u112 Z2285 112),Z3651,Z5868⟩,⟨Z1403,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z4123,(R (R Z6362 u82 82) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R Z6408 u89 89),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,(R Z1408 u89 89),(R (R Z2649 u50 50) u51 51),Z4303⟩,⟨⟨Z403,Z6784,Z403,Z403⟩,(R u96 Z1658 96),Z3120,Z5097⟩,⟨⟨Z706,(R (R (R Z7312 u37 37) u82 82) u101 101),Z706,Z706⟩,(R u112 Z2074 112),Z3420,Z5574⟩,⟨⟨(R u85 Z1124 85),(R (R Z7611 u37 37) u101 101),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R Z2319 u37 37),Z3686,Z5879⟩⟩,⟨⟨⟨Z187,(R (R Z6524 u89 89) u122 122),Z187,Z187⟩,Z1466,(R u55 Z2790 55),Z4779⟩,⟨⟨Z519,(R Z6863 u116 116),Z519,Z519⟩,Z1818,(R Z3207 u122 122),Z5147⟩,⟨⟨Z775,(R Z7377 u116 116),Z775,Z775⟩,(R u10 Z2145 10),Z3489,Z5652⟩,⟨⟨(R u32 Z1215 32),(R (R (R Z7746 u37 37) u98 98) u101 101),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2364 48),Z3765,(R Z6006 u116 116)⟩⟩,⟨⟨⟨Z292,(R Z6578 u116 116),Z292,Z292⟩,(R u32 Z1534 32),Z2999,Z4942⟩,⟨⟨Z590,(R (R Z7009 u37 37) u101 101),Z590,Z590⟩,(R (R Z1870 u98 98) u116 116),(R u112 (R u96 Z3309 96) 112),Z5242⟩,⟨⟨Z936,(R (R Z7461 u37 37) u101 101),Z936,Z936⟩,Z2209,Z3559,Z5731⟩,⟨⟨Z1312,(R (R (R (R Z7805 u37 37) u101 101) u116 116) u122 122),Z1312,Z1312⟩,(R u112 Z2428 112),Z3848,(R Z6130 u98 98)⟩⟩,⟨⟨⟨Z346,(R Z6642 u122 122),Z346,Z346⟩,(R u96 Z1606 96),(R (R Z3049 u115 115) u121 121),Z5061⟩,⟨⟨(R Z639 u9 9),(R (R Z7137 u37 37) u101 101),(R Z639 u9 9),(R Z639 u9 9)⟩,(R (R Z2027 u101 101) u119 119),Z3339,Z5342⟩,⟨⟨Z1001,(R (R (R Z7528 u82 82) u98 98) u122 122),Z1001,Z1001⟩,(R u48 Z2243 48),Z3619,Z5826⟩,⟨Z1375,(R u112 Z2476 112),Z3873,Z6292⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),(R (R Z6420 u37 37) u101 101),(R (R (R Z87 u74 74) u82 82) u98 98),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,(R u32 Z1419 32),(R u55 (R u49 Z2692 49) 55),Z4579⟩,⟨⟨(R u65 Z447 65),(R (R Z6810 u37 37) u101 101),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1735 u2 2) u50 50),(R Z3131 u57 57),Z5120⟩,⟨⟨Z735,(R (R Z7343 u89 89) u98 98),Z735,Z735⟩,(R (R Z2108 u9 9) u57 57),Z3430,Z5603⟩,⟨⟨(R u118 (R u85 Z1131 85) 118),(R (R (R Z7705 u37 37) u89 89) u101 101),(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,(R Z2342 u101 101),Z3704,Z5958⟩⟩,⟨⟨⟨(R Z191 u67 67),(R (R (R Z6537 u37 37) u98 98) u101 101),(R Z191 u67 67),(R Z191 u67 67)⟩,(R Z1490 u21 21),(R u55 Z2797 55),Z4904⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z6919,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,Z1824,(R u55 Z3226 55),Z5183⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7404 u82 82),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R (R Z2183 u98 98) u122 122),Z3498,Z5681⟩,⟨⟨(R u96 Z1229 96),(R (R Z7767 u98 98) u122 122),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2385 112),Z3773,Z6042⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z6604 u37 37) u101 101),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u96 Z1549 96),Z3018,Z4984⟩,⟨⟨(R Z617 u74 74),(R (R Z7015 u37 37) u101 101),(R Z617 u74 74),(R Z617 u74 74)⟩,(R u118 Z1966 118),Z3319,Z5263⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R Z7468 u116 116),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,Z2226,Z3578,Z5743⟩,⟨⟨(R u10 Z1327 10),(R (R Z7817 u37 37) u101 101),(R u10 Z1327 10),(R u10 Z1327 10)⟩,(R u112 Z2433 112),Z3854,(R (R Z6139 u37 37) u101 101)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R (R Z6664 u116 116) u122 122),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u32 Z1642 32),Z3077,Z5065⟩,⟨⟨Z660,(R (R (R Z7146 u37 37) u101 101) u116 116),Z660,Z660⟩,(R u48 Z2038 48),Z3359,Z5391⟩,⟨⟨Z1021,(R (R (R (R Z7543 u37 37) u82 82) u101 101) u122 122),Z1021,Z1021⟩,(R u48 Z2255 48),Z3637,Z5832⟩,⟨Z1380,(R u112 Z2480 112),Z3878,(R (R Z6318 u37 37) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),(R (R Z6494 u89 89) u98 98),(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,(R u96 Z1440 96),(R u118 Z2774 118),Z4711⟩,⟨⟨(R u10 Z472 10),(R (R Z6836 u89 89) u122 122),(R u10 Z472 10),(R u10 Z472 10)⟩,(R Z1787 u3 3),(R (R Z3152 u117 117) u121 121),Z5133⟩,⟨⟨Z739,(R (R Z7362 u37 37) u101 101),Z739,Z739⟩,Z2116,Z3439,Z5628⟩,⟨⟨(R u85 Z1175 85),(R (R (R Z7711 u37 37) u89 89) u101 101),(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2348,Z3756,Z5978⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z6542 u98 98),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u85 Z1512 85),(R u55 (R Z2813 u51 51) 55),Z4916⟩,⟨⟨(R Z559 u67 67),Z6962,(R Z559 u67 67),(R Z559 u67 67)⟩,Z1832,(R Z3261 u119 119),Z5198⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7434 u89 89) u98 98),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R (R (R Z2187 u74 74) u98 98) u122 122),Z3506,Z5696⟩,⟨⟨(R u96 Z1238 96),(R (R Z7774 u37 37) u101 101),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2390 112),Z3799,(R Z6058 u89 89)⟩⟩,⟨⟨⟨Z303,(R (R (R Z6608 u37 37) u101 101) u116 116),Z303,Z303⟩,(R u32 Z1575 32),(R (R Z3025 u51 51) u57 57),Z5012⟩,⟨⟨Z622,(R (R Z7074 u37 37) u101 101),Z622,Z622⟩,(R u55 Z1987 55),Z3324,Z5272⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R Z7498 u82 82) u122 122),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,Z2232,Z3595,Z5752⟩,⟨(R (R (R (R Z1357 u74 74) u82 82) u89 89) u122 122),(R u112 Z2437 112),Z3860,Z6244⟩⟩,⟨⟨⟨Z365,Z6715,Z365,Z365⟩,(R u96 Z1648 96),Z3105,Z5070⟩,⟨⟨(R Z669 u69 69),(R Z7152 u116 116),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u48 Z2048 48),Z3392,Z5417⟩,⟨⟨(R Z1040 u116 116),(R (R (R Z7580 u37 37) u89 89) u101 101),(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u112 Z2279 112),Z3644,Z5855⟩,⟨Z1394,(R u112 Z2484 112),Z3886,Z6344⟩⟩⟩,⟨⟨⟨⟨Z180,(R (R (R Z6503 u37 37) u89 89) u101 101),Z180,Z180⟩,(R u96 Z1450 96),(R u118 (R u114 Z2778 114) 118),Z4757⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),(R (R (R Z6857 u37 37) u101 101) u116 116),(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,Z1796,(R (R Z3157 u117 117) u121 121),Z5143⟩,⟨⟨Z771,(R (R (R Z7371 u37 37) u101 101) u116 116),Z771,Z771⟩,(R (R Z2134 u97 97) u121 121),Z3456,Z5635⟩,⟨⟨(R u85 Z1188 85),(R (R (R Z7733 u37 37) u98 98) u101 101),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u48 Z2352 48),Z3761,(R (R Z5997 u37 37) u101 101)⟩⟩,⟨⟨⟨Z262,(R (R Z6570 u37 37) u101 101),Z262,Z262⟩,(R u32 Z1523 32),Z2959,Z4930⟩,⟨⟨(R Z564 u67 67),(R (R (R Z6984 u37 37) u89 89) u101 101),(R Z564 u67 67),(R Z564 u67 67)⟩,(R (R Z1865 u98 98) u116 116),(R u48 (R u32 Z3283 32) 48),Z5230⟩,⟨⟨Z894,(R Z7451 u98 98),Z894,Z894⟩,Z2200,Z3533,Z5720⟩,⟨⟨(R Z1275 u9 9),(R (R (R Z7797 u37 37) u101 101) u116 116),(R Z1275 u9 9),(R Z1275 u9 9)⟩,(R u48 Z2406 48),Z3829,Z6074⟩⟩,⟨⟨⟨Z320,(R (R Z6623 u37 37) u101 101),Z320,Z320⟩,(R u96 Z1599 96),Z3044,Z5037⟩,⟨⟨Z632,(R (R Z7125 u89 89) u122 122),Z632,Z632⟩,Z2010,Z3328,Z5303⟩,⟨⟨Z991,(R (R (R Z7519 u82 82) u89 89) u122 122),Z991,Z991⟩,Z2238,Z3615,Z5788⟩,⟨Z1370,(R u112 Z2472 112),Z3866,(R (R Z6262 u37 37) u101 101)⟩⟩,⟨⟨⟨Z379,Z6739,Z379,Z379⟩,(R u96 Z1654 96),Z3113,Z5077⟩,⟨⟨(R u10 Z678 10),(R (R Z7299 u37 37) u101 101),(R u10 Z678 10),(R u10 Z678 10)⟩,(R u112 Z2064 112),Z3399,Z5543⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R Z7605 u37 37) u101 101),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,(R u112 Z2286 112),Z3672,Z5870⟩,⟨Z1404,Z2645,Z4147,(R (R (R Z6370 u37 37) u82 82) u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z6410 u98 98),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1409 u89 89),(R (R Z2650 u50 50) u51 51),Z4411⟩,⟨⟨Z404,(R (R Z6795 u82 82) u89 89),Z404,Z404⟩,(R u49 (R u1 Z1669 1) 49),Z3121,Z5104⟩,⟨⟨(R Z720 u74 74),(R Z7313 u82 82),(R Z720 u74 74),(R Z720 u74 74)⟩,(R u112 Z2076 112),Z3424,Z5576⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),(R (R (R (R Z7689 u37 37) u89 89) u98 98) u101 101),(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,Z2327,Z3697,Z5918⟩⟩,⟨⟨⟨(R Z188 u67 67),(R Z6528 u89 89),(R Z188 u67 67),(R Z188 u67 67)⟩,Z1473,(R u55 Z2791 55),Z4831⟩,⟨⟨Z522,(R Z6890 u89 89),Z522,Z522⟩,Z1819,Z3211,Z5160⟩,⟨⟨Z777,(R Z7380 u122 122),Z777,Z777⟩,(R u10 Z2146 10),Z3493,Z5657⟩,⟨⟨(R u32 Z1218 32),(R (R (R Z7747 u37 37) u98 98) u101 101),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2375 112),Z3767,(R Z6018 u122 122)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6596,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u32 Z1535 32),Z3005,Z4956⟩,⟨⟨Z599,(R (R (R Z7010 u37 37) u101 101) u116 116),Z599,Z599⟩,Z1924,(R u112 (R u96 Z3310 96) 112),Z5247⟩,⟨⟨(R Z958 u51 51),(R (R (R Z7462 u37 37) u101 101) u116 116),(R Z958 u51 51),(R Z958 u51 51)⟩,Z2217,Z3560,Z5738⟩,⟨⟨(R u10 Z1315 10),(R (R (R Z7806 u37 37) u101 101) u116 116),(R u10 Z1315 10),(R u10 Z1315 10)⟩,(R u112 Z2429 112),Z3849,(R Z6132 u98 98)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z6648,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R u96 Z1607 96),(R Z3050 u115 115),Z5062⟩,⟨⟨(R Z640 u9 9),(R Z7142 u122 122),(R Z640 u9 9),(R Z640 u9 9)⟩,(R Z2028 u119 119),Z3351,Z5345⟩,⟨⟨Z1003,(R (R (R Z7531 u37 37) u82 82) u101 101),Z1003,Z1003⟩,(R u48 Z2247 48),Z3620,Z5827⟩,⟨Z1376,(R u112 Z2477 112),Z3875,(R Z6294 u82 82)⟩⟩⟩,⟨⟨⟨⟨Z141,Z6424,Z141,Z141⟩,(R u32 Z1420 32),(R u118 (R u114 Z2771 114) 118),Z4639⟩,⟨⟨(R u65 Z450 65),Z6811,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1736 u2 2) u50 50),Z3135,Z5122⟩,⟨⟨Z736,(R (R (R Z7345 u37 37) u89 89) u101 101),Z736,Z736⟩,(R (R Z2109 u9 9) u57 57),Z3434,Z5610⟩,⟨⟨(R u118 Z1137 118),(R (R (R (R Z7706 u37 37) u89 89) u101 101) u116 116),(R u118 Z1137 118),(R u118 Z1137 118)⟩,(R Z2343 u101 101),Z3706,Z5966⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R (R Z6538 u37 37) u98 98) u101 101),(R Z192 u67 67),(R Z192 u67 67)⟩,(R u85 Z1500 85),(R u55 Z2801 55),Z4909⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z6924 u37 37) u101 101),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,Z1828,(R u55 Z3228 55),Z5184⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z7408 u82 82) u122 122),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R (R Z2184 u74 74) u98 98),Z3500,Z5683⟩,⟨⟨(R u96 Z1232 96),(R (R Z7769 u37 37) u101 101),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2386 112),Z3774,(R Z6046 u82 82)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R (R Z6605 u37 37) u101 101) u116 116),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u96 Z1559 96),(R (R Z3020 u51 51) u57 57),Z4986⟩,⟨⟨Z618,(R Z7016 u116 116),Z618,Z618⟩,(R u118 Z1970 118),Z3320,Z5265⟩,⟨⟨Z967,(R Z7471 u122 122),Z967,Z967⟩,Z2229,Z3579,Z5744⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R Z7820 u116 116) u122 122),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,(R u112 Z2434 112),Z3855,(R (R Z6140 u37 37) u101 101)⟩⟩,⟨⟨⟨Z353,(R Z6668 u116 116),Z353,Z353⟩,(R u96 Z1644 96),(R (R Z3099 u116 116) u122 122),Z5067⟩,⟨⟨(R Z665 u69 69),(R (R (R Z7149 u37 37) u101 101) u122 122),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u48 Z2039 48),Z3378,Z5393⟩,⟨⟨Z1023,(R (R (R Z7544 u37 37) u82 82) u101 101),Z1023,Z1023⟩,(R u48 Z2261 48),Z3639,Z5833⟩,⟨Z1381,(R u112 Z2481 112),Z3879,(R (R Z6320 u37 37) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z6500 u89 89),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R u96 Z1444 96),(R u118 Z2775 118),Z4727⟩,⟨⟨(R u10 Z475 10),(R (R (R Z6840 u37 37) u98 98) u101 101),(R u10 Z475 10),(R u10 Z475 10)⟩,(R (R Z1788 u3 3) u51 51),(R (R Z3153 u117 117) u121 121),Z5138⟩,⟨⟨Z748,(R Z7364 u116 116),Z748,Z748⟩,Z2122,Z3445,Z5629⟩,⟨⟨(R u85 Z1177 85),(R (R Z7712 u89 89) u116 116),(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u48 Z2349 48),Z3758,(R Z5986 u89 89)⟩⟩,⟨⟨⟨Z247,(R (R Z6546 u98 98) u116 116),Z247,Z247⟩,(R Z1515 u89 89),Z2840,Z4924⟩,⟨⟨(R Z560 u67 67),(R (R Z6963 u37 37) u101 101),(R Z560 u67 67),(R Z560 u67 67)⟩,Z1834,(R Z3262 u119 119),Z5203⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z7436 u37 37) u89 89) u101 101),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R (R (R Z2188 u74 74) u98 98) u122 122),Z3510,Z5700⟩,⟨⟨(R u96 Z1245 96),(R (R Z7775 u37 37) u101 101),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2402 48),Z3800,(R Z6062 u98 98)⟩⟩,⟨⟨⟨Z304,(R (R (R Z6618 u37 37) u101 101) u122 122),Z304,Z304⟩,(R u32 Z1576 32),Z3031,Z5014⟩,⟨⟨Z626,(R (R (R Z7087 u37 37) u82 82) u101 101),Z626,Z626⟩,(R u55 Z1996 55),Z3325,Z5280⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z7512 u82 82) u89 89) u98 98),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,Z2235,Z3596,Z5764⟩,⟨(R (R (R (R Z1358 u74 74) u82 82) u89 89) u122 122),(R u48 Z2456 48),Z3861,(R Z6252 u89 89)⟩⟩,⟨⟨⟨Z374,(R (R Z6723 u37 37) u101 101),Z374,Z374⟩,(R u96 Z1650 96),Z3107,Z5071⟩,⟨⟨(R Z670 u69 69),(R Z7155 u122 122),(R Z670 u69 69),(R Z670 u69 69)⟩,(R u48 Z2050 48),Z3394,Z5511⟩,⟨⟨(R (R Z1041 u82 82) u116 116),(R (R (R Z7589 u37 37) u98 98) u101 101),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,(R u112 Z2280 112),Z3647,Z5856⟩,⟨Z1395,(R u112 Z2485 112),Z4039,(R (R Z6358 u82 82) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z181,(R (R (R Z6504 u37 37) u89 89) u101 101),Z181,Z181⟩,(R u96 Z1456 96),(R u118 Z2780 118),Z4758⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),(R (R (R Z6860 u37 37) u101 101) u122 122),(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,(R (R (R Z1814 u67 67) u97 97) u115 115),Z3158,Z5144⟩,⟨⟨Z772,(R (R (R Z7374 u37 37) u101 101) u122 122),Z772,Z772⟩,(R (R Z2135 u97 97) u121 121),Z3458,Z5637⟩,⟨⟨Z1191,(R (R (R Z7741 u37 37) u98 98) u101 101),Z1191,Z1191⟩,(R u48 Z2359 48),Z3762,(R (R Z5998 u37 37) u101 101)⟩⟩,⟨⟨⟨(R Z269 u2 2),(R (R Z6571 u37 37) u101 101),(R Z269 u2 2),(R Z269 u2 2)⟩,(R u32 Z1530 32),(R (R Z2967 u50 50) u57 57),Z4932⟩,⟨⟨Z565,(R Z6985 u89 89),Z565,Z565⟩,(R (R Z1867 u98 98) u116 116),(R u48 (R u32 Z3284 32) 48),Z5237⟩,⟨⟨(R (R Z906 u2 2) u50 50),(R (R Z7453 u37 37) u101 101),(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,Z2203,Z3553,Z5726⟩,⟨⟨(R (R Z1278 u9 9) u57 57),(R (R (R Z7800 u37 37) u101 101) u122 122),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,(R u48 Z2407 48),Z3830,Z6098⟩⟩,⟨⟨⟨(R Z321 u3 3),(R (R Z6624 u37 37) u101 101),(R Z321 u3 3),(R Z321 u3 3)⟩,(R u96 Z1602 96),(R (R Z3046 u115 115) u121 121),Z5056⟩,⟨⟨Z633,(R Z7126 u89 89),Z633,Z633⟩,Z2021,Z3333,Z5304⟩,⟨⟨Z992,(R (R Z7520 u82 82) u89 89),Z992,Z992⟩,Z2239,Z3616,Z5823⟩,⟨Z1371,(R u112 Z2473 112),Z3868,(R (R Z6264 u37 37) u101 101)⟩⟩,⟨⟨⟨Z380,(R (R Z6740 u37 37) u101 101),Z380,Z380⟩,(R u96 Z1655 96),Z3114,Z5078⟩,⟨⟨Z679,(R Z7301 u116 116),Z679,Z679⟩,(R u112 Z2065 112),Z3412,Z5560⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R (R Z7606 u37 37) u101 101) u116 116),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,Z2295,Z3675,Z5871⟩,⟨Z1405,Z2646,Z4171,(R (R (R Z6372 u37 37) u82 82) u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z6416,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,(R u32 Z1414 32),(R (R Z2651 u50 50) u51 51),Z4431⟩,⟨⟨Z405,(R (R (R Z6798 u37 37) u82 82) u101 101),Z405,Z405⟩,(R u49 (R u1 Z1675 1) 49),Z3125,Z5105⟩,⟨⟨(R Z723 u74 74),(R (R Z7317 u82 82) u122 122),(R Z723 u74 74),(R Z723 u74 74)⟩,Z2083,Z3427,Z5585⟩,⟨⟨(R u85 Z1129 85),(R (R Z7690 u89 89) u98 98),(R u85 Z1129 85),(R u85 Z1129 85)⟩,Z2333,Z3699,(R (R Z5923 u37 37) u101 101)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z6532 u89 89),(R Z189 u67 67),(R Z189 u67 67)⟩,Z1482,(R u55 Z2795 55),Z4834⟩,⟨⟨Z531,(R (R Z6893 u37 37) u101 101),Z531,Z531⟩,Z1821,(R u55 Z3222 55),Z5167⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7401 u82 82) u98 98),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u10 Z2154 10),Z3495,Z5658⟩,⟨⟨(R u32 Z1219 32),(R (R Z7751 u98 98) u122 122),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2376 112),Z3769,Z6030⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6600,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u96 Z1547 96),Z3006,Z4981⟩,⟨⟨Z600,(R (R (R Z7013 u37 37) u101 101) u122 122),Z600,Z600⟩,(R (R Z1945 u37 37) u54 54),Z3317,Z5253⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R (R (R Z7465 u37 37) u101 101) u122 122),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,Z2219,Z3561,Z5741⟩,⟨⟨Z1316,(R (R (R Z7807 u37 37) u101 101) u116 116),Z1316,Z1316⟩,(R u112 Z2430 112),Z3850,(R (R Z6137 u37 37) u101 101)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z6652,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R u96 Z1608 96),Z3052,Z5063⟩,⟨⟨(R Z643 u9 9),Z7143,(R Z643 u9 9),(R Z643 u9 9)⟩,(R (R Z2029 u101 101) u119 119),Z3352,Z5374⟩,⟨⟨Z1005,(R (R (R Z7539 u37 37) u82 82) u101 101),Z1005,Z1005⟩,(R u48 Z2249 48),Z3632,Z5830⟩,⟨Z1377,(R u112 Z2478 112),Z3876,(R Z6310 u98 98)⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z6428 u116 116),Z158,Z158⟩,(R u32 Z1430 32),(R u118 (R u114 Z2772 114) 118),Z4685⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R (R Z6831 u37 37) u89 89) u101 101),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,(R (R Z1737 u2 2) u50 50),Z3141,Z5127⟩,⟨⟨Z737,(R (R (R Z7354 u37 37) u98 98) u101 101),Z737,Z737⟩,Z2110,Z3436,Z5611⟩,⟨⟨Z1148,(R (R (R (R Z7709 u37 37) u89 89) u101 101) u122 122),Z1148,Z1148⟩,Z2344,Z3733,Z5970⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z6539 u37 37) u98 98) u101 101),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u85 Z1501 85),(R u55 Z2803 55),Z4910⟩,⟨⟨Z550,(R (R Z6938 u37 37) u101 101),Z550,Z550⟩,Z1830,Z3234,Z5185⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z7414,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R (R Z2185 u74 74) u122 122),Z3503,Z5684⟩,⟨⟨(R u96 Z1235 96),(R (R (R Z7770 u37 37) u101 101) u116 116),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 Z2387 112),Z3793,(R Z6048 u82 82)⟩⟩,⟨⟨⟨Z300,(R (R (R Z6606 u37 37) u101 101) u116 116),Z300,Z300⟩,(R u32 Z1573 32),(R (R Z3021 u51 51) u57 57),Z4992⟩,⟨⟨Z620,(R (R Z7060 u37 37) u101 101),Z620,Z620⟩,(R (R Z1972 u98 98) u101 101),Z3321,Z5266⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z7472,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,Z2230,Z3589,Z5745⟩,⟨(R (R (R Z1355 u82 82) u89 89) u122 122),(R u112 Z2435 112),Z3856,(R Z6146 u116 116)⟩⟩,⟨⟨⟨Z354,(R Z6672 u116 116),Z354,Z354⟩,(R u96 Z1646 96),(R Z3101 u122 122),Z5068⟩,⟨⟨(R Z666 u69 69),(R (R Z7150 u37 37) u101 101),(R Z666 u69 69),(R Z666 u69 69)⟩,(R u48 Z2041 48),Z3384,Z5394⟩,⟨⟨(R Z1036 u82 82),(R (R (R Z7545 u37 37) u82 82) u101 101),(R Z1036 u82 82),(R Z1036 u82 82)⟩,(R u112 Z2269 112),Z3641,Z5836⟩,⟨Z1382,(R u112 Z2482 112),Z3880,(R Z6328 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R (R (R Z6501 u37 37) u89 89) u101 101),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R u96 Z1445 96),(R u118 Z2776 118),Z4741⟩,⟨⟨(R u10 Z478 10),(R (R Z6848 u37 37) u101 101),(R u10 Z478 10),(R u10 Z478 10)⟩,(R (R Z1789 u3 3) u51 51),(R Z3155 u117 117),Z5139⟩,⟨⟨Z761,(R Z7367 u122 122),Z761,Z761⟩,(R (R Z2130 u97 97) u121 121),Z3447,Z5633⟩,⟨⟨(R u85 Z1185 85),(R (R Z7715 u89 89) u122 122),(R u85 Z1185 85),(R u85 Z1185 85)⟩,(R u48 Z2350 48),Z3759,(R Z5990 u98 98)⟩⟩,⟨⟨⟨Z256,(R Z6566 u98 98),Z256,Z256⟩,(R u32 Z1521 32),(R Z2866 u54 54),Z4926⟩,⟨⟨(R Z562 u67 67),Z6964,(R Z562 u67 67),(R Z562 u67 67)⟩,Z1851,(R u48 (R u32 Z3274 32) 48),Z5211⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z7445 u37 37) u98 98) u101 101),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2189,Z3528,Z5706⟩,⟨⟨(R u96 Z1247 96),(R Z7776 u116 116),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2404 48),Z3821,Z6066⟩⟩,⟨⟨⟨Z308,(R (R (R Z6620 u37 37) u101 101) u122 122),Z308,Z308⟩,(R u32 Z1578 32),Z3032,Z5015⟩,⟨⟨Z627,(R (R Z7099 u37 37) u101 101),Z627,Z627⟩,(R u55 Z1997 55),Z3326,Z5287⟩,⟨⟨Z989,(R (R (R (R Z7514 u37 37) u82 82) u89 89) u101 101),Z989,Z989⟩,Z2236,Z3613,Z5765⟩,⟨(R (R (R Z1359 u74 74) u82 82) u122 122),(R u48 Z2457 48),Z3863,(R Z6254 u98 98)⟩⟩,⟨⟨⟨Z377,Z6732,Z377,Z377⟩,(R u96 Z1651 96),Z3108,Z5072⟩,⟨⟨Z671,(R (R Z7160 u116 116) u122 122),Z671,Z671⟩,(R u112 Z2058 112),Z3395,Z5526⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R (R Z7594 u98 98) u122 122),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,(R u112 Z2281 112),Z3649,Z5864⟩,⟨Z1396,(R u112 Z2487 112),Z4083,(R (R Z6360 u82 82) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z182,(R Z6508 u89 89),Z182,Z182⟩,(R u96 Z1457 96),(R u118 (R Z2784 u117 117) 118),Z4763⟩,⟨⟨Z512,(R (R Z6861 u37 37) u101 101),Z512,Z512⟩,(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z3182 u54 54),Z5145⟩,⟨⟨Z773,(R (R Z7375 u37 37) u101 101),Z773,Z773⟩,Z2136,Z3462,Z5640⟩,⟨⟨(R Z1199 u119 119),(R (R (R (R Z7742 u37 37) u98 98) u101 101) u116 116),(R Z1199 u119 119),(R Z1199 u119 119)⟩,(R u48 Z2362 48),Z3763,(R (R Z5999 u37 37) u101 101)⟩⟩,⟨⟨⟨Z285,(R (R Z6572 u37 37) u101 101),Z285,Z285⟩,(R u32 Z1531 32),(R (R Z2970 u50 50) u57 57),Z4939⟩,⟨⟨(R u10 Z567 10),(R (R (R Z6993 u37 37) u98 98) u101 101),(R u10 Z567 10),(R u10 Z567 10)⟩,(R (R Z1868 u98 98) u116 116),(R u112 (R u96 Z3300 96) 112),Z5239⟩,⟨⟨(R (R Z907 u2 2) u50 50),(R Z7455 u116 116),(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,Z2204,Z3555,Z5727⟩,⟨⟨(R (R Z1279 u9 9) u57 57),(R (R Z7801 u37 37) u101 101),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,(R u48 Z2410 48),Z3842,(R Z6114 u82 82)⟩⟩,⟨⟨⟨(R Z326 u3 3),(R (R Z6626 u37 37) u101 101),(R Z326 u3 3),(R Z326 u3 3)⟩,(R u96 Z1603 96),(R (R Z3047 u115 115) u121 121),Z5058⟩,⟨⟨Z634,(R (R (R Z7129 u37 37) u98 98) u101 101),Z634,Z634⟩,(R (R Z2024 u101 101) u119 119),Z3335,Z5305⟩,⟨⟨Z993,(R (R (R (R Z7523 u37 37) u82 82) u98 98) u101 101),Z993,Z993⟩,Z2240,Z3617,Z5824⟩,⟨Z1372,(R u112 Z2474 112),Z3869,Z6268⟩⟩,⟨⟨⟨Z385,(R Z6742 u116 116),Z385,Z385⟩,(R u96 Z1656 96),Z3115,Z5083⟩,⟨⟨Z680,(R Z7304 u122 122),Z680,Z680⟩,(R u112 Z2067 112),Z3417,Z5562⟩,⟨⟨Z1095,(R (R (R Z7609 u37 37) u101 101) u122 122),Z1095,Z1095⟩,Z2314,Z3679,Z5872⟩,⟨Z1406,Z2647,Z4203,(R (R Z6380 u82 82) u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16395 ok16395)
