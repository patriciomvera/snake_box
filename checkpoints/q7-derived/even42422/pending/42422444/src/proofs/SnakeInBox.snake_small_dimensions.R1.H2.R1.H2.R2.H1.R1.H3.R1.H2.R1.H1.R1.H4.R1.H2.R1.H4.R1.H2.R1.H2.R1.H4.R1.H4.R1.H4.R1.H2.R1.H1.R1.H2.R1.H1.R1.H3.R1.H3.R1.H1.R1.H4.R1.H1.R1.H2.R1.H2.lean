import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s24252 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 1098955282677153804) (lf 2113542) (lf 2113542)) (node (lf 16174686353) (lf 945847188461338662) (lf 16174686353) (lf 16174686353)) (lf 12987084340326780502048) (lf 3219847)) (node (node (lf 1171471) (lf 693632415322816526) (lf 1171471) (lf 1171471)) (node (lf 137451571470490) (lf 1126035154961088622) (lf 137451571470490) (lf 137451571470490)) (lf 9150688575524852891828) (lf 1116991674574110772)) (node (node (lf 50029859676187) (lf 1107975676205760534) (lf 50029859676187) (lf 50029859676187)) (lf 1753288) (lf 3252619) (lf 9371765743541136310324)) (node (node (lf 26940786663461) (lf 9076707896060143026202) (lf 26940786663461) (lf 26940786663461)) (lf 5704933445) (lf 3326259) (lf 693629116787933192))) (node (node (node (lf 1543577607) (lf 9076536751577721241612) (lf 1543577607) (lf 1543577607)) (node (lf 103366442524836) (lf 909834884116725828) (lf 103366442524836) (lf 103366442524836)) (lf 974887) (lf 954852740864573456)) (node (node (lf 927837191354310794) (lf 747675610851360782) (lf 927837191354310794) (lf 927837191354310794)) (lf 12685058205) (lf 113643749955258445950812216) (lf 1144026466477916236)) (node (node (lf 103914386186381) (lf 1126007667169984534) (lf 103914386186381) (lf 103914386186381)) (lf 181425459003467) (lf 3211535) (lf 747682209196195866)) (node (node (lf 11342749833) (lf 7453232293481722200100) (lf 11342749833) (lf 11342749833)) (lf 16577650899) (lf 3457353) (lf 747672312316477448))) (node (node (node (lf 110510650499205) (lf 909804097791148044) (lf 110510650499205) (lf 110510650499205)) (node (lf 135802505322663) (lf 1126007667170328644) (lf 135802505322663) (lf 135802505322663)) (lf 68727060930637) (lf 954852741669879836)) (node (node (lf 5704491033) (lf 9224281842053018107918) (lf 5704491033) (lf 5704491033)) (lf 12819292335) (lf 140204713140459) (lf 6862972505321892069400)) (node (node (lf 270365) (lf 135247849963542) (lf 270365) (lf 270365)) (lf 59928551661581) (lf 3277083) (lf 630578722004631560)) (node (node (lf 103365905588388) (lf 909817292064899108) (lf 103365905588388) (lf 103365905588388)) (lf 67626072629275) (lf 3359067) (lf 9224281838754483224584))) (node (node (node (lf 42333143965709) (lf 693632409685639182) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416622745) (lf 9224480033421971603530) (lf 12416622745) (lf 12416622745)) (lf 16577896691) (lf 918828892922937388)) (node (node (lf 10256632915856673923078) (lf 747682203089190934) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 46734412161093) (lf 2089087) (lf 7822230222052832739358)) (node (node (lf 8412526040113556504708) (lf 747682207786909722) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1728595) (lf 3211559) (lf 738665108095549448)) (node (node (lf 96768768655502) (lf 9076897052742051069988) (lf 96768768655502) (lf 96768768655502)) (lf 1794253) (lf 3375473) (lf 639588114377064460)))) (node (node (node (node (lf 1204363) (lf 7231817308207136849932) (lf 1204363) (lf 1204363)) (node (lf 20535787572) (lf 9224317884044176670758) (lf 20535787572) (lf 20535787572)) (lf 1990891) (lf 3342715)) (node (node (lf 43433863536647) (lf 7231862345302922264590) (lf 43433863536647) (lf 43433863536647)) (lf 4094124077) (lf 8121147479) (lf 1135007172595253302)) (node (node (lf 1270064576834273307) (lf 945847186716147734) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 48933166948361) (lf 3326211) (lf 7822338320538517733428)) (node (node (lf 31338833174537) (lf 9224317877447106904090) (lf 31338833174537) (lf 31338833174537)) (lf 7852466261) (lf 3375425) (lf 7231862342004387381256))) (node (node (node (lf 2617434119) (lf 7748380185467472363532) (lf 2617434119) (lf 2617434119)) (node (lf 1499191) (lf 9224281871739832057924) (lf 1499191) (lf 1499191)) (lf 16711983273) (lf 837759151089598488)) (node (node (lf 82208726765350394861289480) (lf 7453367389375915655182) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 9298010295745849426076) (lf 16712114361) (lf 981902377450422358)) (node (node (lf 1302559) (lf 1107996566926999574) (lf 1302559) (lf 1302559)) (lf 1053962173398221003) (lf 3490065) (lf 909818392851595302)) (node (node (lf 19998916654) (lf 9002758795676143108132) (lf 19998916654) (lf 19998916654)) (lf 8120901719) (lf 3244363) (lf 7453367386077380771848))) (node (node (node (lf 900803498022609028) (lf 945832894810177548) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 135252682399910) (lf 945866979804856394) (lf 135252682399910) (lf 135252682399910)) (lf 1639371844329504812) (lf 1144003926019784732)) (node (node (lf 151738242007064) (lf 9076743918260092289038) (lf 151738242007064) (lf 151738242007064)) (lf 17114325167) (lf 9372081034555501002938) (lf 9150395792063801491480)) (node (node (lf 1368227) (lf 6125057707475405668378) (lf 1368227) (lf 1368227)) (lf 13758980237) (lf 3440925) (lf 639585915353808904)) (node (node (lf 1433647) (lf 945846088949710884) (lf 1433647) (lf 1433647)) (lf 14698569931) (lf 3375457) (lf 9076743914961557405704))) (node (node (node (lf 1207006484530069517) (lf 909805195020648462) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 16711622809) (lf 1126015363751706706) (lf 16711622809) (lf 16711622809)) (lf 16577880275) (lf 1080958479508570156)) (node (node (lf 1253401) (lf 84669643309078) (lf 1253401) (lf 1253401)) (lf 178126521434181) (lf 140204578889919) (lf 8043618172535514284062)) (node (node (lf 30239321546759) (lf 9224119719063502241818) (lf 30239321546759) (lf 30239321546759)) (lf 185823505580115) (lf 3162411) (lf 945830694041600008)) (node (node (lf 7583703087) (lf 7748515307749944885286) (lf 7583703087) (lf 7583703087)) (lf 2072789) (lf 3178869) (lf 7453124193896525578252)))) (node (node (node (node (lf 9463472261) (lf 693631315811188748) (lf 9463472261) (lf 9463472261)) (node (lf 4094074917) (lf 1125991174495895590) (lf 4094074917) (lf 4094074917)) (lf 2007269) (lf 3441021)) (node (node (lf 9961593105864873598982) (lf 738668411596603406) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 4094009373) (lf 140204444672215) (lf 981886984287633466)) (node (node (lf 8043492070650799079562) (lf 1107976775717404694) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1646789) (lf 3547567) (lf 9371783759039157452854)) (node (node (lf 92919941079177) (lf 1125984577426128922) (lf 92919941079177) (lf 92919941079177)) (lf 134704470319301) (lf 3547567) (lf 738665113061720072))) (node (node (node (lf 40133852209159) (lf 9076545758776975998988) (lf 40133852209159) (lf 40133852209159)) (node (lf 4228309015) (lf 9076743947946906239044) (lf 4228309015) (lf 4228309015)) (lf 16711753897) (lf 1134996726496591896)) (node (node (lf 97316511015053) (lf 9002893891570336563214) (lf 97316511015053) (lf 97316511015053)) (lf 4228341791) (lf 69827377979451) (lf 1135043456478969976)) (node (node (lf 86441664369572614550765582) (lf 1098993765584617494) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1053962173398212746) (lf 3326229) (lf 115457378861138)) (node (node (lf 7315267629) (lf 7748515306650433257508) (lf 7315267629) (lf 7315267629)) (lf 8120901705) (lf 3457357) (lf 9002893888271801679880))) (node (node (node (lf 9597722763) (lf 76973196804108) (lf 9597722763) (lf 9597722763)) (node (lf 8120639541) (lf 111058057265226) (lf 8120639541) (lf 8120639541)) (lf 8523735087) (lf 918823944785068062)) (node (node (lf 47830836387863) (lf 1107963581578444814) (lf 47830836387863) (lf 47830836387863)) (lf 1564861) (lf 2072701) (lf 6862999529118679597084)) (node (node (lf 1315079681447624741) (lf 738675008532152346) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 12322920488879407095822) (lf 3440927) (lf 7231763262812585050120)) (node (node (lf 7449468967) (lf 9224317882944665042980) (lf 7449468967) (lf 7449468967)) (lf 14698504347) (lf 3539297) (lf 1107960283043561480))) (node (node (node (lf 112709673787525) (lf 1098956382188781582) (lf 112709673787525) (lf 112709673787525)) (node (lf 483355) (lf 9224471030620763357266) (lf 483355) (lf 483355)) (lf 1675407239156768852) (lf 819754099167117364)) (node (node (lf 5972893705) (lf 1125984577425457174) (lf 5972893705) (lf 5972893705)) (lf 117111747289221) (lf 17114775742) (lf 9371927861033094037534)) (node (node (lf 3154436103) (lf 882790196742488090) (lf 3154436103) (lf 3154436103)) (lf 120410953375891) (lf 3309867) (lf 1107960283042856968)) (node (node (lf 11879702697) (lf 9076680881059448520742) (lf 11879702697) (lf 11879702697)) (lf 2072733) (lf 3211639) (lf 9002650696090946486284)))) (node (node (node (node (lf 13221601413) (lf 7748371178268217606156) (lf 13221601413) (lf 13221601413)) (node (lf 958517) (lf 9076897053841562697766) (lf 958517) (lf 958517)) (lf 16443547813) (lf 3383707)) (node (node (lf 113811198828687) (lf 7231871352502177021966) (lf 113811198828687) (lf 113811198828687)) (lf 12685107373) (lf 1144050661371822262) (lf 981896879892283468)) (node (node (lf 8043618172539877081226) (lf 107759387836438) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1663051) (lf 3326217) (lf 747672313591545864)) (node (node (lf 12416524455) (lf 9076897047244492931098) (lf 12416524455) (lf 12416524455)) (lf 52232641470487) (lf 3260741) (lf 7231871349203642138632))) (node (node (node (lf 40134926082057) (lf 882782500161093644) (lf 40134926082057) (lf 40134926082057)) (node (lf 7986405399) (lf 1107993268392394820) (lf 7986405399) (lf 7986405399)) (lf 136354744303784) (lf 810737553593761820)) (node (node (lf 96766755176584) (lf 909805197302775822) (lf 96766755176584) (lf 96766755176584)) (lf 12819325111) (lf 13946306041455445753914) (lf 7822230214356251344912)) (node (node (lf 12751986842) (lf 134148204101654) (lf 12751986842) (lf 12751986842)) (lf 42336231399437) (lf 3424537) (lf 7231754255613330292744)) (node (node (lf 59926403915789) (lf 9076680879959936892964) (lf 59926403915789) (lf 59926403915789)) (lf 52232909905995) (lf 3277139) (lf 909801898767892488))) (node (node (node (lf 13624270987) (lf 1098955282677874700) (lf 13624270987) (lf 13624270987)) (node (lf 12416639145) (lf 1098989367538335818) (lf 12416639145) (lf 12416639145)) (lf 62129856946257) (lf 1134999476013858856)) (node (node (lf 30238650327047) (lf 1125977980356378638) (lf 30238650327047) (lf 30238650327047)) (lf 1548465) (lf 14020102025498824900668) (lf 9371927859933582409756)) (node (node (lf 99517413531813) (lf 9224110711864247484442) (lf 99517413531813) (lf 99517413531813)) (lf 7583965263) (lf 3227941) (lf 639585921259388936)) (node (node (lf 91277957943850287122137102) (lf 1125990074984267812) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 138003407855771) (lf 3244397) (lf 1125974681821495304))) (node (node (node (lf 7527046280383705464964) (lf 6125012664882062114830) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 138001394393243) (lf 1108019656671527020) (lf 138001394393243) (lf 138001394393243)) (lf 139104933028021) (lf 927840490224205876)) (node (node (lf 1507481) (lf 945846087204503574) (lf 1507481) (lf 1507481)) (lf 1026937276696404100) (lf 1056881) (lf 7379517383576880857140)) (node (node (lf 95668787273890) (lf 7748542322750639390746) (lf 95668787273890) (lf 95668787273890)) (lf 1089990970819895442) (lf 3195187) (lf 7231817306008113594376)) (node (node (lf 11879686289) (lf 909818391576526886) (lf 11879686289) (lf 11879686289)) (lf 8523604059) (lf 3449251) (lf 747674506507763724))))) (node (node (node (node (node (lf 1138821) (lf 1107962482066112524) (lf 1138821) (lf 1138821)) (node (lf 3959873589) (lf 945847188595556390) (lf 3959873589) (lf 3959873589)) (lf 1925349) (lf 3244411)) (node (node (lf 43433863553039) (lf 9002704740385986658318) (lf 43433863553039) (lf 43433863553039)) (lf 137451705688218) (lf 9298262528114529304756) (lf 1135006073083625524)) (node (node (lf 50031738724379) (lf 1125990074983677974) (lf 50031738724379) (lf 50031738724379)) (lf 1753294) (lf 3260675) (lf 7896044232040197341236)) (node (node (lf 31338833174565) (lf 9224281848650087874586) (lf 31338833174565) (lf 31338833174565)) (lf 7852433491) (lf 3359031) (lf 9076491713382424199176))) (node (node (node (lf 2617319431) (lf 9224110704167666089996) (lf 2617319431) (lf 2617319431)) (node (lf 134153036562613) (lf 909834884250943556) (lf 134153036562613) (lf 134153036562613)) (lf 196820501119014) (lf 734172511369134104)) (node (node (lf 1187857) (lf 9002758783581515202574) (lf 1187857) (lf 1187857)) (lf 16980091061) (lf 13872528070710259286072) (lf 981901277938794580)) (node (node (lf 10537361549) (lf 945866977925742614) (lf 10537361549) (lf 10537361549)) (lf 181425459019851) (lf 3244303) (lf 747687700647411745)) (node (node (lf 6789194545579406164104) (lf 7748380198661611896868) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 16510542034) (lf 3539273) (lf 9002758780282980319240))) (node (node (node (lf 92919001391241) (lf 909804097925365772) (lf 92919001391241) (lf 92919001391241)) (node (lf 104465954168998) (lf 9076897070334237114436) (lf 104465954168998) (lf 104465954168998)) (lf 68727060930605) (lf 981874339434151964)) (node (node (lf 5704687641) (lf 945833994321805326) (lf 5704687641) (lf 5704687641)) (lf 12819292319) (lf 140204578791611) (lf 6715425574329711493144)) (node (node (lf 270361) (lf 137447141654550) (lf 270361) (lf 270361)) (lf 12249124497688531386380) (lf 3293467) (lf 9002641686692668473352)) (node (node (lf 96768634421388) (lf 9002920925262728740900) (lf 96768634421388) (lf 96768634421388)) (lf 12765696389844703002698) (lf 3490139) (lf 945830695786921992))) (node (node (node (lf 42334217707533) (lf 738668406630432782) (lf 42334217707533) (lf 42334217707533)) (node (lf 16711622837) (lf 115456103776338) (lf 16711622837) (lf 16711622837)) (lf 16846332147) (lf 927836092177694764)) (node (node (lf 10256777031044749778950) (lf 882790193923571734) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 1459212463857270853) (lf 69827243729007) (lf 8043591150937750011934)) (node (node (lf 1368103) (lf 747682207921127450) (lf 1368103) (lf 1368103)) (lf 50033618231379) (lf 3309863) (lf 747672307484508168)) (node (node (lf 104465417232526) (lf 9224471005331995918372) (lf 104465417232526) (lf 104465417232526)) (lf 2072795) (lf 3457393) (lf 6051171644292049518604)))) (node (node (node (node (lf 1335435) (lf 7453178237092054122508) (lf 1335435) (lf 1335435)) (node (lf 20535787574) (lf 91266847965222) (lf 20535787574) (lf 20535787574)) (lf 1925283) (lf 3375485)) (node (node (lf 43433863667727) (lf 7453223274187839537166) (lf 43433863667727) (lf 43433863667727)) (lf 4094124061) (lf 8121147447) (lf 918836589504331834)) (node (node (lf 1270064576834289691) (lf 91266713174038) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 1477229061188648968) (lf 3350935) (lf 8855392017465150701620)) (node (node (lf 10920724719606218145828) (lf 84669778198554) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 7852433477) (lf 3440961) (lf 7453223270889304653832))) (node (node (node (lf 9666265043505212620807) (lf 747674511205515276) (lf 9666265043505212620807) (lf 9666265043505212620807)) (node (lf 3825655847) (lf 945863681135755332) (lf 3825655847) (lf 3825655847)) (lf 15369576617) (lf 918823944382414872)) (node (node (lf 82209907429036952849072140) (lf 7748515294555805351950) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1564735) (lf 136905708437688) (lf 1135024764781297750)) (node (node (lf 17044242358287) (lf 1126010965704917014) (lf 17044242358287) (lf 17044242358287)) (lf 981897982156300426) (lf 3178773) (lf 91266847391777)) (node (node (lf 1417261) (lf 9076545771971115532324) (lf 1417261) (lf 1417261)) (lf 5973401625) (lf 3260747) (lf 7748515291257270468616))) (node (node (node (lf 900812294115631236) (lf 945832894944395276) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1515577) (lf 9002956974950468698186) (lf 1515577) (lf 1515577)) (lf 1639378441399271468) (lf 774708756708950046)) (node (node (lf 151738242203672) (lf 9224317870850037137422) (lf 151738242203672) (lf 151738242203672)) (lf 17114325151) (lf 9372081034554964132026) (lf 9371783742546483036184)) (node (node (lf 1351717) (lf 7231862351899992031258) (lf 1351717) (lf 1351717)) (lf 13758931085) (lf 3473693) (lf 5682236760618164142088)) (node (node (lf 3288719375) (lf 945846089083928612) (lf 3288719375) (lf 3288719375)) (lf 16846119123) (lf 3408225) (lf 9224317867551502254088))) (node (node (node (lf 1207006484530167821) (lf 945833992576483342) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1531963) (lf 1098993765584846930) (lf 1531963) (lf 1531963)) (lf 16846315731) (lf 1116987276527599660)) (node (node (lf 1677910025) (lf 84669777526806) (lf 1677910025) (lf 1677910025)) (lf 178126521466949) (lf 17114808566) (lf 9150422816960100646942)) (node (node (lf 3691323431) (lf 7453367395972985421850) (lf 3691323431) (lf 3691323431)) (lf 185823505596499) (lf 3195179) (lf 74774038626312)) (node (node (lf 3288703017) (lf 882796793678037030) (lf 3288703017) (lf 3288703017)) (lf 1745053) (lf 3277173) (lf 7748272099076415275020)))) (node (node (node (node (lf 11074084997) (lf 9224065668171392303116) (lf 11074084997) (lf 11074084997)) (node (lf 499765) (lf 1098969576329035814) (lf 499765) (lf 499765)) (lf 1876165) (lf 3506557)) (node (node (lf 96216999387275) (lf 9002749776382260445198) (lf 96216999387275) (lf 96216999387275)) (lf 8389107757) (lf 140204444672183) (lf 1135009371618508858)) (node (node (lf 8043618172539944263826) (lf 1125991174495322134) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 13490495625) (lf 3424519) (lf 9298140900131284402234)) (node (node (lf 11342766245) (lf 1098962979259269146) (lf 11342766245) (lf 11342766245)) (lf 16443416773) (lf 3178821) (lf 9002749773083725561864))) (node (node (node (lf 40134925950983) (lf 9224119711366920847372) (lf 40134925950983) (lf 40134925950983)) (node (lf 7986470967) (lf 9224317900536851087428) (lf 7986470967) (lf 7986470967)) (lf 136355549839560) (lf 734173611149213724)) (node (node (lf 79724123619464) (lf 9076680867865308987406) (lf 79724123619464) (lf 79724123619464)) (lf 8523341883) (lf 68727731871803) (lf 1144052854756982908)) (node (node (lf 105014032031887) (lf 1108000964973576214) (lf 105014032031887) (lf 105014032031887)) (lf 1679437) (lf 3211543) (lf 5239505895649074839560)) (node (node (lf 3020201997) (lf 882795694166409252) (lf 3020201997) (lf 3020201997)) (lf 5973286937) (lf 3359055) (lf 9076680864566774104072))) (node (node (node (lf 10403029131) (lf 1098955282677858316) (lf 10403029131) (lf 10403029131)) (node (lf 3825541145) (lf 1098989367538319434) (lf 3825541145) (lf 3825541145)) (lf 7449731119) (lf 981874339568369694)) (node (node (lf 30238247673863) (lf 1125977980356362254) (lf 30238247673863) (lf 30238247673863)) (lf 1564857) (lf 68727732084845) (lf 8043591149838238384156)) (node (node (lf 160531650773029) (lf 738675008666370074) (lf 160531650773029) (lf 160531650773029)) (lf 13893197967) (lf 3522847) (lf 7453124191697502322696)) (node (node (lf 4228243471) (lf 90167336337444) (lf 4228243471) (lf 4228243471)) (lf 16846119067) (lf 3359079) (lf 1125974681821478920))) (node (node (node (lf 112711552868493) (lf 1107963581577740302) (lf 112711552868493) (lf 112711552868493)) (node (lf 1007675) (lf 9224480037820018114642) (lf 1007675) (lf 1007675)) (lf 1675407239156768820) (lf 837768497676632116)) (node (node (lf 84628054252200188107210760) (lf 747687700647411734) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1026937276964864197) (lf 1056895) (lf 7822230229749414133804)) (node (node (lf 3691307015) (lf 9002893898167406329882) (lf 3691307015) (lf 3691307015)) (lf 1089990970954121427) (lf 3326251) (lf 1125974681820774408)) (node (node (lf 11879702673) (lf 9224254833649393369126) (lf 11879702673) (lf 11879702673)) (lf 1135026967093543068) (lf 3252619) (lf 9076437672385918910476)))) (node (node (node (node (lf 13221798021) (lf 738667311950757900) (lf 13221798021) (lf 13221798021)) (node (lf 7852171301) (lf 9224471006431507546150) (lf 7852171301) (lf 7852171301)) (lf 15369543845) (lf 3506559)) (node (node (lf 783713206245908618) (lf 7453232281387094294542) (lf 783713206245908618) (lf 783713206245908618)) (lf 12685107357) (lf 1117028513516011702) (lf 1080976071694614604)) (node (node (lf 1286173) (lf 107759522054166) (lf 1286173) (lf 1286173)) (lf 50033081294923) (lf 3178765) (lf 107756703195158)) (node (node (lf 11342766217) (lf 9224470999834437779482) (lf 11342766217) (lf 11342766217)) (lf 65426781003799) (lf 3293509) (lf 7453232278088559411208))) (node (node (node (lf 9740205143287027277830) (lf 9002893890470824935436) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 65424633159703) (lf 1126007667170312260) (lf 65424633159703) (lf 65424633159703)) (lf 136355549610152) (lf 819744752848519196)) (node (node (lf 14161240211) (lf 909805197436993550) (lf 14161240211) (lf 14161240211)) (lf 12819325103) (lf 1702428837122097210) (lf 6862900447727854010392)) (node (node (lf 104464276209806) (lf 135247849947158) (lf 104464276209806) (lf 104464276209806)) (lf 59928551710733) (lf 3473689) (lf 7453115184498247565320)) (node (node (lf 97318390243469) (lf 9224254832549881741348) (lf 97318390243469) (lf 97318390243469)) (lf 67626072694859) (lf 3293523) (lf 909801898902110216))) (node (node (node (lf 13624369291) (lf 1107962482066833420) (lf 13624369291) (lf 13624369291)) (node (lf 12416639129) (lf 1107996566927294538) (lf 12416639129) (lf 12416639129)) (lf 13577380161132323012656) (lf 783720904101576748)) (node (node (lf 47830836371463) (lf 9076897040647423164430) (lf 47830836371463) (lf 47830836371463)) (lf 1515697) (lf 16980599029) (lf 6862963501421172195358)) (node (node (lf 8412526040113757855906) (lf 7231871359099246788634) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 5436448841) (lf 3260709) (lf 9002650693891923230728)) (node (node (lf 97318524477583) (lf 1098968476817408036) (lf 97318524477583) (lf 97318524477583)) (lf 138003407790235) (lf 3309933) (lf 9076897037348888281096))) (node (node (node (lf 7527046286980976582794) (lf 7231817309306648477710) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 138001528610971) (lf 1126035154961088620) (lf 138001528610971) (lf 138001528610971)) (lf 136905641074869) (lf 954862087988478004)) (node (node (lf 12349284488) (lf 90167201529878) (lf 12349284488) (lf 12349284488)) (lf 1026937276964839556) (lf 3162371) (lf 7822239241346715402292)) (node (node (lf 100066833784994) (lf 909811794372542490) (lf 100066833784994) (lf 100066833784994)) (lf 1089990970954113170) (lf 3227955) (lf 7453178234893030866952)) (node (node (lf 16174686381) (lf 9002920926362240368678) (lf 16174686381) (lf 16174686381)) (lf 6376087583) (lf 3473785) (lf 882782497342144524))))) (node (node (node (node (node (lf 1204357) (lf 1125976880844029964) (lf 1204357) (lf 1204357)) (node (lf 168229171806260) (lf 9002956955159259398182) (lf 168229171806260) (lf 168229171806260)) (lf 1990885) (lf 3277179)) (node (node (lf 25840603750407) (lf 9224065669270903930894) (lf 25840603750407) (lf 25840603750407)) (lf 1548349) (lf 2023543) (lf 837769597188259894)) (node (node (lf 50031738740763) (lf 882796790993436694) (lf 50031738740763) (lf 50031738740763)) (lf 1646665) (lf 3293443) (lf 8043618184630142189620)) (node (node (lf 22542605918217) (lf 945840591391571994) (lf 22542605918217) (lf 22542605918217)) (lf 64327403610181) (lf 3522871) (lf 9224065665972369047560))) (node (node (node (lf 1543626759) (lf 7231871351402665394188) (lf 1543626759) (lf 1543626759)) (node (lf 134152768102564) (lf 9002920942854914785348) (lf 134152768102564) (lf 134152768102564)) (lf 16175112393) (lf 774708756306296856)) (node (node (lf 9346855575561) (lf 9076545759876487626766) (lf 9346855575561) (lf 9346855575561)) (lf 12684992669) (lf 13872528070710125068344) (lf 1080980469741125716)) (node (node (lf 12684861595) (lf 111057922768918) (lf 12684861595) (lf 12684861595)) (lf 129206509478091) (lf 3293455) (lf 747687706754334756)) (node (node (lf 19998818348) (lf 747687705345048612) (lf 19998818348) (lf 19998818348)) (lf 5973401685) (lf 3162443) (lf 9076545756577952743432))) (node (node (node (lf 110512261177481) (lf 9076707888363561631756) (lf 110512261177481) (lf 110512261177481)) (node (lf 135252682408119) (lf 9224480030123436720196) (lf 135252682408119) (lf 135252682408119)) (lf 68726792233005) (lf 1116982328255512604)) (node (node (lf 5704687645) (lf 945833994456023054) (lf 5704687645) (lf 5704687645)) (lf 17114325175) (lf 9372081034555501134042) (lf 6862999526919656341528)) (node (node (lf 270353) (lf 1108019656671526934) (lf 270353) (lf 270353)) (lf 13758980293) (lf 3326235) (lf 9076428662987640897544)) (node (node (lf 103365905588364) (lf 9076707901557701165092) (lf 103365905588364) (lf 103365905588364)) (lf 12765696389844703002650) (lf 3539291) (lf 945830695921139720))) (node (node (node (lf 42334217805837) (lf 747675606019391502) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416524441) (lf 1098993765584830546) (lf 12416524441) (lf 12416524441)) (lf 16443662547) (lf 954857689941966892)) (node (node (lf 10256777044238889312262) (lf 909811792090447894) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 1459212463857270853) (lf 115457138711704186634616894) (lf 6863008537417445982238)) (node (node (lf 30239724216359) (lf 9002758790178584969242) (lf 30239724216359) (lf 30239724216359)) (lf 1522266157846528083) (lf 3424553) (lf 882780298318888968)) (node (node (lf 104465350049934) (lf 9224480012531250675748) (lf 104465350049934) (lf 104465350049934)) (lf 1794205) (lf 3482023) (lf 6124958620587021942796)))) (node (node (node (node (lf 1335443) (lf 7748326142271943819276) (lf 1335443) (lf 1335443)) (node (lf 1482805) (lf 1098969576329019430) (lf 1482805) (lf 1482805)) (lf 1990819) (lf 3391869)) (node (node (lf 9961593097067841052678) (lf 7748371179367729233934) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 4094074925) (lf 8523800631) (lf 954865386523361338)) (node (node (lf 102815008776339) (lf 91266847391766) (lf 102815008776339) (lf 102815008776339)) (lf 1477229061658451976) (lf 3449251) (lf 9298113875234985246772)) (node (node (lf 10920724719606218145800) (lf 1098962979259252762) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 14295916741) (lf 3473729) (lf 7748371176069194350600))) (node (node (node (lf 1122313) (lf 747674511339733004) (lf 1122313) (lf 1122313)) (node (lf 3825655831) (lf 945863681269973060) (lf 3825655831) (lf 3825655831)) (lf 16712081609) (lf 954852741401444376)) (node (node (lf 82209907429036952849072136) (lf 882783599538503694) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4228341815) (lf 2056315) (lf 1135026963804553306)) (node (node (lf 34636696838159) (lf 115455969345558) (lf 34636696838159) (lf 34636696838159)) (lf 1053955576194228362) (lf 3277077) (lf 91268123050022)) (node (node (lf 3288703013) (lf 9224119724561060380708) (lf 3288703013) (lf 3288703013)) (lf 5973385289) (lf 3293515) (lf 882780301003620360))) (node (node (node (lf 900812294652502148) (lf 9002956940865608237068) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3825655833) (lf 9076743951245441122378) (lf 3825655833) (lf 3825655833)) (lf 62129856700463) (lf 783715955963707422)) (node (node (lf 151738242203676) (lf 78072708431886) (lf 151738242203676) (lf 151738242203676)) (lf 499769) (lf 9298289549712696230074) (lf 6641539521041959993372)) (node (node (lf 29140078370853) (lf 7453223280784909303834) (lf 29140078370853) (lf 29140078370853)) (lf 1695823) (lf 3490077) (lf 6051171642093026263048)) (node (node (lf 4228243495) (lf 9002956954059747770404) (lf 4228243495) (lf 4228243495)) (lf 14698569883) (lf 3440993) (lf 74774173548552))) (node (node (node (lf 86321394720901) (lf 78072573509646) (lf 86321394720901) (lf 86321394720901)) (node (lf 499771) (lf 1108000964973805650) (lf 499771) (lf 499771)) (lf 2007157) (lf 1135001675037114412)) (node (node (lf 3825410071) (lf 1098962979258581014) (lf 3825410071) (lf 3825410071)) (lf 112713432342661) (lf 140204511772862) (lf 9297996769550045495326)) (node (node (lf 2751782919) (lf 7748515301152875118618) (lf 2751782919) (lf 2751782919)) (lf 120410953392339) (lf 3244331) (lf 74774172844040)) (node (node (lf 7583703057) (lf 882796793812254758) (lf 7583703057) (lf 7583703057)) (lf 2072781) (lf 3309941) (lf 639588120148426764)))) (node (node (node (node (lf 13221568645) (lf 7231862344203410636812) (lf 13221568645) (lf 13221568645)) (node (lf 434213) (lf 1107976775717994534) (lf 434213) (lf 434213)) (lf 1876133) (lf 3539325)) (node (node (lf 113810124972175) (lf 9076536752677232869390) (lf 113810124972175) (lf 113810124972175)) (lf 8389107741) (lf 136905775308983) (lf 1144016570873266234)) (node (node (lf 8043618172539944263818) (lf 909834881834975254) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1646729) (lf 3178761) (lf 9371927876426256826426)) (node (node (lf 11879653543) (lf 1107970178648227866) (lf 11879653543) (lf 11879653543)) (lf 134154714497220) (lf 3195205) (lf 9076536749378697986056))) (node (node (node (lf 40133852274697) (lf 7748515293456293724172) (lf 40133852274697) (lf 40133852274697)) (node (lf 3691307031) (lf 107759522381892) (lf 3691307031) (lf 3691307031)) (lf 136355549839528) (lf 756694358065217564)) (node (node (lf 96766755192972) (lf 9224254820455253835790) (lf 96766755192972) (lf 96766755192972)) (lf 8523341871) (lf 69827243499579) (lf 6862900443329807499280)) (node (node (lf 104464276209806) (lf 1126015363751493654) (lf 104464276209806) (lf 104464276209806)) (lf 44535388921925) (lf 3277079) (lf 6051162634893771505672)) (node (node (lf 7315234853) (lf 882795694300626980) (lf 7315234853) (lf 7315234853)) (lf 8120901657) (lf 3162451) (lf 9224254817156718952456))) (node (node (node (lf 13624254603) (lf 1107962482066817036) (lf 13624254603) (lf 13624254603)) (node (lf 8120639513) (lf 1107996566927278154) (lf 8120639513) (lf 8120639513)) (lf 69826438094895) (lf 810740302842593320)) (node (node (lf 47830433718279) (lf 1098956382189502478) (lf 47830433718279) (lf 47830433718279)) (lf 1564849) (lf 14020102025499227619388) (lf 9297996768450533867548)) (node (node (lf 160532187643941) (lf 9002749782979330211866) (lf 160532187643941) (lf 160532187643941)) (lf 13893189774) (lf 3178789) (lf 7748272096877392019464)) (node (node (lf 7449468943) (lf 1098968476817391652) (lf 7449468943) (lf 7449468943)) (lf 138003407855819) (lf 3178861) (lf 1098953083654619144))) (node (node (node (lf 6346382602072256233604) (lf 1125977980355657742) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8254873627) (lf 134148204118124) (lf 8254873627) (lf 8254873627)) (lf 1675405039931916340) (lf 900818892459933748)) (node (node (lf 12349284488) (lf 882795691481792534) (lf 12349284488) (lf 12349284488)) (lf 954875284611965060) (lf 1056893) (lf 9371783753541599313964)) (node (node (lf 10846928735012546469894) (lf 9076680874462378754074) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 981902380739747986) (lf 3359023) (lf 6051225685288554807304)) (node (node (lf 16174686383) (lf 7748542329347709157414) (lf 16174686383) (lf 16174686383)) (lf 6376087639) (lf 3408249) (lf 9224011624975863758860)))) (node (node (node (node (lf 882795696314450053) (lf 738667312084975628) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 134702591025317) (lf 9224480013630762303526) (lf 134702591025317) (lf 134702591025317)) (lf 974959) (lf 774708755769425936)) (node (node (lf 927828394321764490) (lf 7748380186566983991310) (lf 927828394321764490) (lf 927828394321764490)) (lf 16980091067) (lf 1144050111280234678) (lf 1117004868713644108)) (node (node (lf 1946378253) (lf 1098986069003108374) (lf 1946378253) (lf 1946378253)) (lf 1486237360290627659) (lf 3244301) (lf 107760797122582)) (node (node (lf 11879653541) (lf 9224480007033692536858) (lf 11879653541) (lf 11879653541)) (lf 103367511432038939215151126) (lf 3342661) (lf 7748380183268449107976))) (node (node (node (lf 9740205152083120300038) (lf 9076680866765797359628) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 93696104730989123407757334) (lf 1098986069003452484) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16846250187) (lf 837759151358033948)) (node (node (lf 14094123155) (lf 9002920913168100835342) (lf 14094123155) (lf 14094123155)) (lf 12819325087) (lf 1702429936633724986) (lf 6641584554839210524696)) (node (node (lf 12751986830) (lf 137447141638166) (lf 12751986830) (lf 12751986830)) (lf 59928820162629) (lf 3522841) (lf 7748263089678137262088)) (node (node (lf 103915460010125) (lf 7748542328248197529636) (lf 103915460010125) (lf 103915460010125)) (lf 50033349713947) (lf 3342675) (lf 9002920909869565952008))) (node (node (node (lf 909811796654784651) (lf 1125976880844750860) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 16711622839) (lf 1126010965705211978) (lf 16711622839) (lf 16711622839)) (lf 13577380161132188794928) (lf 810742501865848876)) (node (node (lf 47832447049751) (lf 9224480000436622770190) (lf 47832447049751) (lf 47832447049751)) (lf 104466222612656) (lf 139105067245757) (lf 6862972508620426952734)) (node (node (lf 8412490009117514285188) (lf 7453232287984164061210) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 7583965257) (lf 3309861) (lf 9076437670186895654920)) (node (node (lf 105015105872015) (lf 1107975676206366756) (lf 105015105872015) (lf 105015105872015)) (lf 1126020317460381850) (lf 3342701) (lf 9224470989938833129480))) (node (node (node (lf 7527046286980775231620) (lf 7748326143371455447054) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 104466222637210) (lf 1108019656671527022) (lf 104466222637210) (lf 104466222637210)) (lf 9298276040563618513108) (lf 981883685752750132)) (node (node (lf 1269787) (lf 90167335747606) (lf 1269787) (lf 1269787)) (lf 14430101705) (lf 3195139) (lf 7896026217641687826484)) (node (node (lf 100067236438178) (lf 909811794506760218) (lf 100067236438178) (lf 100067236438178)) (lf 1744981) (lf 3277107) (lf 7748326140072920563720)) (node (node (lf 11879653521) (lf 9076707902657212792870) (lf 11879653521) (lf 11879653521)) (lf 6376054815) (lf 3539321) (lf 76973061881868))))) (node (node (node (node (node (lf 1335429) (lf 6051225687487578062860) (lf 1335429) (lf 1335429)) (node (lf 20535754804) (lf 9076743931454231822374) (lf 20535754804) (lf 20535754804)) (lf 1876131) (lf 3309947)) (node (node (lf 43432789794823) (lf 6125057700878335901710) (lf 43432789794823) (lf 43432789794823)) (lf 4094124085) (lf 8523817079) (lf 981884785264377910)) (node (node (lf 1270046982769180699) (lf 909818389160312854) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 44535120437257) (lf 3318163) (lf 9150422829054728552500)) (node (node (lf 26940786663433) (lf 945840591525789722) (lf 26940786663433) (lf 26940786663433)) (lf 5973385285) (lf 3350935) (lf 6125057697579801018376))) (node (node (node (lf 2617368583) (lf 7453232280287582666764) (lf 2617368583) (lf 2617368583)) (node (lf 134153036538020) (lf 9076707919149887209540) (lf 134153036538020) (lf 134153036538020)) (lf 16711983305) (lf 810737553325326360)) (node (node (lf 26939175837705) (lf 9224119712466432475150) (lf 26939175837705) (lf 26939175837705)) (lf 16980091053) (lf 16712130805) (lf 1135023665269669972)) (node (node (lf 12684861581) (lf 111058056986646) (lf 12684861581) (lf 12684861581)) (lf 129207314800843) (lf 3457297) (lf 909818389160312865)) (node (node (lf 19998916652) (lf 747687705479266340) (lf 19998916652) (lf 19998916652)) (lf 5973401673) (lf 3195211) (lf 9224119709167897591816))) (node (node (node (lf 756688309946753156) (lf 9224281840953506480140) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 135252279746726) (lf 945866979670638666) (lf 135252279746726) (lf 135252279746726)) (lf 1639378441600868428) (lf 1134996726765027356)) (node (node (lf 151736094523416) (lf 9002956941965119864846) (lf 151736094523416) (lf 151736094523416)) (lf 12819226783) (lf 9372081034555501134010) (lf 7822230218754297856024)) (node (node (lf 1351843) (lf 1126035154961088534) (lf 1351843) (lf 1351843)) (lf 112713566560397) (lf 3375389) (lf 9224002615577585745928)) (node (node (lf 103365704188044) (lf 9224281854147646013476) (lf 103365704188044) (lf 103365704188044)) (lf 12765696389844702937114) (lf 3318163) (lf 9002956938666584981512))) (node (node (node (lf 1206988891270283277) (lf 882783596853772302) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 16711622825) (lf 1108000964973789266) (lf 16711622825) (lf 16711622825)) (lf 16846348531) (lf 981879287706239020)) (node (node (lf 10256777044239291965446) (lf 945840589646282774) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 178125984563269) (lf 115457138711704186097745982) (lf 7896044219945569435678)) (node (node (lf 3154452519) (lf 9076545766473557393434) (lf 3154452519) (lf 3154452519)) (lf 185823237144659) (lf 3522857) (lf 909801896485765128)) (node (node (lf 3288719401) (lf 7453367402570055188518) (lf 3288719401) (lf 3288719401)) (lf 1745101) (lf 3506545) (lf 7231763265011608305676)))) (node (node (node (node (lf 89070240874628) (lf 693631315676971020) (lf 89070240874628) (lf 89070240874628)) (node (lf 3825639461) (lf 1107976775717978150) (lf 3825639461) (lf 3825639461)) (lf 133056612303010) (lf 3416479)) (node (node (lf 9961593105863934074886) (lf 738668411462385678) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 8389107765) (lf 13798732086666477617206) (lf 963872585778118714)) (node (node (lf 6862900449933387776138) (lf 1098969576328445974) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 12101460473106039078920) (lf 3482023) (lf 8043618185729653817398)) (node (node (lf 101716168335525) (lf 1107970178648211482) (lf 101716168335525) (lf 101716168335525)) (lf 16443416787) (lf 3522881) (lf 738665112927502344))) (node (node (node (lf 22541666164743) (lf 9002758782482003574796) (lf 22541666164743) (lf 22541666164743)) (node (lf 4228309031) (lf 9002956971651933814852) (lf 4228309031) (lf 4228309031)) (lf 16712081577) (lf 981874339165716504)) (node (node (lf 79724190736521) (lf 882783599672721422) (lf 79724190736521) (lf 79724190736521)) (lf 4228341807) (lf 69827377979483) (lf 1144034163059310682)) (node (node (lf 86441664369572614550798358) (lf 115456103563286) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1053962173263995018) (lf 3293461) (lf 115456103563297)) (node (node (lf 3288702989) (lf 7453367401470543560740) (lf 3288702989) (lf 3288702989)) (lf 8120901717) (lf 3342667) (lf 882780301137838088))) (node (node (node (lf 900812294652559497) (lf 9076743917160580661260) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3825639465) (lf 9224317903835385970762) (lf 3825639465) (lf 3825639465)) (lf 8523735119) (lf 837759151492251678)) (node (node (lf 17044108140551) (lf 1098956382189486094) (lf 17044108140551) (lf 17044108140551)) (lf 96718788214909369626001440) (lf 9372076526007534436538) (lf 9371657643955939688476)) (node (node (lf 1315079681447624741) (lf 7748371185964799000602) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 61028197556239) (lf 3359007) (lf 6124958618387998687240)) (node (node (lf 3154436111) (lf 9076743930354720194596) (lf 3154436111) (lf 3154436111)) (lf 16846119115) (lf 3514795) (lf 1098953083654602760))) (node (node (node (lf 95117487743109) (lf 78072707727374) (lf 95117487743109) (lf 95117487743109)) (node (lf 516155) (lf 1126015363751723090) (lf 516155) (lf 516155)) (lf 68727597867093) (lf 810743601377476654)) (node (node (lf 5972893719) (lf 1107970178647539734) (lf 5972893719) (lf 5972893719)) (lf 117111478853765) (lf 17114808510) (lf 9371783745845017919518)) (node (node (lf 3691372583) (lf 882790196608270362) (lf 3691372583) (lf 3691372583)) (lf 118211795902611) (lf 3260715) (lf 1098953083653898248)) (node (node (lf 11879702701) (lf 9002893904764476096550) (lf 11879702701) (lf 11879702701)) (lf 1679517) (lf 3342709) (lf 639588120282644492)))) (node (node (node (node (lf 11074117765) (lf 7453223273088327909388) (lf 11074117765) (lf 11074117765)) (node (lf 7852171301) (lf 1125991174495911974) (lf 7852171301) (lf 7852171301)) (lf 16443547845) (lf 3359103)) (node (node (lf 113811198713999) (lf 9224110705267177717774) (lf 113811198713999) (lf 113811198713999)) (lf 12685107381) (lf 1144050661371822294) (lf 954875282128011340)) (node (node (lf 8043618171440365453450) (lf 945863679390810134) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 13490495625) (lf 3211529) (lf 747672307484598280)) (node (node (lf 101716168335497) (lf 1125984577426145306) (lf 101716168335497) (lf 101716168335497)) (lf 1761367) (lf 3227973) (lf 9224110701968642834440))) (node (node (node (lf 40134926016521) (lf 882782500026875916) (lf 40134926016521) (lf 40134926016521)) (node (lf 7986405415) (lf 1098986069003436100) (lf 7986405415) (lf 7986405415)) (lf 131956697792680) (lf 774708756574732316)) (node (node (lf 96766755192968) (lf 7748542316153569624078) (lf 96766755192968) (lf 96766755192968)) (lf 8523341855) (lf 1702429936701104186) (lf 6862963493724590800912)) (node (node (lf 10671571086) (lf 7382859798) (lf 10671571086) (lf 10671571086)) (lf 59928551710789) (lf 3375385) (lf 6124949611188743929864)) (node (node (lf 7315234829) (lf 9002893903664964468772) (lf 7315234829) (lf 7315234829)) (lf 1794139) (lf 3227987) (lf 7748542312855034740744))) (node (node (node (lf 10403045515) (lf 1125976880844734476) (lf 10403045515) (lf 10403045515)) (node (lf 12416639157) (lf 1126010965705195594) (lf 12416639157) (lf 12416639157)) (lf 1974385) (lf 954855490918711336)) (node (node (lf 47832447000599) (lf 1107963581578461198) (lf 47832447000599) (lf 47832447000599)) (lf 1548473) (lf 14020102025499227553852) (lf 9371783744745506291740)) (node (node (lf 160532187676709) (lf 9076536759274302636058) (lf 160532187676709) (lf 160532187676709)) (lf 5436465225) (lf 3195173) (lf 639585921125171208)) (node (node (lf 61026049777679) (lf 1107975676206350372) (lf 61026049777679) (lf 61026049777679)) (lf 120410684874907) (lf 3195245) (lf 1107960283043577864))) (node (node (node (lf 7526974222789667537028) (lf 6051225688587089690638) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8254873627) (lf 135247849963628) (lf 8254873627) (lf 8254873627)) (lf 1675407238955171892) (lf 918833290969448500)) (node (node (lf 1253512) (lf 909817289648668694) (lf 1253512) (lf 1253512)) (lf 1026932878649892996) (lf 1056889) (lf 7822230230848925761582)) (node (node (lf 100617059377319) (lf 9224254827052323602458) (lf 100617059377319) (lf 100617059377319)) (lf 1089988771796639890) (lf 3162419) (lf 6125012661583527231496)) (node (node (lf 11879686313) (lf 909818391442309158) (lf 11879686313) (lf 11879686313)) (lf 6376087631) (lf 3424633) (lf 738667307118805004)))) (node (node (node (node (lf 1006706695) (lf 9002749775282748817420) (lf 1006706695) (lf 1006706695)) (node (lf 134702859460773) (lf 7748542345840383574084) (lf 134702859460773) (lf 134702859460773)) (lf 909351) (lf 810737552788455440)) (node (node (lf 927837190414786698) (lf 747675610717143054) (lf 927837190414786698) (lf 927837190414786698)) (lf 12685058221) (lf 2039929) (lf 1135019267223158860)) (node (node (lf 10478020867438799962124) (lf 1107993268392067094) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 181424653697099) (lf 3293453) (lf 747682203089248282)) (node (node (lf 12416524453) (lf 7231871364596804927524) (lf 12416524453) (lf 12416524453)) (lf 12618104422856315822102) (lf 3424585) (lf 747672312182259720))) (node (node (node (lf 9740205152083657170950) (lf 7748542315054057996300) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 135802102669479) (lf 1107993268392411204) (lf 135802102669479) (lf 135802102669479)) (lf 16779141322) (lf 918823944650850332)) (node (node (lf 3557007385) (lf 9076707889463073259534) (lf 3557007385) (lf 3557007385)) (lf 17114325179) (lf 140204713140467) (lf 6641602569237720039448)) (node (node (lf 270367) (lf 134148204118038) (lf 270367) (lf 270367)) (lf 44535388872717) (lf 3244315) (lf 630578721870413832)) (node (node (lf 846773498580074636) (lf 909817291930681380) (lf 846773498580074636) (lf 846773498580074636)) (lf 67626072694811) (lf 3359063) (lf 9076707886164538376200))) (node (node (node (lf 1155085) (lf 9224479999337111142412) (lf 1155085) (lf 1155085)) (node (lf 12416622761) (lf 9076897073632771997770) (lf 12416622761) (lf 12416622761)) (lf 1974448) (lf 837764099630121004)) (node (node (lf 47832446984199) (lf 738675003700232214) (lf 47832446984199) (lf 47832446984199)) (lf 1613893) (lf 16980549821) (lf 6862999530218191224862)) (node (node (lf 8412526037914533249156) (lf 7748380193164053757978) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 7583965201) (lf 3326245) (lf 9224011622776840503304)) (node (node (lf 104465417232550) (lf 1125990074984284196) (lf 104465417232550) (lf 104465417232550)) (lf 1794261) (lf 3285391) (lf 9224479997138087886856))) (node (node (node (lf 7527046286980976582788) (lf 693632415188598798) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 137451705696443) (lf 1126034055449444462) (lf 137451705696443) (lf 137451705696443)) (lf 9298276040563618513076) (lf 1080962877555081268)) (node (node (lf 32437673631771) (lf 1098968476816801814) (lf 32437673631771) (lf 32437673631771)) (lf 1687752) (lf 3227907) (lf 8043600170231632674868)) (node (node (lf 1384489) (lf 9002920919765170602010) (lf 1384489) (lf 1384489)) (lf 64327135158341) (lf 3309875) (lf 693629116653715464)) (node (node (lf 16174686377) (lf 9224281855247157641254) (lf 16174686377) (lf 16174686377)) (lf 8523603999) (lf 3187075) (lf 76973196099596))))))
set_option maxRecDepth 524288 in
private def p24252 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x81a5b1c4fd0b5e0c7a5b0caa10c0109ee12c824484f309e413d4b5f8432081a2f5c41b0bd509ee13d82dc8beb17d430684d496bb15942bb434b86960bea5adc33705cd2d66052806896af09b42c74b55866e2d4e1c082ea96a305fc0a94b4f845205f25a6c32316970e5c5a4c34d06052c961de82ff06020d341cb8323159e1732554cb25069a0bfc18282e70b2e1674542855f15512d1e17f85b7069a15b41914b45804214125a1c3670b7615725a0c2ff060a0b9a59fc215164d2c461c1821916212cf6114850182fa05ec0e4817f0a012cee5938157045215640be8a850392069259cc3bd0b9a09c42db8aaf150a08a40d48b37839205f259ac305069a0bfa280c50103492cce23184db09992cc61c085e8965f007c05284ff0a3a01a2596c505165715742b88aa89653085c593c207154b2a940ab4b25836a0cdc58d831e964709c458f4b218b2e162c2254b1b8b4a16bc2aa8af38a162aa60a986d9834a1b5e0bf81c902f118660298aa88c1f118c36b460184e217fe10481a70bf308340d58160888f134422b84468be7106c00d82fa8bd7006c0b045e986ce2ae417545e1828e118c2f045e5840e14ce29980e48bbf0cec18f45d9877a09c4191820b0ba716042d745d1869a0c8a2e6c3bd06d5154e09f85528b9713d430745c7802a1b622c3c4f51635129627b84a4894713dc251411f8282047a272c4f309c9139e27984e68153051405444a189ee1282079c14301e5135627a84d489b313d426c44d789ea135a27ec58709f916062c385808a8b161c2a245318b0e14c228cc5870a31150e2e385428a5f171c297451f8b8e147a2d8c5e50b6100ae2fc802a8b3f17e42cf44238c32108a2e0c6190b8117262ef85ea8a83177c2a0452d8bbe14b22c5c5f30bb114762f9851c8a2f180428b45658bfe17a2211c5d3084510062e884008a27173420045098b96100227dc5c9080100ae289802a800313ec00044fd8a1200021fcc4fd00010f0e27a83f9095e0f0a097c13f025d02b60a280ac826304fc09844f980362bca055c1450155117627c845c82f305240bc417b829205ea0aec14702b9057e0a3815e82b7051c0ad4161828e0582167c18d059e162c2fc8564963f082c2be81a695571344266458f859e1004555858e95af0df41b345898b120b3a2c8c2cf0b22163a566c20b0c3706a42becad70af9079602880af00f107860f082d503c915d630c85748c0b08a410545ad897a2b342d645038a0600022e7c0a5011d14962e385248b87177c30243c3878613942e185cf0c352c761e08322953712f4565836a8ae715cc25e85870c11179e09580250a4702440008a9b0a4514f62f3853c88b713e422d4b1b852a135a2e2c25b01f1154e09783c50b8a154a560c0011582041a58cc055065517f618885fc8bcf16442d145298bce173c29440ab83da0d7c05545fb80a617ea58bc461161b10442074715802a2c32378c6130a9b173c2a646ef88c2103a36cc31300991b5e20b840e8d9f1bbc36c86d7020a1b3a377c6f10dde040438a46f1820603fc3784b1584ea2aba589c277034d183e14a84d50c1e1282579c41b05f114e616780f30b1617e429c45fd882610ca2c2caf3059d14462fe823d0a2216122c1c6190b05149e02c800e8a1f143c29345c58a2217122a7c6190a9d17c630085f096230d9c556820695ff0eec57f4b0f828e10640af4b0d862e0bda585c2eb16072c0c0aa45fb8176003a2d0c5fb0bca16822b3c5110acd2c2602a800e960f016c007445d83da0d7c22e460f8bea1836307860c960b0bac2ce855f02ad2c0e2ae859b8b8e166a580c465081d2bfe1398aae95fb0dac2dcc0010b72177c2814afb81d6000401f84fb0a2b17fc28a470f87821c3a57cc0bb00ae003a57bc21b02ad2bd61dd836895e72ba42c5450d880214342e645f7859e162c286c50d0bee128a08ac053001d044e08a800902252bc61ef83e105f52bbe0a3814903452bb6233849695d709cc1054aab8a221742299caab0a652ba628685f68c2f186430b4ae78c0214ca0bec14902f92b964e883bd138d2b8e1b4810b15c316dc29fc5f30a7d2b7e20982f895bb13a424c4ad195a214ca56dc467081d2b6615c827c95af177c2b74ad5938a10744e04ad386660c7a54bc31f152e069a568c6010b4d2b3e2b685b6959b171c30345e38be6148a2c6c4f908b60b3c2f185e50b192b2e2db86038be6180a564c4010b8218642e445e18832103a2dfc6190b7d16ce2f086190b6517562ff85d4958f0e8424d45358bbe14d254eca9d06452b1628381a889ff13fc0004ac3839e06a2560ca9b0a7d2afe0288aa88a17142c2b945078ae2141600085070a0916a61918a970351148630085208adb17cc2d445018ada054c28085588abf142c2af4abd80320d1c17d4abb8aaa15a255cc5930b692a360008a8d02ad14ae2ff852a956f04740844ab584122ab41b445bb8b8e16ea559c5df0b712ac61888432955f0dac1058aad8b76171c2bf4aab8c0215e2554c019001d2a9e08e80cc954b15dc2aac5ff0aa92a8e10b82088a3717fc28d4aa18bbe15f254fc321153b00042d48a9b8be613fa54cca9305cd2a5e2b88a958b8e16b2549c5a50b2717fc2c94a9182aa2a3e0008a8d8aaa17fc27d4a8b8022102c544c051001d2a1e2b881a8950b17cc2b645618c021582541c1d10351) (q (ReplayFast.packedGroup 6 0xdf41db8378981f08a40bd4bfb8e822f6c3ff4bf98a0e069a5cac19302f52cbe28e84fe8b4b10540d08bf91802057227cc0890b4a2cbc21084f916db064c5f7817b16b707241148acc89f32e5427c8b6d17f6051c5ad8c0e97f706dc6084b5b972a305c106841517f60c7c104834d16b615fa60bc41502c206ac608cbc7034d2cbe04484150b4a051c2108b9509f22db45978c11032630565f7815d182705ec160829f03de095c16e4c1184e2258c57c88a116e62432597c271082a051c0b0815f0356064c0d089630f422be42fd88a1165e20b25b6c41513da064c0ae8b6d02bd13e6188838d09f12e5620a8333066e2e540c9815d02be0d745b64b95866e27b41888b94981f258c2fd882c981b10542074c0586fa0dca5e0c3d901762a5a5b9c02517852b4e09c80a08b4b02242d28ad316e62f025d2c29f03de0b725b9c41503262e945f88b7314592e960d581b702ba005c4254b73866e3012569c5a5084202245698ba5002e2dcc0db81a5181a15c40c9859b16aa27b25b9c839066e2d5459885970ada2dca606c089174a004c56981a50ae22a545b98c0d066e2f1a606c9ed0f5e05ec1148bd2974b2b4c606819317493036569841502ba057c0d581a50ae2166c5aa8b6d853e27b45f7817b03de095c5b64c0b8a0e0692604c37f08ed301e11b820697730cec19b882485c70b8c2cb856d063e0d345dc8302980b2f1c0d24c038002164c5ee4c0183f6117a564cae909490f1656483c49713006c5c44b97804613f25adc59b05fe0c145ad4ad380362e3c5698311072e16ac5cb84f896f315b41904b0f96f22d5210ec19f043a2c3a5ffc3b706d12fce1cd8bd48b4b07240448bef0842280c5f984210b4a27b419b831f069a0c0c1cb8b3097fb005c5444bbf87162f722d2c5a50b262d545df4bfb8b5e142c5b085aa85c70b8c182830117730e5c5dc4bf9882a068418a843697ef0d9c5fac305072e0c025f9c08917e3006c20d8b8986222e2427c4bef832605e25cfcb9f0b5d1816302817c97ab08e45b54adf84e22b32044c41d0111123e138877686db0c5c56f408997aa123c044848506da02ec4a988fd047209c4566820b03922a840bc8b8317d7066c3c8436d97c626d419b8bd706da100c5f58791062a066c0bc8bed886e07d60fa845e97d70df45f488fc86db2f8c5eb837d11fa26d42358beb0f220c540cd830102f205ec1b682c109e20fa42624beb866e2fa6010826697cf22445f2c02509f92f8e1c68bd697c3166c1754bdf804213fa5eec33705d52f6e0108bc389fe2e742b68bc297b3082c2f8caa10a0501fe5c1823904e217c203dc07f000601ea5ebc46b07960de25eacbb701112f4e5b5891a97a30b040f14bcf84522daa5e6c19b002201325e5c27104152c6e12e84aa95572aac23b4aa98472082a247c089091e2aa44e54ad388260c4456982fe955306d458d8a2d066e2aa258dcb1b179629aa58dc417036a0c4417f834d16360c7c199833b05ee00644254bcb836a14041148b289793156454281a68e5b0084547472b834e15f4104424986260c02123c24905a6091a044c4210111154e1fd85528aeb104c1aec31105ed022604489a684cf2de4175408984ce108419b808903b32f142ae4089866e2f1c0da8153034a079c0d382af02ae0a1c12783370e561cb42c4835d0aea16940ec831f011200025e3c571178b166c54a82e717872cd418f4267836a123c5e0846b177e1214209831105fe0d3413384211729099e209831f0b4a15542ea844b0892134422b8437086605fc1338151095608341c88482978310845014ad3869a2b4c17b4bbf884227b25dec37716a3001417d4a9788d60dea247cb51152e2cc42474bb986ce16dc2da856d0b260c7c59a82e2973b2de4173448f883a123c5dc89b4970700842814b51952e123c5dc839706060d3418f85a50b260c04182839b16b623d254bc41d1772123c19b89b4891f107424745a786462b3c1b4448f891e2ee40db85a68be32a8410545a786222e3440e448f97262d445dc831105fe0d345ce831f152e169c2d285ab0b5e09ac2f885d51566142c0d281c902fa08a420984490896115c2688433093e123c2708b8309912e76188841317392eee0ca817897732d445dbc1b517552ed600f886697670e0c1b34bb188c62c325d7c21515420822292c5250ae12eb611c8b3e97572cf459f4ba984722dea5d3c5b906cd2d462108b51083a2e964f68ba3866e16365d18b3086bb0abc2aa85930baa055c0a982e708920a1c12781e706ba16325d1c39717430c0c180834d060a2a6418f4b5188422d425cfc50b0349132e18882fe8993132c20484c8973b0ccc19d82f7003220725cdc18502a52e660ea81a4972f0df45598366970310744864adf802a2b7a5a8cb51083a269a5a8cb93036a1074209831105fe0d345c0855d0bb62e54224845716a210da5cac33306760bdc00c882c97270e5c5c74b91846e2b325c7c31106012e36209801917172b7c5c4c3e705ed2e1e21b8433170b099c2554b83876e0daa5c0ca950b760c7c1998ad705e52dfe55d81a496fb104c2074b7b842e081a5bcc59300012dde0da815696eb073c0d24aab84d62aaa5b9c39707360c0c1a6831f066e246a5b8c22902fe05ea5b7c01f09f92db616082dc96d703ac01080e50a6a140a5b4c01f0a092d9e2828b658afe) (ReplayFast.packedGroup 6 0x66c0bc817b03ea31c421d432d911a224c16f839508060154448841d112a0a044318d49072e03e45988ba706660084196874d05fa2f326a5c19b009935264318d2b0e9a03dc07582190d8d343668682ea84b7096c1c58d479a6e228a6a1c42111ad34de20f88d484b7350c12d841f1136227c19b8bdd0b2e16742b68d3710c9350e12d88a1117623345ee859d10de30c601484fc84b7096c69e8d43083e30c26a2c0eb019130c646a842111ae0e846a08d2b06661d640c28c309a87228c4508405083a22941d0889f1a820ccc17585990b92085c23b84d3114e338c54b4d41880634fe1e48cf09a7b2aac443425b84b62aac20f886f083e349c46a4c93883e2312555c41f1121096e44388a3113a096c44d84050806227c6498bdd0b3a16642c08ab30b920da41db821715562a8a12dc8a104b634ee20e88a484b7219444e80551146100c12d8c6d87be0f9c197425b913e34ec695874f080a086c07586c718da03d412d849a9a770e5c69cc3670b6a164c69282ea9a6f13f418f8021069a071c3a74d358716236a699c34d038d34c66638c769a5316746944d2f8aaa15dc5514d2d978e05c40d24d2b862a0c0254fc3bd153d34a660d82e89a4f00a42f88c53842e314a692c21b0aaa159457b84451811348e19b8bdd0b2e15b45a4831e9a4308a41024d1f90d20cdc4364c939136229c44f83bb066e324a68ec27319a9346e1388d198be22a8a68bc229093534561388aa298fb15fc1db859b18fa0cba689c275077e2ad2688c1b51185343e1c588c698ff0cb41988333076e31fa686c3b71a0d342e1968d0987c20cc2683c333065d34160668af719d3046c0d5807c8b7316e41b44539828614e22fac1430be914360a1850c88b7015467441e983d2116a637c29318dd0126008804899eb0ed467a4d03876a329a65dc0591975332602a8cc898ef10f463b4d01858604e267fc2cb027933f613480f899f7099407c4cf9842a055222dc44d08b533de16d82d9044114de079823d0b0614da67ac255094514e61da82550a7133ce235840e8da703fc3694cf180aa0cba25fc4bf16f933be23483a106f52ebe5d7856e8b8317042a343c789660f1a676c411094e10ca675c411094e10d22fbc34f03aa2e7a2fac255076a17da273c3ff09cd12962fa84a48a1b13dc12a83b50a192e460e88b9099d30d1c00c8af1065d339e0028ce5833605ec2e2804c99c7002421e83d518ee0f9c1b94ce1818a0baa66fc3e11665337617f830319b70c141cb8ca299b30e0c1c089b699af06cc0a94067828205140334cd5836a2a92669c29f0441149629281a899a3140c2968aa1019a040c1044ccf803e0d3c54e4ccd8b322acc662434b80320d2a665c409080611f4131848299930d1c1954cc788d6319a662c38106d1330e1d08302998306cc55381570a5a156a565c011151112ee1b48acb097532fe1888413086d2abe1cd8aae997b0e0463f4cbb86a6027265cc215154b2a941044cb7842a082235ec2150d7932d6253847e9593047c564854899670a5426a4cb18822129c21c4caf817e0812261c4c309dd065e0cb8c9b009d32b612f825702f500c6297859b0a0a032c01882e899570efc1b541c7862a0bfa0e1c1c305b2071a654c1ed06be116a289c3350a25329e12a84a0994b0efc1b441bb837606f416e4ca386ce2ae655c82e8994301641a9832c993f10f456d4c3d8a621672609c191002610545f7815f182630f264ec41b02bd326e12d817a99330b2c09d4c97832609740bd4c9583e6025c05a4c9386fe31fa648c4d308ed323e1dd85a6991b004c2d24c8b81d600fa644c3bb159d2a5e1ea8a96990f066c0bc4c85869e0c8a567c323159e0daa641c38b05d1320629885bc98ff31ec1754c7d86660baa63dcab906d131e6199807698ef0f541974c75866e0c7a639c43d065d31c624a8b1a98df0194222811f0de2135a636c26901f531ae215840e98d310540ad4c6787c231961f3837898c701f403b81f9016d0a0e012852115ce02445a580e68503066411f817a844f0a041688282844b089c16b822498c306d42804b0396060ba262fc1b70349139e15b84e698bb2e0c29a80e098b70dfc2f44c59872e2c4262bc0bb07b20442024c0af00911bce379870a8157047c055850f0a9518160e48604987f0c8c1a68c3f0605315613b81a898a708d41034c5184e62b32627c3c104ee16a2379c4430de531360db8b9e83cb00440f24c4b952a1572624c3bd06d1311e5508206962b0efc58a4c4583920282621c58b08912a6e2718a9a8dcf016c1eb832e8a4b149404846e58dce1b9406b86ba80e301c405c4c418292103a61ec013187930fe1cb836a987b06440ae4c3b843605525cfcb9f063d30e61398ac48ae715cc0d44c37848a05ea1b2c5bb0b360dfc1748bf506c9117622e8529015517ce199837d0be530d61dd836a98670c142194c31842e2c2a617c19102f130b654281a8985709cc58f4c29833205ea613c1e103c607c40bd4c2588d60f6405d8378984707cc05c4c2183922d3a60fc0e9009930760c98bef02f6057c12b82c104892e461388b9098370c141804c19826607740504c1787362daa5fdc41d09f3022427c801b0026005c2108c17066e2f1c5fd81b7034a07245f787a117b6243260bc8390f5e27b40db8bef0392246c0d280210a0d304619b82eb0642))) (q (ReplayFast.packedGroup 6 0xe042018df71c0315746ba4dff883e221a5ffc02517fd37f620f89529bf710744ab4df9842e2dde2ae8b769bef00242cd85bb1a1937d607e80bc9be734244484df18822100c0048d09179a224c3c981d5185b30b45ef4def836a35ca6f5c1b51bd537b62088a129bd700945964de9858a13ba684cca106a634226f3c38306d137961c582669bc723e405d88de9bc308643694ddf8176245a6c0c4131b01377652480bb12f92dc65b8820499ff16ec6bb457d836a09c46b9857d1545133e67f84ce9bb7105420888fe9bb326f405d894c9b8310546e04dd7882a10444aa4dd5924602ec47241e5901e1dfc0f2887e9ba70b3c05d8dac9b9f09c45fc4dbd9b7a02ec6e784191319374649680bb11d1373e4e48dcd817625426e3c4151b8d372e2088a0c9b9316ec6a74dc78822275249cc411127137162088a5298930dfc62444018ace10026e1c341187b30f45534dc18822270a035c1b700d536fe0db81a69b7b299420c89c89b77104420a89cc9b7306cc1388cb89b6f06cc54648ed882223b26dac411126136ce2aa8cf89b631044209883a9b5f104c41a4dad88222632167c41114c9079e0f382ce95ef06cc57b4dab8682099a6d4c52b0aed369e1a08b9c9b4b0edc1974bff8806002413384fd066616f45ff832e9b47085c1388aa583662a9236cc6d919ad368610b8d4e9b3f10444c94d9d8b3a34366868cc49a0f07246434ce18216150c2bf4107880600240858107076e341c6704d9b8b3a36662af8d749b2f09c410c82089b2b14146a74d938a0a35da6c8c3db0999363e4d18a8d036a28026c6c2630445362e10a81569b130f6c198444b89a2112a6c3c1b5042a2a326c2c5710afe360e30281a8965706d45954b758ae22dd26c0c411146d35fe13889769afb09c46bdc21519a935e610a8d1c9aef08546a74d75842a2dda03ac0af00e935ce13881a69ae309c46b7c19b16b705ec5ad81789adb03a40724d6b81d2032a69cc37f1a7135a610c80ca9acf017c12d88aa8c1316043044d65836a2cfa668c4fd19a216f41b44d63805e032a6b0c38105d1012605780050091357e1c58a6499f70ef42dc404b838234fa024c04919f6012a6aec21b0716032c61ecc3d05d5310e62185969ab300a46ac4d5b83a206926acc1d1181534160028009043634126a9c2c7027135061c08c7f8012100c63f4b7996f2165a69fc07507de01e269acaa30aee15ec2aa8a8502aa1b5c0d44d2382ae157468fc59b0b762fde5fb82e89a1f03ac6ad4c378dc6229260fc421083e235a556c3371785220e451837f11391c1e05b80748dc71074450404d800a0c54026458b853e070212dc22504b515660da8a8c8897055c225858b0ab11176556836684b7096c22e803881bf09c42c084fd01be082a369c5f104111b4613881b50a0208a458f445d8da2350436986e315b2085469a837d117a220c22e8c25083a233468e88d888bb1b441be86d3042a34d4202837917ae02dc1138c6707ca01ec0d581c1164e0b5c11c848b0956117438348838da2350436982151a6a02ec441841d119a2d961388cd495b30b5416d8195186d22f61aa81c68853101421448838716220a214c17b02fa065421481e30e1b0b2424c4703836a2c9a15cc2b905b91b8e45e86d084f705f413d81788dbf066c0bd46d38716224a368c3811a1d1b1615c86c48d9b1b4436986cd02061b8a369c1050da51b46368870502021b7a363cad904fa1b1615d817c8d73081c06b80ca81a31c0c36f80d10d8911761388860887703dc363432d858e04f201cc25b065a10146918d41007216742af8cf902fe05e40bd821502ae06ac22e843b07ce0f841b9443b96360b0412282db0876071c05b8c6707de0024002807488bb06ac10a81791a82101422e8d2b0d7201ec384c1f3016d1ae61f283eb06e511760d5817b163605e4160824505b610ec17f81c7084a02dc03d83eb07e21c34384870b0d72111422e443b85fa117c21d48bd88060d2469f40399a82100c17582e9066634fc68f8d5d047200e44678bdd117900e6182821b188e307c5b28d5308ee032c0018d5901d200e46a587569abb23445ee88be9aa7086c2038c47183e2d946a984770196003c6ac803900221d5a6a4c29900f5350620283a106020c0c213849b092e0904277835518ef01541a48c769a47223c6918895083a2242691c8930742352469183e71a82222a6adc531019535661038b270afe11145f04c4782aa311c2ad4d53801200145b280cd19d22c9a692c2c909dd307e2f78581040d2d962978b6486cb138424c432d84b60d9419688c705be0e5410d88c5083a23241408bcd10d61d5407a80eb0d8d2c2e1de8b2506d20c1455c436586ca307c45e832d042a233c5ee83370b3a354c5854c1f86ca0cb410d8c1f1aaa347c1754c1f8436355410d82eb05d20c14180839706ce16d42958d25019600440cd8c1e86cb0cb416f836511aa107446d8281179a1d6c438839501ea03ac10a86c69aaf085c6a64365865a086c1b28d558b3a127e2af85811a990d9620182eb05d20ccc1828cf1076e0d942ae85ed02aa11d40bf849f02f207d421d4d258a56086c0658d2501d61d5a6a9c581181d2d765ae84769aa30ef41388ab49a9f15742bf8d4d82aa303e0bf8c0f040d0cb6196888b111a0b7c1ca8893111e0cdc59883971a912f366958ba7862a) (q (ReplayFast.packedGroup 6 0x11d419a83b504aa0c3429e80f28b6300e46ed43b384e2142c5418d3486872e9c01c82710a760e2c10c82090afe15dc297859b0062159455380cb05d20bac23a83b306b60d0a29dcba7007224e21a1c25501e60d0c2d8853a9a6b142c2c081a9041607240ea822902fa221a694cd991c552e9e6be803904e2376c1c58219174d30f62838ac2974f08242bf85770af6166c2b28a8505d611dc2228d72932709c46c1470f803e1d82379c02709f91b8611a8b6683af075c04845a1883e264a1b8c41f1395079613880cf846a2f6201cc039046a00a40f286f30a0a15fc5af80cf007208d401485050afe2d7c20a81e50de62ab46dd85a10ae209c45618a831382385444840cf979636f201cc41503ca00e44d2803903ca371c20a8c3d01760794202846d0716086411280cf0412081c1388229047205ec4ab83a101df0c04218849a819f02ec2bf85810a5e141469480cb06de033c06986e11a021bea01cc415007230f405d81e5066e2e841b883a101de25244d5824704e208e404482270e1e26b2077c1e5082a00e46ab833717422ab40778411174e1e4a693c3a1174103be1c58bdd0b3a14c4685403981de30f40f284150072221c70a89a080730794693803908060024684888e807302ec0f284030012342443b8df304e237c405d887708da0e2c10c82251b8600e43f14d2783ca37040f286f31bb209c410c820916b6066c2bf8b450f1503be61e80bb03ca009420a80ef129209c44d38caf8a0a075454345c9804a03b2083c12b004a140c29a85050afe15c413881a9158207240be8229195e0382077c02503ca1bcc2028be50a0a13fc2ce857f0a7e03bc6ec812b04e22aa408589c5076e0e841808373060a0df417440ef804a079427f853f0a0a15fc5f2859d020e3734095827101dd041e01284ff0a7e14142bf857117ca16742d0812b04e2041c0d48c210409168605d81e501da375a077c107041103b610c838b04ce140c27e833d0a5a2a842e4859d0196081c23a82e901da03bc0758239094616841864d0b8b0238ca61ec6f31a16349c20a81e50de630f423689c903ca1bcc6ab8d3496830d345a04d5780422ab269acbcd0f19342e0f286f31a1610544de8e151119342e20a8c3d004a07943798403001226f468589cb069a075469a894f025609c42924d3583aa009407e838b04322f9428285031c1e099c2f785710a5a11dc0d480cd04e631ba693c1e5082a268a61ec6f303ca36ea5bbce3f16552cb60758e4717052a4e0da81a48e970ce461e46d998ea2a4c5ee423183660ce45e2855d0ae21b620f2cd9f03ca34d40f28d9f0e96085c3798d1b00422ddc1188271154615fc2bb852f0b3615945964b77940208c610b8b7683cb367c6938d9f0e9608c46ab80bb12c2008401282171a9e14bc2cd838b019a032c17580d306662ca40d5806503c9355e3a586f31402367c118874b042e1bcc6a7852f0b360e2c06680cb05d638b406983330aee2ca42aa80651a0a21226a5c55f0b02355a118c2170a0a0004546855d0afe17b429581550412081c5d481eb051208c41c580cb08ee11d427a85f49a6b00a468d4b7784e234d2596c79f071634ac06682eb08ee0dc41b7811b066613441f9474b9b3e39446cf8b2d017615f4725846d042e2ddc5a2874b1c7e1dec5e6895c8e97385443c8bcd0e95344600289f50716032c17480e901d60c146a587b6965b367c10b8b771a2238fc10b86f313ea35d41c58d77036a39345964d119b3e392c10b846d02961bcc16f8e151ace34441a08b29151a034c6ae4d8f8296085c6ca8d8e9cab03ac0654d679ace1faa729c41d1499394611a8e4f836a2ca2726c52f0ab62a847164e4b842e00942ac4e4383aa179a6cfcd9f1c8608d401485050afe0854724c2710409390e7218dcb1c8a367a723c52d0195391613882151b6708245ad857702fe36ca721cd7d1b3d39061e5838f06e538fe19b8bc49c7b32b41104ce38742338a6e9c1d503512dc65b88cf89b3f374c71e841f1b3d38f66e980bb0de6107c2088a6a99c710146714e3b8aba33e26e9cdd31c7610444b24e3b8de602ec2088a049ba71bcc5db8dd296e70cdc5b94e39860a2c9271bcce1041538d67018d7696f32de41754e33843238b22e6c3bd0b9938c61de84fd0b9b16f42d78b4d0b9938be20f898a8de71bcc1c08e050a62160427e8e2d042a08646e34e2d8196034c1034e2b87023812714c3db065d389e6958411174d389620888ce9c470dfc7034e219382387e20f89a09c3b107c4be4e1b80421d3270cc0251c2f0e047034b758a0a2dd2621cc4305d5385620180091a11384e19b82e29c2306d47074bff879e2ffa707c0251c1b075460546f397461bca705c04505fd382608580dd041537de2a0810a9a832c9401083150f4531fe18a8b248d732cc4175859d0a62160435c46f3882a1bca5ffc349065d2b8e0958ae28de735041b084050806086405e86f31c0615fc2f68209181209ac26884d31bf2271c1e984cc8de70d8416f846d072a089410c837f18fe380c1a9857f0bda081c6048229046a1bcc6fc8bff110d1bce0be817b184e07d40ca82d103821bca6a0c4151a8237dc6e04e0789fa38162de859d17ed37de1c08df69c070e0468f4df7842a06d46ba8b3f0aba14bc2dd80d78196035c1b34d419a8237dc1a9841111262ffe1c08bfe9bef) (ReplayFast.packedGroup 6 0x7dc52c8a5b08be061c67687bb060a2ffa29dc461094e125a1c3c41f11fa107c29d80ed07020e1c4a98cdd06a6224411a86c10b92277a360c381005e0034004843d07b6103c19784630666276c300c2190d7114ee20f88fd0052107c29d80ec8b93073c628453b8702300c4e0438781da0e1c20f8381001233741a98891004e1bcc13385bd0666331465283b718e6277a1c3c0ed07020a2c19ec41f1381061e0d083150a760132083c6c1139503b60c380ed020e37d41a143258ae22b0a0c3c41f01da041c0178005030e23e20c4c5710afe18020c3cba7121104b620e8ba7140d03b608380ed0b92355c08385c901da0c9400285a50f8a03ac11a872f0e6200a45cb850500020fe45b5859d0ae21454573839701c20c0418183fd060a0d4c5ce82e917fe231419e8387030e0624561812d16ad0c961928d57805e0014360cba714050c960028a490b4a1f1419b83248b93041c07686c1005e001420f8df50b4a355c5d3879d0b9228241398d8e9b3f10745034d8f968a15c42bf85fe8b93002421e83db0bc20cc450283530b9222726c2cb451b09360e253848107d211fa360c02f000a107c36083370b4a2e9c5ed879c9aaf2e9c4af4a8789b611fa360cba713e903b608389cb020e001436089bd150e1e3420f80ed1345345e1a48cf587a20caa076c00d00422d1407685710afe273420e89cf162e10f44e88ce784e6360a543c5b1083e268a360c107000a0cdc20f89a30b622f6c3c645b1862a339229dccfd08710c960118bc2820f02ec017800d000a041c29d8a83064a23ac4a989970b4a2e9c3c0896301d610844ca83a1060603dc113835304e622040f081cf0d810c960178005020e14ec00680090b6223f42d28ba70eda24340118421128211a41d0840f06020c0c1828353064a0c9c6d3837307d6318c3ff45b18a76041c002802f0b622a1c2d28ce708423074006802f1506285c3d0827517d72fac5544ce7801a00bc541800515021f5c5d38275142a08d41058beb968a15fa543c5b1001a00bc54189dd13be09d455484210afe269c5ad8b4517d516c6006802f000a11a41d0840f06020c0c1828353064e0dcc1be82e90b2e1674542858117ca1804448453b820e14ec1a181070a7616c4002802f0176254c4ca8ba70ba710844b145b1874202ec69587811aae377229dc1070a7616c42e9802f000a25045d384211219174e29d810711f916c629d81070b62249a29dc107150e174c01780050b4a14ec2108ce7066e2f0c0108ba70f41339e5d389f88ba72a1c08385d3138202244ee45d393be27042e989dc950f041c2d88a87074216c469587bb004233d2543c1071381174e19b83c104ea0c8429ec5d3155114ee00285a514b6355c3eb41078a76041c05d802f000a14f46f18ba71b6914f601780bb150e14f257dc27312d114f6002841d083e14f45d38966950f003401780bb000a11a41d0840f06020c0c1828353064e0dcc1be82e90b3a107c5438ba717ca21e2543cbe510ed1b2e1a981c6820f00bc29d8d17020e1b2c20e8005174e107c48846cb883a00bc20f800d150613ac0068a83000a169405d822701ee2e9c50e87a519ce09d407586cb0a0a1144543410784e2107420f89011356041c5ad889502fe066c1a9879505fe00841828afa992308646484d17801a00bc00284690742103c1808303060a0d4c193837306fa0ba42cb859d150a160430083b28a7714ec01780051a2e363c6938ba71b3d36d620f88e09b3f02ec6c8c41f083a259a693c3371a4d363e29d8d17066e349c20e853c9a2f02ec01780051bb2107c5d3895c8a7714ec01780051a2e0cdc5e185b1083a2e9c6734d67821603641054d17805e001468b841f174e241a5d2ccad1749357620e89fc9a2f00bc0028ba7000a16946798cf5805e00142818505154215c43004cf3804200a43cd4ba783262e9a673c00519ce244401185a50ee1339e0028021005216943d24ce3893637a424b453b883a107c671853b11ee271423483a11a561e2c010827119cd14ee05d853a99cf03b428189c31542129c68b820a99c726842d889aa8a770cdc5e1853b0b6200843ca8c8b862a339a5b0c02117be140c5428b60982b0afc2784bff8042322a5d3cc1502bd2d064fa8c75066e2d025d0c34f063d2dd621e8bfe8b630cdc2d84b3991de08d44b34a83887a33ca476c34f1c8516c607e85b1174117664c080bb149916c61d080bc8a7b273c05d89568a7702f469389008a23009c6d5428b877a0cdc5bc42558abe38aa079c927083e241a01cc02716e900be12a821501e638ac2c08209040e0ab42af8cf902ae07ac1c08531019603341458e030bda00e46ba89391c0e11d401784f70a7103ce07980391ba214ec12a838b0a22366c5ee451184aa14ec236821501e600e46ea8e150686107c20e8511017621ac4848d8f179a007c3b445119a3a144229dc0f3007236d405d88ec8a2323c44738ce311dd095601c8255082a23ea12ac53b070233741a686d90b6214ec10c8e030bda30242698e2b0b022d7c10482ad04d60e0423a85310196095426883610072101420180bd0a7a122c20f851119e914f64938d91128514ee0798039082a378a1a1c8eb017624ba186c271077a2ce41cb8303069a176461085a881e70d0c01c82710a760e2c10c82090afe15dc297859b0062159406582eb05d2)))) (q (q (ReplayFast.packedGroup 6 0x337626284cd057e09f2570cae1156d33362de8d9c850704ac1414ccb84e62aa2628c02101d6039260ec33910552fd65c089108e63295420e8a508e5f001460e45b18b621cbc6f845b199961cc43978ccd001a00bc64f80bd01da001400489c9042a35dc297859b0b6237743e18cdd01d629941c580ca8e5f2fd43988ccb001a00bc64f80ed18a238ac1a98cdd17ca351c397889e97eb38d4006802f0e62327c0768ccd19162fd43c747318e6233a40768a469caf08546d94e5188c2360a6eac2731b0933a639880ed1baa03b47288731139208546658005001216c43e1802101d62e0c6db8a8d178614b4424833319d2031a6d9c2731b6539463988ccd1be1393613980ce9c9708d410a82070b0238aa682c5bb19892fd61c08ccb01da0b7c0758bf5072a089421d8215190308644ea443b805a03ac21d4bf5870200bc23084a71b06338c1068397019632041b347319996061c72580ed17fe2fd4398841f070203b401789f7134a0c541718e2b17ce0ccc19c85310abe2834682882a8e6303b43988a0a9c9703b471a8c8b0f1e2ffe0108e16958736a406541879996333456180ed005e061c5fac79f083e1f32561c381005e00140758bf5170605fc2968ac302bd2fd60108b8300022acc28a836717ea2ffa723c371134538e62c08e049c6700a4012889e9c2b16042e640cf8052033a0f2c02903c9264e2bf85711325382613a83bf17bf00845ef850315fa14fc5508e089bef0dfc7024df586720b8a5a6c4fd15fa16bc5a64bf786fe2fda56bc40915da12041cb8ad697b309cc5ec445588aa12f26f9c38b149537c60768dd594c6107c5004ccb999603b44964169842a38ac2af858119f2081c0b484fc999737546654deb894e338a6eac0ed042a38ac2af8581093e33e4103816b1215367e20f89969b37107c5284d9982de082a55cce39157130f601382731879332e66580ed1b23107c49b4d5d803e385a55cc37f15723122696c3bd13fd344610c8d1299a70e042d3cc5107760d342d34ccb81da00bc00288fb174e242a2c5c1f90b1516160bf8cf8894316142504c05968a2caa5a0cb41083e108452d4b419aba27e2536c421083e29b259ccd9f14051c0e20f8a5c8bb3107c52440ed8bb235f407645d98bb22d0405d8b3901da36642ce87030ba52ce607682150bb200bc0068b41093e02ec541859d0e06334c10a81b51a3a2cfc11c899c8e0700bc00683a108d20c0c180840f060a0c9c35ccc0505d1174e6c885d3132917662ec80ed042a1ae405d8dd519961c0c11c8b38999703b435c8d9b1995334e475841d11dd17666ea86b901da085424f859d19960d840da8b77167e08e42ec4ccb817603b40a5802f001a001400483a108d20c04207830505d20b9c1be838b06660d0419b837312fe202c1f283e300fa120c6658cd2968303b46f986b9005e00346888d2d193e37d45a08d649a5b0854696841f1a3a2822688c6b901da08546f980091a2224cc6f8841d1bd634744648a73087a34226f8ca6d036a2eb2499c343083a24ca688c0ed042a127c2ce86b91be600bc0068c9f017a34446f88deb1a3a232a6f8c00906a6377617f830505ce0ccc67a4d2d9a3a29ba688cd1d12692d0611a8239140d1ae635c8b411bba03b410a8dd5005e06d46ba8b3f083e155c2ae8229047227d428b852f0b3605ec526817f033634443db8a4b17fe0c145f34b418d7203b46f88d990b5e16746968b409be32ddc07646b98d72375266eccdd162d1ae61c080ed042a37c435c833306820cdc7158215000a0024298855f0b0203340ab8207023606ac11a807d104d37d61a1841f121137566f98dd501da35d471f855c9be734a40764df19c6a03b26f4c41f13e9376e1a983029b8700940958dc30a05376620f8a7e9a5b06d419b8d2d17853736012812b1bee140a576c409094e2bb4260847e99bb10245f384a705fa338a225c20d08952f9e2538ced0b4b10e428cc1ff08bd0e1e20e89aa81db0e1c5f385a50a3203b41c08e2b19ba23cc1a98be51a79370e29a80e69a6b107444a4be78b4a14640768c731c562f9c1c3802f001a10746e18c9f1b9a2f9444b82731a693736285800510c6075427e85b10352007c13987969b8722545f2890097cf2f9c47e45a58a320e1c2d280ec9b7b075462a4c6387d6318a543c01f195d16967158c5106a633340028a870b4a2f943a78dbb804213f2543c0050b4a21945b787628a3303b41c38a87174600bc0028ba70a32241a22ec39b08ba2aa228ccba30a3118061c086008a3333344fc83811c261462666c02f186514660178519186700145d34519870200bc0028e2b0a3214c420e89fd030e1e6c07580cb041a08640af89fb02fe06742538bff08be30ca543ca8701da0e0470989c0950f2a1c07683811c2623da543c0ed0702384c0768381070e00bc0068005134238ac298841d138a16c43c580eb0196083410c89c308c22c5c2538a87087d2d565aa83bb1999369e2308480973b10744e2438781da0e1c5ce841f18e6355c4374d8f884225026abc0271c2d31ce1a98c51870233725cec73101d9120625384808b930dfc6a3438781da0e1c5d1841f124d0e1e1c380ed0b9200a45874b5781d62b0e10680ca8e6300a470b45c98b921cbe11a86c19c5616045af45c98842107c0178005046a38ac28c8581040e08340af816102fe) (q (ReplayFast.packedGroup 6 0x1b843af4451832e037c0698361179a114424086e104720e6c588830d0f7911461cd82391b861b84228875a832f037c0698361032e117432680211c62295413886d116da271222ec3a31a55065e0cb80d301be2b641b0833108ba120470c88dd1c121d720cbce1901be034c25d8aaf004219346098197112a33a446d4aaf861a13f46fb8a5e8c9b0c343df4197838e0c540cd81790dbe025c1608197048912ee06980df15b20d8422e848111b62b5c3ae44818746376a22ec1c7033605e436f835317a10cc60a4833088a30dfc22e4331887a2ec2082c41f0fad037e06f80d3066204141388481155e0ef420e89f8820b12041cd82391b86041421e8bb11a0a1b8a082c481073608e46e18b1508a2071c08280210f4d1206014810486630794138833113fa0ef45ef8e64866309c424083b7077e287421e8bb10016341419888a5069a390c50a44819b9a2f7c45286cb0f4910a620f8a8087672a3c5cd40df87660dfc24080d31616037c22e81e513f9037e1bf845d06fe10f432680df0666328445280251c0d0ece06983b3097610a408244bb873608e46e184bb0dc3008408244bb83ca1e8c36588a2885300a421489fa8903034c2408ab916820dfc06984bb0dc21176138845c8dc32a0420f8a1c89770dfc06983bf04ea2b8c25d845d083e134c507448181a60ecc1cd8239162a079450d43b383ca2862069c3b301a50d960bc817b039208a456f40d386ca034c240841118fa2c2a240c0d309020dfc6248cfb0b6a16f42958d0a890338c4214c0291a810d961b283b3861a034a1b2c0d315720ecc1c0836487670e041d9436588220d9467d8029004231fc3d343b3877a0da467d85b70b7a00a429f85811bd6286a0d0c0290dc1034e0698429090206841d9841508222f346e0878b15af0dfc0108e06876706842338c4109020ecc4418a8b0f1609c40108b4509fa15fc2de8ad704112a2e5f78193097307d467543b3939e09c45b689c3137e27041bf8e0501be13f41d983410042205c545878a834312040d08415097115160e78ade897337044d08235090a0e620d0c48108ce068425c85451c5506861bf8e050b0209c40f284fd04122684679820d0342004c0af464d846a0e62240c48119d22f2c208864c97971204674864d11062f2c63ec37d09b62ce25e5ce050da213f401087b891070c545f3464d8da2294a240c481082212e41bf8e391a291206233864d1c0a0df41bf84b9090208340f28b6513ed19362c085451a2a12e22a2c58104e208241068d82897307944fd4429887a12e42a28dfb085208a471585811795151625c85450822105421e8dfb0c9a0dfc44145f1883e20722a2c4b9082210f46fd85f10a8a38122f8cbe509fa00a4719857d114515161bf81e5114628347088dec897310f42338adb188212e42a2838118f9151621e8adb1a0a002c2338c410a8a0df4240820d04e22d941048e330be1151621e8e050a8a160413880df09fa0ccc6d28d668973051c25c864d06fe31f621e8d05028e220e70281e50766269a326c9a9083e276a25cc0fd087a341409b800b06c212e41bf81e103ca284c441812b03aa193225cc43d1c0a12e463e4d058016342263ecbe5087a079406f83331b11037e17585e901be167225cc271042e2ad463e8aa286cb129c2308275077e329468985b70b7a08343018581196a082c268822906ca12e25a4cd6709f9034e0698b4914ba38ac5f284fd11b200841a981c70fb12d260698b49070236725a4c275077e2d244fc8235041634142bf4b4987022b8e13a83bf194a16f42c0820b046a2b8c4508353038e2f7c3d04ae384ea0efc57140d38702034a35dc3971692390a069ce7101a511461a988a681a7114407e83670b7a16045f28d4b118239cc2868281027203e4113827109fa082c06980d90d7539ce6a58451083e27fa6a5cd4b06ce16d42c982e9060a16f45f28451083e38a44534451877e09d465285b7150a180c2284e7181be3812737c41f135939a61828ca29c530d4c17f4dfb80b234226a5cd4b06cd37ae13a8d66996b118465a4d899942228a6bbc43d1c51322e21e8d8895af083456b4c7b8a0a2caa62aca85154217fa300c14102860322286c24103ba05f2279c3bb18a90e661c08219162218045af83990afe15dc297859b0aca032c174847506b6143225bc4f309ea12da62acc7b17b92ce623084a708f92abe11c8aae88a312f42288c54939f0d8408349339bf6254a2d3c37f0b4d02de0fe80b68f9311846f54609966e31522d8c6090979061e0128504820f041c0c385b114d904b601187c2820f061c2d88b39020e04b46458d77030e16c43e4841d168a1f123e4cb450f9104b608381870b6239144994107830e16c40178005020e10744e780050259398e0e788c497eb1084734418797ea061c2d881690842398a736c2cb09e139ae13a80ce9cd3107c4ee4e67883a285a732cb25062a1e9260bcc1713ad04161cd82390a062bf429a8aa101ce04145544e2d883a279260bc41d13a52fd60c385b117ea305c1c080ed134a085471585310b0238b427e4c179cca38d411c80ed1916305c3c74e659c6a398e07689d69cc337543ca4e5f84e639760128cae9cb709cc72cc0250be22aa25fac1870b622fd26f8c0ed13492fd65fa8e3511fa377620e89009b3b32946a5c5bb132533a61bf8d4b1c09) (ReplayFast.packedGroup 6 0x50c2038c7d08fa098c0a38da48ab7051c0da88228a7309cc51d44f384e6215a23cc14704c2254213fc10304fe0dfc7444289828e26440da895884ff040c139899a8477051c11283e307da050c1f882a308f6051c23c84db04760882130c1b3036a203a11dc00b08160cbc206800d06f20b4c12f826104ae09fc08b823b0c5e1a8c06086428477001c005807d0292051c5728d2d09e618dc32286350c4618ec31e84f703d6061415682890bea08ec29c44f3880e001c17d8d7709e6156c2c580c10c55162e03280c10c49156e33280650d2d13ce2ad868d0206203c405880d09e6204a2adc00d000e002c06083810c52040c406447b828e31f42ad83ed07e211ea2adc29f028610342038147076311f413182208467051c0e14143828e0ec4119805f0386050a119c23307d60f9c0a3868908f711ec0e1423387d60f9c119847b800e002c0a380770b1601f21d8c147072608920a1c14307d618dc1f3866100c2187434483df0cce001c005807d001a05241d88339063627ac3318c950cb6073c45680950c960444080896e8763051c205800b18da0f9c34481430cc20a441be820d1442055c2ae855b0a5e166c55082e9044a102c1f4800b18da1a240a489f707d6050c31b866d052a0df4106846d08f61364335861101960ec46038ae9194d1a260a183e90cda0f9c33084410cd21966748845e8c63107c41c4143828e050c11244a5828e06cc148c9b3067226fa119c20d029220ac0f6c1a10ff9050e20583e907ce001c00583eb00fa0f7c636837d041a0034236838f03da050c14282971666045c11982910d3e1ab434980650206203a148c14709b2184c2a68e8d00ca1a640d98ae48467002c0068117028e190c323863d15ca12cc42b8cc11321050e0f6847b08da0fa41f581470442092c12f826104ae0a4432386450c6a188c31d84f5052613640f581430c2218542c88ae90466340a148c1470442095c12f81ed071e11ec236840b07d20f9c003800b07d601f41ef8c6d06fa0834148863109b2184c2a68e8d00ca1a64252869c8c63052434f86590d1201940b5882a83db11ec0f6846d07d20f9c003800b07d601f40a38e8f05223a4c34f86b100ca3a5414b822105a6092c130827d0c6203f41da8ac89d2b0f7c1f486ad07ce1a7c1c783eb0816002c636800d1666045c3498d7702060cdc4054e9387ce0fa41f58e8f05220e3c23d846d0816001c005807d07be31b40068147088a1a6434e84a5052e2ccc08b868b15ca12cc08181b9102512960a3822105a6092c130862b076a129425684b304fe1a2a748c14719ed3a3e32384450c7d3a3642088491aa2047a0f6c40d000e101c1c982fb07da11f2056c1ed01593a2e16c82db044515ce13b85728f7b085410c87928f731dec3dc878b0afa1ef21bdc37707be0dea744c2731311149601381cf0a493a1e21e8dfa9d0b0f7c1bb411580220452741c4170ddd3a061d08bc0811713f42d7808b064517ae10685ea9cff11ac1b94e7d839230b2178c00505e12b4656880e69cf70e845c74e798bce30846e140c781d62e0c29680c6997b0eec65e4e7787823732045c08b158939d61a68a9c8b9f173c27f4b7986fa2de25e4c1b30349032657b81b3179100d601a80c8807b303c01e4e738702328a738c38104cd2ade2818541156d0bc617883789ccb06145484c0f8a2e0fe20a7cc0f029d0ece01183b29c9709c46e64c3f8b762a5461f4e41882610e271cc52b1ca938260bd81f102f937b60fe80b89bd70b4411044f1993e13c2314c629001d106e20d815c9bbf193c0074da5854208826cec0270a09344e1c78d128573095c15c4ac3870608645618b5e9a230e0c68847038e0627fa43ec87d116e0f044654d779aee36266c483bd077e28a26c4ca330782287a6bbc97712da0eec4b54ae595ca25644a783bb12992b9657283c1077e26f26b3c9df12a60f044e04c9d803632726a5ca1712c60f044fc4d2d9a5a28244af83c113e934b669683bf07762572696cd2d12d1350668b89e9070627ba68bc38b0702281268ac1390135344e23283789a1711941c883769a130ce41904d05857a09fa65ac25704ba11fa650c22704fe0af40884c8b852e088263ec14704490bde1a382f69893073c0ea8a028b9f178c2e74175845205d25efc1b300712f2e1bf8ccc899f0d4c56b4399846a10841cc84cf087a1024201841f08420684067820d04e629fc6c18a80974f073c01c8175035605fc0ad44cf846a133c2108398899f133c0a3823500522e9c0e78039034214140d5820d0ac605d40bf8c68899f392c267843d083e39344ef44cf9c96034c4e78dfb02c6133a5d3c421083e37ec5d3414d846a00a40a64ba791aa2c5c46b4b9b80a6345a59cc46b1c81096e02f825a9107104444146ef82921bba585cddf11c52bb62088cb495c7104459c41e986b207a256fc05b1aed2b5e02d8c8a957330f44ef44cf846a108420f8d3d13ba254c0e78c3d159a277c13583db00b6119c2678118955f085462348db883e1d620a6c3f9034215840e78175029a00e23aec41d0eb922562088aec8dc309ac09481188c9b107c3f744bb87023332240c215034111460e78acc87370c5421c419784e208242bd8a851ae5037e20a8ba681a7037c0698361032e114422e839b0dc20c3420e87ba87370d8422e839b04722c546e183310902))) (q (ReplayFast.packedGroup 6 0x2c205807501ba31b41f383df028609ac10a86830c72195433b867d052a05040c08183030a08ec0e68227046603f40888299025201f432e81b31082047c18d854b0a4a19e428780a90fda025430f41cd80c21a0c27a840d0292102c25684c509ae0afc30a8591039a077c337423b80c218e416a82d9046604be13e80fd025d08ce006800b1941050e06e807500c2050c10a8654828701840a1818303020f7c03084f50402050414a82150ce619f425985870c2a09bc2c84143842a1a0a06ec0dd00c2086c34181430c71037603a80610466195406e8634846701840c08183040208cc34180c50d4d08ce0a0806109ea0a5426c86150b220854117867b0ce203042e2862684030184087c2150c710376062865680eb018406e821b0d0618e4100837d07be043c33e80fd1982040c03a8672840301840a1c67b08de03043408cfd0c4d043e0308683081a00340a4800b08160f9c1ef867d0286043c1ef83e700c218e4006800b053208cc02f8075022204bc6824143800e0524005807d0cba04ee0d9882a825f018433b8683052a12b463785870cba184c119854d00be047a06ec0dd042a01843418639052a1364309854d023e017c0d982330cb9043e2668673022e12cc4b440ff80c210342038483000e052417d83f3079a350206ec061081a101c0a480fd042a09c431c8673023a01d42418a0c80eb089c20680070292002c20583e707be131415f827d053201f441540618b160034005806107c2102c63e807519be0a5c11d840d098a0afc13e811102862b8c7364075821e01841f0858b040201d406e8289025e098c14984b30c860ac407f813b0ca50ac603083e10b1601d4005800d0402045c087805f05610a4e2c5806107c2043c100807501ba0a24097805f0016003408b863d05260ac60db847885271a4400680070016040409d8dde825f002c00681170c921abc34a8103096604ba144c0dd0b1601841f0820104c612c4257869084c7043c03a800b001a162c03083e10402045c0978271023a18f2097c147025d037603a800b001a162c03083e10402045c087823b028e191c34986ad0206037435984b5025f06cc4ac40dd8476050c353806107c21ab4005800d0b16080408b840d18ce1a4c32381031d120d8c355840718fa11f41318147092237ac2764075801600342c5806107c2080408b840d18ce08ec0a1840718fa11f403a86470d4e1a4c35681031d1203741b184b50d561acc24883a280eb162c03083e10402050c09780750d1a1a8c08184b301b904be2c5806107c2080431e8643096609c406ec00b001a162c03083e10402045c144810e80eb043c149806107c2103411d8143080e31f423e8263028e01d41d8822105a20e7425984b10ca61abc15880ff09da047c24884930a8e1aa4343854f07fa0374097439d828e103411d8143080e31f423e826300ea0ec411082d1021e0a4c2c5806107c20804348864f095e0fec0808695023e13b42a384850922124c2df868f0d0a0d8c06e83a507390ec603a806107c20ec425984b102761aba1d8c58b00c20f841008691095e1a5409dc2cb09dd01d60878293001600342c5806107c2080408b840d0476050c2038c7d08fa098c236847b028e32cc309854d023e030411082d107621a4431780ff01f6194c09d84a5000e002c03a43b1801a001c005810319fa18a2087c06107c2162c11d847b0cda0ec408743cf823e1bc46594201801a002c10043b1847601842068143080e31f423e82630816051c6458cde821f0834006800b021e197c100c2971941043e3338637001a0524005826b020612cc08b8969034223c2030c58b047611ec0a18007080e0bec1f983b1021e198433686370cbe131c030861d079e11041008668879f0f3c29c833904e609c44c883d114ad0f3e1e783d309aa09c44b7833912f513561a0833b04e225aa263c47b0476043c336858b0c6e0a541d8865f000e002c03e8c7d08da131c2568cb30c261534138811e898f0a5425280fd023e1534309827309a9129613982711025043e1d8840708f608ec003800b0b1601f40a183f305f6043c323869f0d26019425284e507a20f3c26382770ab513960a381b509c3205419b8816898f051c1308806894b13cc13883d308f1043e1d8847b000e002c2c5807d021e1a2c25284c704e61392263c4a50762043c2c58007001611ec03e81b70d1609cc2ad44a58762043c345858b028608ec003800b08f601f41f983d3094a110c32c869a8403080422f44a584e211e2087c40708f608ec003800b0b1601f40a183f305f60834222810f07960f3c1e984a5101e09c4308410f98fa11b4222820d028608ec2c58007001611ec03e840707e60edc1d8810f09c20bec30b84c70b620822263c4f3094a0f4413b8478821f0a4c206840b098e043c09484e7088a1364309854d0c2e188c324869500ca13ca311c293096218f4032811f19c2082230bc4e510ae019431e44e78d161a8425884e5036e156a272c14709e606cc4ec410f801a002c08784e50c7e1a2c3508651096203fc14444e5801a002c08782930292111423c84d90c16185c2a786230c9218cc31e83ff056612c427384e517222842311c14900ca13cc41588570d2a193c0f283ff056e30f409843b1852e08ec0a18147081a101c1d88c7c8c2311e442088491c2a08222c5c40d0476) (q (ReplayFast.packedGroup 6 0x26ba003c40b00c20f9c03980ab000e002c1f5807d18da0df40218147102e206c05f881509c207ec40f838f05c6206205fc007001601841f383eb00e602ac03e8043028e0e4c0c0407380c20f7c03980bf01ba060c006806107be344c205800b18da077a06ec00d00c20f7c0398d13081a102c1f484cd0182010c0a3821913c502fe006806107be01cc689800b07d6045c0608043028e02be10c8954815701841f583e7021d01ce205800b00c231b41f583e907be010c206800d022e133407f81ef0d210186021840d001a001c203814700c20fb41f182fb06f201cc0fb80ab0cca050c0e140ab80c20fb40a38043080e001c17d800d07e210341f1837900e607dc34b8641001606ac032807d030101ce206800d00c20f8c1bc840b00160fb41978407000e0bec1f88043028e136c26f81430466070c08b8ae50c861a64333869100ca1394139861680c303040218061081a101c0a38483024e01cc05581cd015e07dc1a581c2815f03040068127081a010c03980c506f20f341e5822703de18f2055c1fb00c2103420384830086051c4ea80c1028e01840068127081a101c241804303f601cc06281b71d1e207c633834b03ed01ce0608043028e10340308407090607ec006812704261a9c320807313aa06dc222881f0d2e0f8463383490d4627344e183bb077a0f3a039c14700c210342038483008607ec4ea866500e6115c060814700c2001c093840d080e120c02181fb0c8202fc31681491352002c0e180dd00720d2c16b8893136e03ec62180af18f101ce060814700c20034093840d080e120c02181fb0c821a9c109814913521a940fc8665040211040e180390d2e017c1a58c67069201cc4db89cd1386188414580aa8403010c2068061080e120c0fd814713a907e60a3844313a9049e2068061080e120c0608043000e051c1f782fb024e08644db4127881a00341f28379080e001c1f782fb00c2120c021814703f207dc34b86a30672049c0c0c1fb103d049e205800b07ca0fbc1978043081a051c0938123030107ee10c80c083f3102c00583e507de0cbc2068061080e120c0efc0c10086051c097c21913850306060804300c210340068007080e002c205814707da0f8c1f483f105f60cbc33e83790cf607dc26d84df15ca08cc08b40c180860184206800d000e101c0a3812f090619ec06083ef07ca0bec1bc81f68303337457240c1825e077c0c084ad00c218e433d840d080e120c34180c10c4e010c0308149028e171407c8671049609a4340846f075e172c11b89a883030184006867b081a101c2418043028e089c0fc8379046607dc16b80610c7219ec0c0836d01f507e60218007080e051c57883cd03ed077e0308007025e19ec20684070906010c0a3867303be2bc40fb83cb079a07be13981ee83ef33644d8838b139907be0a3827112b1077e03086730c721a0c021840d001a002c20581470cfa045c266810309662562097c04300c21034006800b0816051c1ef83eb025e19cc08b84cd04e209cc4ac412f80c21a0c03083eb0c720f9c33b8043000e002c0a3810f0cba01f422280651035043e003800b028e070c14c812e81ff1034006800b0816051c08b84cd15c9010e030840d001a001c203800b0816051c021821503be06d432e81c301fe0f7c1f383eb18da19dc03b81f903820a643398117099a09c41398983066e0d744bb40ff828e010c10a806103be06d432e81c300be1a0c206800d080e0524241867b069603fc33b83e118ce0fbc03983491a8218e430f8295021e0a640e082d503de07ec13e866f0cfe03f40e780aa81ff101c0a38043042a01840ef81b50cba070c1a5867b00be1a0c0a48333088219fc0fd81c1050a0a9414c86390ce609c4139811f0a9215342cf8613196611bc340842f085a195433a82e1075a0d6c187818501fe256a0efc2150086018400384070016102c0a383ed07c60fa40a18677065e0bec0e1865d037213920c1c3c10305050e003800b028e0fc403e8077054e050a0e6c665018a18da0c1c2770d2104be0a18076815315c42a181088087085402183ef07ca10341f5800d06f2101c00382fb00c20fc4241867b00eb01d41c08d5e80eb28ac1c18a36808701840a38075040202a410a812f0cf607340fb81c303820a640c183e1008507360308215025e19ec006840d080e080405484830d0601d432e81b3039a319c0ef8a6510a60e041a58a3683bf19ec003840708de1a0421882f907160e0c51541cd800e101c00582fb00fa20dc1c58852825f08040548061042a1a0c03a817f000e002c1f383df030609ac097865d00fa06cc0e688531a5e30ea0e6c40b001631b41be829508da0e3c26c86130a9a3a320c1c67d0d061034006800b081619cc2668117020612cc4c8412f881a102c14c8233098a0afc0974043808606060608626821f19f4206800d0016102c33984cd022e09fc6bb404384ca001c005807d00ee07dc0218aee80eb018403a80a9021d050e0fc81c081bb051c0fd81c081530fa403082150cf602a416d80c101f2189a054c407000e0fa41f682fb00c20034205800b07c60cbc20683790cf619f405481170ce6040c06e8d7707023a2206ec4db131a0e2c4b740a980c20fa433d8007001a10341f1837907da002c0a3829d0466136c0e0807d0cba06cc4298383109101d6030800d000e) (ReplayFast.packedGroup 6 0x1054208822504960a4c3d88a4301d2085407584890d910a4e125802f02aa10ac0268315080a109c006840318d607ac07b84150822089410b8293048e1b0c37e80d516cd0a4e202802f02aa0134213800d080631ac0f5842b16f615dc2aa8315165206ac18180bb000a00240bc82931a7e2bdc41b857d1011092e181802f02aa10ac0268315080a109c006840318d607ac07b84150822089405d80050012126c24b82c5049605e414984ef07960dcc1be83e707d601dc18582171652098415284c6861725cc6d882151981092e208802f04960c2c3d880eb030a1af2185c02f042e311c0c28779042e10440178c47030a131a125c411005e27ac4ad857d13dd07ae1148235047205ec56389f0809b05542158411017600bc18083970742013407481eb047225d42be8a3883d70554215802f08220c041cb83a1009a03a405d8b7b0af22b9c208802f031b3144263877881d31ec4521802101d608e410a85e4809b0554180836f074210ac20a8411044a00bc5e6824701ca013419740e5846a11ea026c217005a0c041cb802f16f62abc59f86fb0df215e40bf81eb07122b9c026830b01d203e42d180e50496159c014818c88571054208802f136e10ac4cf823516be15fc21d8301074210844dc443b862a2d143c4442b805e104420a89b704321014201800d179a1e24010842b060231ac0bd822916cd10ae0758021072e0e844dc82390a662d7a0aac411082a00bc0aa89b7043200bc0aa8415098608d44cf8411179a1e2426a89b7070608941ca843a82ab135426182350452055436f8d2b072e104401789ef042e27ac0da8d411686055a0aac4c3046a08a401781551b021eb44f5821709a605ea0aac4d5098608d41148411005e055463089ee82ab085c01781550f3200842ac4155842e05ec0bf842b06020e5c0aa84d98aba16ec5d944d5898608d41148411082a00bc51789b113d2085c5e6817b0f56134e0bf872d02a9130e208802f0986134c5158e4f145d134e261802f09a50cbe208802f179a34ac10a8aaf13de0e5c103817f005215e4197804c89a7134c6b28d81042a1eb41c182a489a735946c08c591a55131e3d8857d0f59130e2088415005e130c3c489b703ee086415244c3805e104420a8bcd133e00bc25fc41f1369035e01284fd0a062d9c2de852d01ad12d65428dd2896700241d644b1939e374222ac4b108aa2262258c1cf03aa27b220dc33717ba0b9c1be8305083510363f581b311190f3e13984d308190936126853686b300841ac425781760f3a111c25704450ade20a872e82630adc09844a588223942100c46b04010bde00c82f6892710446d3431788d20c5a11dc0bb0475124620a8c3288fb129c230841108fa0a8c6d34045808a02da1acc0eb06b1120e002835a88f708e44f84479842a2242219c5a5086502a613880a903510ff61fe81b3036a1fb2239c271158911163ac841f0e9d0ffe10c844482630ffc098446f89ee17d222ac1d1115d114611a8450889b074444344479a862282222c21513b5110e0da88188883107c47e4439913a10be43c886501a62262216c1b716b1106e571844719d910365ae820888170ef46674241848208fc16e43fd8fc606dc44743fb898212fa1f9c59b0b762fda1f2c3bf15c232920a4c149020e003a1e7c3d700b61b9c204837907630fac09343af868a0bea1adc31106b50eb604e8d53013d0e961d2891d070224c21d2c3830716245a15ac21911fd0ace36782b3056e0ad436e439d8aca11ca1bbc841036a205a038c04100e107fe00d80de8347129c2018ced087207fc0d14375868206e459082ea86db0b6c255840301ba07fc21c436384ea0f041afc32306bb16ac2d7854115422d2214bccf7052d07ee0fd86cc85f30e4c17c431d85ce2cd418e435b88262e2a196c3a30601026604c832c85e3105c1c8846505e60bc417c40e38a6a038a1accc0f00750d4610b8b6686970d4c2654147828e3032197cae71ad90b460298118844709141688222862f0014187c3a106f50afe204849d057e130a15cc05516e90a5e14b82b885eb117c21a42d988260b5e1b683e70e290b2e253841108c2338c17e8be6857b355464142b1842a3532153c43d0c1d0a961038da91ca90a7618b801519c90a6e0768a8882230fbc0884293812e1c22144c21703662c9a142c34f06720c7a13fc43d08c63102093c111024e045a134c377076e2de2131c3a1125108ee202840307ae016c6368378846710141bd420187aa0de20fdc2cb027107a61ac844d03d216cc1a841f9852a047a0f7c2d105b2078a057c215015d060e1c681cd05fa060a0efc23716cd073617a82f3000a10141bc418386e60dd42028b5083030ca4195840300060bea0a1c41315622e1465f40ad995214a4056413d852a1362097c41305e5049e15e813c821f0a6c6a440ad86be02b207fcc49113903ee00d817902f6327420d82c1174903762018b8681832af41ef8cc8817f0eec1398c8f06d216dc542860308aa06a2055c217142501ce3c882170fa9018648082171289010e20f8940801706cc6054007817e001c0608043028e320403980ab0816002c0308c6d07ce03040218147036e198419d812e817f01840038393017e05240a38043134a01cc1358043028e033c47d40bf80e602ac205800b00c231b41f38043028e06dc33083410676))))) (q (q (q (ReplayFast.packedGroup 6 0x2c3215ec47d0442124a12ec2bd129a10544bc8e1d12ba064c5ca8bef01be0b0418b824504ba07d421a42bd92f20af41d0850f8a1e260215ecd2b0ef614a410b8b8f12d62394299895d06020c1415e4533830a08d462342a587160a92294c97912fe14a44b584831a1514a64bc897f08ca0dec076897a8a4b38744ae451386fa2d5a187c469061d143e20e897c82ef220c3ba84a7081211b44a888df004211fc219894b060a03b4187894f097206540bb817d0452090423e837d1a3e0ba42bf8599040e2acc1068367051e14261cb87c882ef10242538177093234941988aad129912e625c817889f70f2c689446d88da375a008c007002113de13986d289eb085436944f383662fe2278c1b3185507ce0f989e6894313dc10b8211094113b6210899c89cf09cc4cb44e184e22bea134c46904d11376139827113210f1e5c784cb071b0e5c1a68c88865309d410442c5858a13c4277425780b60f5c12b832a853f08641e74183853e0ca41e48182853f07342018409071a2ef214ac3cb1cfd0716745829f0389047e11a82a482070a5408183c70b82047a17ec2250551073626e834505fa0e341e481cc89bb0d141c683c903010ca61e4832889af01540608019001f001c0074443888621240d989c8888706dc22143ad80b20f24195834918ce02ec1d644d5802e2c2212bc35304ad128e1888b8c88ff0c44209843282a324c40a8821b11f10bc618882f0875b0eb405c8c2305aa2b4a238c0071761112e1d08c14857716bc15d4269874209a46774407925a29a446183351401040637686d502021c4a1bcc2731afd0cd61398450863b007c00541518ed2242449688f9039e06140da8b7f02a102b62b885690a3e175403480ad0891087e10f82dc85d72a3c26a42e18366157c57942cf8926112c57140378ae215a428f859b0aaa01a4173803702a507e62c386f103f10a3e23184dd08fd08de4a689bd01a623da0f9c9f3077627a20f6c97b124a034c523416782ce108420f885a82cf20c420e882c82a306d40a840b5851e02d439f81ed1056059c10b8185188e08d43fe41ed8ffa0a3c05a873f0042059c10b81ed045205ec0bf8a9083db0d440b340b582ce11b405a8bcd105502d60f6828f042e059a049c2370a89011e0018047012607cc05a42cd97ba0cdc5904233801a08ca158c2171a3908ce1d08232851f105440d425185620cd4289850915d2183414784a3059a094426b8476851f11d4238828f09ad0ac627a84f708e1059e0b38e25059e0bac27682e10562139c6e38d81042a01ec49c42eb85d6372c68382b109ce0034203811508e636b2175c2b109ce059c712800d080e138427681151b5a073c23942e181c637140b38e251b022f0c167c02512710ac60718dc51b020ce40b38e250562372c0138bc2856336040718dc505620ce46e382cf1c750ac60bf817903920ac2167c0e31b8a360400684050b362a54175837d063a0edc1bc84fa8563038c6e28d810672371c5e38bc880f700841998a8d165a031c0d582e102360d64051807a82cf0b3c2bf855d02ce372c1588dc6859f0b3c2768b4512710b3e0b38dcb01c637146e38d81001a101c565823109cd059e0718dc51b02003420382cf004613b456584e706722f140b342cf81c637146c0800d080e101427084ed1596139c19c84fd04ce16bc1be8381059e0de41db8d0882cf15c42ae8dc719ae059c5e444e19b8e06146c084e1059e139612a8cf889c3371c0c2800d04660e5c49c8cf9046a155c5738c5083b30ce40ec8cd681c7038c276800d080e1384273801180222c22270c4e51272100c01284e089cb371c11dc2151b6d038e2878e2509e636040718e2b059d038e272800d047608cc6d68939072e038a287c4031bf513ee1c082ce89e7100c27085810abe371c27e80270562372a276c4110f9d139e208885289cb100c00f84e19bf6389226fc4ff09fa15b415dc59d182109f615d81ef04f907f616a81fc89b7106458044d580161b5c66b44d3869e07542d4445b91f2253c6e6888c850707546e982830ad501ae19d811d00d50306006800500120d1c55e80c116321c541a98c628183003422d83270181131e006800500120d14578832a801b104c00640e3825603ac0718b8281eb099407a44c3877630fc2b8857f19cd12d600f8cd088f709241cb847a83fb07f468a44898912109601484248913109c43280230e91109e0138025084d11ee1c1821b176610ec2da817f0a5635ac2e344598052009c434443b89b230ea132c265193510ae00f8d94884f007c3b14425804a00843a743a9877a30fa07bc01f1b2500be0128d92801b003401780f712350e7e20f899e8713365c138836f896a15ea07bc00d005e03dc20f8904865f107c4f4430b948210745224293883e28b2125c41f123507ae20f8898831b28c420e8a2c81ef003407b415587062cb207bc0f7005e246a07bc411082a00bc07b8155001a2c2c10a8361044a127c1ca85bd0bde1c6c38e8919123a0e0c6f3836708ea0fd41cb83a9083a0c041cf84250b7e1c2c22c84fa82ab1054017800d11e903de20a802f001a23d40068411005e2474017857d123103a620e88b2809b2d3c575400d82aa10ac05d8411005e1014201800d009a109c635831503d603dc1cb83a101d22dec2bc8ae7031903de01781550856013418a842701ee) (q (ReplayFast.packedGroup 6 0xf546fe449b887a11c21eace8707aa0e142198479868a2b7a225c1b31c1d0f561ea863117be0e321eac38507aa016c219c44b08650f561ea8ad715be0f6c1a68333139e0444094846d0c9a11b40d9841f08f20e04582446d804e073c29143d5870a0f52225c41f17be2202219c41f10210f561ea802707c3107c44043d5887a13f425d43859d0e080420f8891064b3674138832483bf08540ef436d8046009c3a84259883e108451f420185723a1c10082590046009c46d42599d0e141421e8471083e096468d88d484b3346c1b642019d0e080421e82d904b2009c2388385071b107c4574385804e0e141f9855d083e2bdc3f74385804e34da071c1cf1526038a12cc2011d0e141427e859d0b7a058c21e847104b2115468d800b1075096621e84710ae23a1c5fb836d11aa09643f8436d887a11c42b881cf1526038c2a4841f012629f2173c1cf15250a7610b858684c300641a38cf108262bc212cc1b31ab5080620f825882ef080454b846b07aa10f40bb425984923a1c462853714c5092621e83d508d6152c0068a97040205de1f484cd089613120aac2730b5102be057824902ee0b9c5c78311171a098423f84950a0102be17381770492237c73d894f053a097c3ba8955015e0552124c17705ce086c12c838512ae2674477836d1baa09243c1436d933a0db44cc82b1131d0e1612c838504360b9c0bb829d171e0f1c1cb88f117aa1e121c2c25902ee0e14173436d882e0bc416b836c870b0a7456c836d05e2117c0a1436d9312239c74485a30ef909261898249071a0bfa12cc2e704b2255c5db898e84b3096410d42d38366055a11fc36d08bd05de1f0817704360e141b082e7047e0f746bb8977044e0de4169887b09a625c2169c8e30a1a04e43748433169908fe173817712960e144b781b50a0208a411f8b27165208344b9828f88ce12e42538411032a0a3c120417784360b9c1f0838505a605da219c0d901b62bfa171c5af1a110b4e2d282e305a6386424d42e399d22ddc4c642d38a1a0a0420884a7097205fc0ca843305ba0c1423e837d05a505de1f082e7070a086c4a8833705c60dfc4aa846d02ee1bba2d6c1db177516662cc89748b53007c258442b842e10aa2d3c19b190e2f3418a841117d916965bb88e889372ddc43f43e187c225b4173894f04362ddc4c243e189360f84173838511c625dc1d08d2b06f21de42d1c02109610f8624d82e7070a086c2d185a508d20e8466183011a560d3418283e10042395c3c245a59cae23c22d1c95911be09cc5ad819b096200843ba459f84e612c65ec8c211589126e1c2849b05ce25bc5db894a8937167c18783a1093612c469582150efe0a541be8b2c8b3f126c4a8458b8aba15fc5b8438585ce0e142c5859e8b43085c6d9439b83360e6a2cfc99d11de09cc2cf8229159a2f640e48021190e1e0a2cfc6df02fa39f43c14599883a25c2294c4650a51165611c802516cd162e1738385083a265c475827304722f6456680210392321c3c0438592660b9c10d838504b3107412c438592ea2ddc4c743238b5a0c8a173c21b0ba60e1417385910b1625a42b3896506220eec5a38de68b230e144ad821b05ce174c2c589690b22169c4b2459192d20eec47087c9072e30d457e8b4700420c543bb458b870a257c2e9838512920b9c4b483a111c234ac3bb802107ee25942b5c2731a310fde1d087c885cf174c1c2894905ce256c4b081b505b2159c470877712ca008410b8a8c85cf0e142e9894905ce086c2b5896506fe0fdc4b0456b8ad6086a173c385129212b4390871f0ba6086c2b5896105ce25922b5c3c512c10e162b583848b0f008c732456b883e254c4c582d9036a0ecc3c0456785b20c440d144d583a230e21c2c3851b3e107c72688ea893703b418743e189fa2a742ce83b70d710e161f08385093637f2003c00709a90b1600382c489b7001c26d42a7800e0a9a2afc00716110a6e003829a822b001c08a455b800e2c1a2acc00717f9155e0038a888a4f001c293454d800e2b6a2a5c007150515260038c9e8a8f001c5654545800e17ea29cc00715f114d60038b7c8a4b001c30c450f800e2c5a268c007157d103e003840e8937174c10d841f09360f144c5449b8b420dfc4c583f797ba166c6fc43c5836a0b320b5ca9102d62d9a1c2c49b06af107c4c342e7866e37e42cd8a9517ba0b9c63a8321070a0d5c1fb83c48937174c2338e2f07c20e840768e8519dd0b3e2ca85d708350b3619b82cf06fa0b341fdcb0509a2083457643e1883e25c21c8c00708222b6c2538467074214ec24d84e9098232d412142f380060d6a178c31108260e4417883e105e50e4e22481e987ee07a212ec995083e259a12cc0891315086e292821b0326149410d80fb12d609644bf821b0a4a2e54114853484b314942878a8b0437253412c839312fe149414e877b04ba2e3c1cb88e504362ecc1c18e390b690e4e12c85250a1e097e253846103ea0a040ca8241072611f20fac17903ea32fa12cc94d12d6143c12f825912fd097e4b5825f0a4a118412e84a7050212e40ca824108fa0df468f8e3a8483090416e870d02f90b4e2308529094e328c5818397041a2254671425f8a4a05fc25c425984ba33a429241a3800e11842538b1703463904169825904be126457683fb09dd14de0da80388a6b1b0412e4529800e) (ReplayFast.packedGroup 6 0x2cac2df8504811b169c256876b10da007c27f85e3126e32bc0ea834f199e09c413785530121022e2d383190116108c2818aa1011a02bc138860508e502362d3808b084612bc23580bb1d02023426f8089137102365e083971d02022c2d3878f17aa275a045c5a7063212bc1d58391015e04dc138808d11da022c51a408d8b4e1d5c5a2857f15520d54468408b84e20094476812b0116373427f8bc30d8e0c6c2f1833306720234051810f10a10eae5bb8b2b0a0a2d14012875087232f041cb8e810b4e12bc1c88a3917aa1eb21c8cbc1072e3a042d383910eae2f5446843919d022b64612837d0b4e00945f285050b3a157417483050722104422f8585086d0e4610a839111a21f442158a78872308e46a78b67168a00943ab4269941623b444f40ab810a12bc055890512160cdc076826901122442055c085095e11ac05589a5133e101444340ab810a0c64257846b0ace16440558391090e0eaa055c271095e11ac05583ab074234ac24484ff1a362a145098dd31145159e0428e81090e283c4528e111429121e0448140875727c45078405114902ae11c80ab16ce081c0128e330b020eac44c40ab883a02aa0fec461090d07360e6852283e307c40fe44af89062f8a236c46d1bc512ae12f8566890f10546c142f988220be21cec7a1083a1e9216dc21704722ea438086ff0aee121c257839c8287050c23f845f05b612aa29ec41d11b9134e3ac88cd09430084246c0ed09bd10165f283ab81da0aea1aac3551985048e05d830f080a11942e0839b0176003c091801c85a30d54181428d883a27c213bc0e9115d08b64f881d3883a27b20e5ca0f0283107450540e197a61eba026cb1d189e16ac0e48aa10099021618c822d015e021407081411206218c2cf8365003e066c3b041418282225c2cf83650042066c3a6414184e20c646e688ed1acd038609b831901c2148c0a08e5710e905060a0892116ee24f20a0c271078205541b284d303361db2070c2270632022c2918e57116a2ddc469408b84e20094282812b07f211cc2bf8ac115ce07240e981cb155205040bc817d0452370c72480e1072e0eac1078301094210c43754085863208b40578271010a221c4d68e7711e50216138808b091234ac0e383a1069a09dc489886512220f046278323010a123471b4277804a229c452853d1639022e13884ff0a7e09dc48988650782022c08542779a3609dc47685a307ee228a13bca1704ee2282116c56b045a0c6429180bb061e0a3429b8ddd05a2108e0128e1a85a313f428284ff0b3e16bc2b885e3112e26ec6428dd3069e075414283b704d60244411812905a10a3614688fd004a2242146c59f13bd08b644389ad11e61c943918273004a2b142828caf17b2074c0e585710afe08b411c81a704120a3421185888ad715ac2d980bb061e14dc6c985cb083a175e3b8801f10e5172e01280210eb9171e20e89468b8312ac58d8c288b6b08e427845b381760c3c6c985b30b6916fe5da87648b6b14dc437876d02aa250a2d9c0bb061e009401085b18a6e1d622a6c0bb0a9915ae2b580bb0b6234ac1bd848908d2168a2d8c3a10b4a168c0128d3a8b4716942d185a9883a28722d2c41d1221168e1398caf17b208e4452456b8176168c695837b0912119450b856b1425168e1d0890d142e228472d8a148b0f2f0c5ec8339047220c22a6c3cd1a2509de13b8e768a6f2b6436f8bd1190d148e1aa84ca8247014c05d8123079a049a266c7c50a8e212a262cc0119d508fe18a823e89770c440d183a288f30dfc582423f88d60e845eb83cb1a260fa422c823f01b911662628c15099910ce138850508e615fc6cc43db804600a43b3411182220ece0b9816d155d0e36011875483bf0e04596416b82d6058c192838d005214142bf8c53083e077c1c888d4871b08545b2886c870b39d40e341df83be235a1abc1850046141471d4347883e288a0b5c32502d6038c46181b5076622f43aa416b82d6038c1a38201071a0d5c0118b25083e0c543ac4357953e107c19b88cc868f22e40da84591b9d0b9e2b88d7282d705ac07180270a0a15c41738d9a85f733ec1be82fb06662a7a171c41f117508061888b2482d7009c718415189fa0b8a088c21502d5038e12480e306e23a1c0888c7701c6324c071820102220d5c56f834702a214dc51541518222038c0b181070022053421e847102a104460888adf070a10cc07183db068a22aa219c0e307b6044456f8385087a2f7c2108daf0a9a213a1edc0e302222b7c1c283db081a21ac6ac88c487b72b5c56f83db070a0d3402d81070a450e1605d8cc68223080421940e381c62b5c1a983850222038c56f8347097e0e14071811115ae0d341ed8055139e0e642918862870b038c56b83530222038c56f8347070a0e3401c814d036a24621c2cadf068e015421e89cf002211c40b1848906c20e6427e83a51999038e1c28dfd0222038c21e826081c73a1c1c2811100aa107c4b88881087a009c0e786f30a0a2f2c2b884211526038c2a4898e87ab06dc6ad41119d0e044423c84ba82230f5408885f088db273c47a411182c607841ea84bb15ae0f6c56f834d0936016c1b0822519b20e542c38027039e1bcc23684ff0b7a04a42f183670222023c1cb8107014a34ac3c445879126224410c81d10ded148e0e78027158a1b8423644bb870a))) (q (ReplayFast.packedGroup 6 0x174074809303d60e3c45741eb81760d840f5836f01da0fdc0138441084a0d0a220c0bb1cd6262a1fbc96309ea24321b7c9ed12e239ac48d41eb942e07ac4a14093812622841878c1e8127024c61e836f0ab6258a1b7c55f1b7220b2049ca170126265c1eb8cef08422a02049c30f01262a020f5c0270a062a846298a7f07ee1102074c0d101d20dbc0f580ed083e227a1b7c0e901a2017429e841f0176397c1b788e089eb09d401284f48a7b02ec20f81e304c625a2074c0d101d20c3c276c41f1a7503a606880e9061e397c20f85a489bf2ebc6e940e981a2011402e855b061e03a4276896881d3075423980270b51034606880e910c603a4068886f01d20344022805d09be02ec722886089bf0c3c2af85530a7903a606880e911fa03a406884df11ea03b447d44df81d203441878ddc81d30344022805d01d2137c48d80ed126d137e2af894301e715143ff40e981a2011402e80e9017603cc26f80ed1c8a23a22b1c41d1275137e1b08b0b06df085413a836f041103ce49080ed127903a6187855b0abe171c20e88ef04ea075456682290a0206cc40140d181e60344448888901d203b444740e9861e34d2068c0f3008a017406888af11b203a41c7c0ed119903a6187855f11ae16d43f740d181e6011402e84df001a02ec09b856301d20e842348ce31986310467e8327044e0dcc1c78225042a09cc06840e980ba011407984df01d203b420e88d081d303cc0744563916a03b446944df861e156c2af84df0aa710743f98545836614041148c2a89bf1fd446e8885036608e459140f3808a0174079802f1cbe26d426f80ed13a5137e1878e5b13b9109610a82750da50b46012828384ea141416840f3804a03cc05d802f13be098c4ac40f3861e156c2af80f313be2794141895881e703cc540899705c709c472c40f3804a1074175885e808b017403c8045084a02ec05780f305c63884012850315421c0c225c275196d0b8e171889a884b01e4022830f16810b4610a858a808b01e402280bb015e0b444e088f704e2397444542d1808a02ec72280ae84fb16140bc4045808a017413e807905a109f603c827d1382222c72f89c6880b09cc657427d861e01e413e8025084909f618785050afe09f452d8ccb14b909f620e82eb108901160228545015e017403c827d05a31014168427d861e01e413e839705a109f621280251b8614142b8823914b636f4530405d84920172132c43d08d631040bbc00d02ed017603c805d017602bc02584d309be0094131c1d508e50176131805d00f209947108487022227e4225882680bb01e41878425001e11ac1bd826300f201742028c2506fa098c03c802504fa205c4d78dab137d09f6012850504fa0dde5958a5084fb07540128e0f00160dda131c07918ee09f405d80af0aa6099424382630742158a131c079090e099403c80bb015e098c2b1c30309a60d34721455398ee09f4022c0bb015e002403c804b09a6011426fc8a901da22e2022c6bb0089134e51180ed14a1012e48a80ed124901166e18e7904520d34704817b02fa0bfc02281ef009509f6187807918ee09f413284d3138a10844d044d3890e04444fc8e1113ed121e44d81111115099647b8111120d098e1cb826504c6024c48342659b86099411c89fc84fb31dc03c830f0a8a09f4212c8bb07c3107445f427d815e11ac1bd839700f210146e1822902fa309c13e82c907c11016131841d124d0f865eb83cb07d21322132c1110842271207cc26501f10a0e138823905050eae20e8794839b07343d943918ba2071a1a8c41f0f0d0a1610c89a883af0f8443c41cd883a1eba03cc1cd00f20d44437407980f211a40e681d7191a39ec1c8407980f2307c0e6c425039a0a1403c841f095e0eaa142c1d700f2009c2828563082a10120e6c285039a10942358079004e10de20f810e884b01e420f8437084a01e41b0832506860c3a212c425086f10dc243448d841a0682202c23503420834202448780f2107c220c421066a2a02202c027174d075e03c811103ae2aaa1a8c41f00f1075e03c83510222101422083191d0202bc0138111025613fc2f181d7090e39ec4da41d7804e0d3c0eb4487822211ac013848d083e274a1a8c40507ee0d42202c40500f22fd403c814d00850d461a8843786320d521a8c351084b010c03c4405983e01e21d5c9371a4e246a021c42100850e4603c841f09a622ba1a8c079046a10840148350839b07345c74351883e29f41a889dc850b108403c426996ee24020f1c8a7004a244a087ca3f091a29da030c90100c236ca072ca791b42275a042c57f0ae209cc0d38209035617aa03cc08500f202ae06f831701172e540c9817905822b640f14079810a323404584af091201e422a89ed08e6256c740828c80f30214646848908d613f427f848d0b5e178c485889f141609a40ea8e0f069e2e841428961011e06ac199882b0146014c00b8078811702140458c8d0911022e045891310ca09cc657890c811702146468415084a022c28184ff15422a140558e7b062e27cc13985fe81572fc44f980e517b1022e0428c8d084a2ab4045408d802e1512045c085082a284471982730a0a2f642b8857f0472069c1048a0f0356083418b8160810b021405585a7095e11ac045808d10c61d8447d88f5003e1232046c08b0b4e12bc1b0808d16ee) (q (ReplayFast.packedGroup 6 0x284c50b82db134d0186023805d09d608e404b824709c2089c388806113f2138c4ff406189c22aa42bf8a95168a107418c87a11a960e4202ec239008a11ac12484af00ba015c05d8bc1184a01e41cb823f07d609ac0308c57155204a42bc858115ce039c0108cf305761e7a02ec24908d603241bd823f083a01744fc40c9849212bc06880c913cd034607681408193256c4f5827101122fac646879880ff14e405d8115002620c406489aa80f302ec1ec8c2507d6045a039c02309a901865b58798808f01e40238061123601cc07e854d01e624fc4a182730b422db447e4073812e249c475827116da23f45bb893680c32b6402380610b8202ac03f80fd01e601cc11c87d71baa2a02039c0730042167c5b3821914fd01ce3ec827316da01cc6d9879080ff1704055807f132a29f43eb827100422db468d89dc80ff1704055809701a2086c03f87ba81a31704055809701ba034427c87cd14ea274c5a28da08157389c1cd4061812e011c022846500c202ac3eb8a5b0042043a055c54d0156037606e819316da0d9427340dd815e09c41b28aa902fe15fc2bb8b450aaa33e43c8406188220e6c64386df09520182055c54d09f6169c02e84d280c30774122405d89f2262c03f87cc808f01e404b805d01f2011c055854d00c2064c5ca8229044631a40d5841d1856251a030c41d00c2251a055c8f1015e09cc5b6405d81ca03a407c843f0a522b642d385c101ba03a420e80ab023a017410b8db314c22ddc53d411d948a28e41588a4281d302ec0228dfb081203a2080c02117b1039607c8047008a2b642d380e506a637ec20483ac81cb02bc21f841503262e5426d80e481f3011c079c26508d6011456c80d101e602ba068c41501a103ce02b80bb07b2309427d85c107d60fa408b845904f2100c0cc82f481cb2c6c17a40d183260adc17a84fb0b81011e04b80d1008e10744948947009a0f0422784530ae503462578097008e034206ec41503260bd2068c46b15b2034427d85c107962f5c1f4845908060bd40c9841d1252247c134893a81a3107448f80ed1275025e02283531bf610240e383ac808f011c03cc2f10b8211fa023c04703260d92035c35d1a11011e023806b083a03f402282711c8a27944e280ab009a2d6c1a68e0b096501ae023841d00d6025c0558e5700f229843ef8021042a01ee03d8bc2815739844f24097808a151c04b89e5138a208402683c1023a114c05440979cae01e66dc885e80d729146ea836503361eca027c097009d011e03c82b700f201142ac80f9008e01ac20e827109f636143ed87bf0e8a0e2c10c874a80d701142ac8047083a1ecc5138a39107a0084597806a808f004c6178191008e003a03cc0790b4e02ac076841d13ae29543e88021042a08ec5e1807b10a902ae138841d137235ec51c407989f601e420e80ab00ba11ac1388ad90796117c5eb837d07d2116406e830505d2165c2cd8a8501ca36840d484530db22712055ca430f6626e40108d1a8127342419c8a9880f311ac11f837a80bb297c4f08b7714f1011602e807901a2075c03c805d008a22840f2886e808b0174049831700f2011420a8c8d01562d8422240ab883e2192049c05d00f2111c02e807909d90176055809300ba01e407980d11b6a23aa079c07900ba0114192890d04c63234213408b8496241203cc1270115017607980ab01a2048c09380790202017407684dd08a22582080c95b066a25da03cc0d102460e84234813501e6049c0f0812b029a0c3c06883a108d204d42428227015601e41b0800d01da338c181840f19fa0c9c26e86e906e61b941f583e9058a1b3c15983c3020105360f0822708aa0de436e4135993204d4161849c824f0c5c06f804482470344045812304ba03cc0458123004a049c7358428824f098c50a41238116034417185d281a302ac02d80bb01a1022e045804481e702ac2a58177015701e402280ab06aa2d02022c0450126148c0224093868a060a022c09301e621bc0798093008a0c5c2238045062e024c0798005000601e445d8d310246235c46c888104ea2aa42bf8b450b6103ce0498045062e001400180f313ba23f403c89c11a62396c4ef40f38126011409380f3062e363a079c0450126049c0018005029a07ac48680f301a30f5c068825681e700144758283003e1db400880f283d700140018d311285053603c8926824f05340498127008a07ac00280031a62009418b8a81142a0b444ca80e908ca29f42828da083d7396c02280050006049c6988093142e07ac091899683d708e46e18595072e085c1bd846514fd049e022831700f22d040498079004a14141bb4093808a024c09383171a69049e0938093008a107418b8005000634c446e8d7911a1049e0498045062e01e41f04093808a024c093841d062e2402093c0050006049c18b8025080a34c47164127862e01e45ce4093883e01140498127062e1692093c045000a049c049831703d610742b185370562175c4a2826308ca03a447741eb808a049c00280031a62024c18b85c6824f024c022831700f2107449440d187de049a049c0450126397c0684123824603a612b83d718c9034620e83171c2229ea049c317000a000c03c8d31083a384452a405d879233ba022c0d100ba011404989df134e23f419a88908127107c1cf8df1061e0e1a022c0d1008a) (ReplayFast.packedGroup 6 0x37d209ac12b026a04dc080807a8283022450541378632011c1ce4135845a04ae03d8e350239049e3f381238366025a08ecbab036a28d420e8a38821f09cc087411583aa0c72087c3bb09c62a6c5a58322820308541c084e51c5614c46b184fc81e738d43d7407b808a01ec18c80470f1a03cc022807b0202132c1a6810f10322d8c19d89c8821f128c080c04500f626c418c80470f1a272419b8bc301e7008447c407b8632011c03d80f306ae0c64023807b01e601144848b450aba35d450040f3808a04443ce407b80f601141ad801908862eaa03dcbb701e60114515823110920854496802100f503ce18c8047008a03cc3d5835b00321cf407cc1b3175503ce18c8047008a2ddc3e140ef968a264a076c04513262d1447c40e98502118425384a509320884150829708fa0f7c08b40e7841a1292072c41d1191037617083410b3a2d4a064c33b189901de646802c80bb0e5c62d402d85b2011c016833d008e00b402e8169008e00b402e8077144e34ac18a8397122a08d45578b1102fe32c45124077884200b202ec045137a1204491402d805a011c10d804501ba01dc06489e71342041c08a8827036601741c08d228193039406489c481cb38d40648a2680ef121403b40dd805a011c10d8045143e27d44de8a49008a041c08a80dd009e22da06ec045107e06cc5cc85690aaa362a04bcb3d0511011e16c8c8d01ca037404b8047008a041c08a8111018a17c2072cc8d008e01141b88045083e08540d0892e81bb011c0888c8d097d011e02285a701ba041c04b811501ca011c2c640e5808a041c08a88290672280c50081b70bee227402b800f0026268c5e28e00812f00b404b40dd8b4e01144f480dd1a5632344f58883072e267c4f784d91ae903762d3822c81a306cc0d340c99a561b7c24a80aa818b0ce42c640b1808a0e8c1814097991a02ba03ec045139500b616c802c80d709d41f2402d80d601f4646802d01fa011411b407d80d600b403e406b80d609c4219809582e605c4566406b812a01ac069802d01fa011448386d103d9025601685a713cd01f664689ae80d70c540168045149237a4016804514920c04022841d0dbe02ac24a8a4c805b0b6463f8c8d0059012e5f08570805b012c035804f008a041c0168339178601f420f816d03b2272a03ec04500fa268a016c547005a0114266841f105101f619c81b3178a0b9a027c315038e013c36f406b808a28b46b8832e809b011414989e880973234025804d18fe01f4035408d8212021e062832880fb09d4022807d113a033c435407d8782011473b8909004e0e12035c04511960c94504404d80d6012c186804501fa0134465887d04ea21ac699835e809b011407e804d15ca274413a845a809b03f402283dd00fa023413a80fd026e089c374804d010e12c2046c0451c9624d203ec045078224d401281870aba2f0c18d85e7039209f203bc04508b901ae02580451b1231fc0228a33115609d46e68916809731fc0228d2b038e0e5c1a685a7009601ac44689c911f2268c19b812b004a08d4568831e80d7011402580fd02d628044848b730871012e4f481111361011e5dc8c1c808b011402383a108d2012c6ed807c806300c42bf4061830a33e2025c04708d20114119830f00120e8418b8b390096124414a806b07d60f9c03b404b808e0e840228b39061e0c5c29c8ddb00c2086c18083051cf634ac02582950f720df401084fd0a0a16742b882e91ae628840da89ae80c3011402383a11bb611a4030807d846610fc2074061808e0e84022830f001208cc18b8469052a2ce41f583e700c21244035807782be01dc0e2815c80ef057c03b807d016206f46c682f480d70c04077819f0862090c274849680c3011c1d08045052a0df46958e7b06020c14661834d1bb601ac0888095011a13f46188060811b16bc2ce808d05d22052035c045008e0e846ed83170a7202bc59c82251cf60a541f483eb06fa0f2c2348233081e0254064809700d615fc06881fb099103461358d21057d01ae297859b154e01aa064c095008a011c1d083170a7239ec695829506fa0c041828cc3069a032406880dd00421e7c3c3848f19a9037627e8b630b3a2ee417489ea81a30e8459c80ba8193070c022804707420c5c29c830f16720894695829507d20fac2348233081e00242868079050204e416e80b90552026c13582bf039208a4064861b040903261d08d2b167230b43de4095808a011c1d08ddb062e14e4057830f167208946958cc3052a0f9c1f583cb06020c14004807700fa028c04a80b103820a6436687bd06b2025e02383a11672085415a408d8bbe0a4418f407f824a045a03cc1db03e205e2027c19b190e1714027406b8ffa1fec5df880080c3008c3b0405d842a2682024c27304e223c2023c04900860174024804700c208d4014841f17b22a02030c097168212bc2358029086d01762108049812e011c022805d122227f40308a1d04e601242a68143143227c403f87a50042161c68c808d1355012604b891113fa018450e8273142a259c1e0807913e201ac41880490f4a008456284531539012602283150092151a03cc2f1028501864fe846b095e283c4f880ed06f608fc25087a480bb011c5c08047048e0174275807900c102ee10a828480f308e403c841d0f42040450b40798a9a323411283cd083a)))) (q (q (ReplayFast.packedGroup 6 0xf7c0de409d945635e4519408f80b20284611809c811b0c44196403585da33d200ac045006a01dc00a843d01c6023c6fd8319015602340f089a3030607542388225072a02ec37b40ab80ee02460558d2b066231c436f408f85b200d2046c48701c6221a01ac08d017e034c087835100f60c640f584fd0a060fe42ce852d0a4234f4205834f03aa333c6578091015e023c1db826b0252044c08d841f02e6060c01a410f81a602fc046807b0292043c0ea834f063201ec18680af003e333c56284fd0a060fe41db826b0a5a14840488129022610740b6819f1c0a26e20b6c11b07d606f40fb8e051a8a23d20a4c8890702384c44740d3817e023418c8522817f05b40468015017e387c07181a7087a038c56f8471110e1e1c4cf83331352007c6f240bf82da023400a8149066202fc0fb81c101a61dd43a683890f2507064a7888d07122732069c1c1003e034c43b41c18a0a13f470289931295052644580a90f1635744d740bf80b62b5c1a682b9003a02fc0a481d5111105b6046816d0029069e443878701da25220b6c41306220bfc1ad834d003205b42a4832c82db222c3c58817003e07542e7408d802a01cc0468e8701523a1c70f841f133e060c70989a4811b01cc1a88073002a3a1c05481d7026a387a039c0151d0e02a4039808d0f16043e3c483811c261e3a046ce87015202340b6802101d62fcc5c184fd0a5a043c0cd81f71ad238ac4db419b850206f4289828e821f043c4eb416d9d0e02a447a8ba311f5043e04489b9033e384a046c9af070238ac298841d138a0a0447b80eb1caa35a4106828f138501ce0398483002a134439a8e870f162e3c265834d0f1e11fc04481b7067602343ca40738906005474380a900e604d401084d106222e3c265847f069a1fdc47d81b706760cb4046cb9f092a2cda043c48309a101ce24184d11d0e205c0e08e87137e3a1c0bb81c9171e05f41cb8bcf11ed01ae1c18d68802b01140398077002a02340b6810f05b201ac4468c3d134501ae0cd810700220e0403580870fc5066e043888882db39bc087c0151ae201ca046c08d00e50056039801512b2023443b82731ade30f44a4408d8d9601da039c073002a043c57280af015205b4057819b011a1e2c1a783630ec1066e44581db169905b63cb88970816271a087c073002a043c3c6888d01da253a046c275077e007c5b785050a0616f42bf8541011a3292069c88901a6218a087c073002a043c0d383bf03ca05b40ee84fd0b7a33140cd416d82da07920f5c01f0046221a0f2c0870e9905b626b816d03bb007c0edc42310c505b60b685050fc615c46de41a790ee1dd40a1c273150d043e3cb8959112e03b600f826280e703b403980a980f626f2039c0a9002a03b40578275034e050c039810e828702bc1868237135d03b600a81430f1a253c20f80ed1345050e0d380a9002a050c13a83bf06a601646ed8397195616dc29f8a85021606a40948c4482870d4c4a582ff0286376a0d3c1a700f60d2c4de41a7802a02a41a58ae5015e09d468881a6821f1e2c08789a0834f2e3c100839713862a6c25589c481531e5c4e8801512b209c408789ad061a271c1a984cb03b5021e1df8dbd03aa15c42b780a90b762a840438368821f07440118ac4817f00740a488890f12205400f85ce802b005405f80fd863201da05fc10f002a03f403d8e6f00e702fc0c1807307021e220c1c381133d043e07e801500f6060c08780bf06fa07dc0de819f870226e20c1c9bb0f2e0e044818bf3165a27941068219094a278a07ec01500f60f1c03d87971206008409a401581fa07940ee819f002a060c13981a71bfe30f401288f2802b016c00a8313001e00345c541e59116271c03b8405003e1e2a0eec5a7033f07140ee819f08461c3c431419f83ca07ac202819f111a218c07583811c5614c472a8d69041a129444941eb9a6a101400f83aa83cb22240cd801f0f1107764e88897137635743cb41c580b60c44241834507a20ec409740fd838a03f470f8353038e0774083839e83bb015c00781df0039060e4e889bb135a0e6448140fd838a03f44de89af0702271c4df843f1a3e17b420e8183138a270c6e086ee81fb076c2d380fd03ba077e1a98b9a83bb0074293846d020e26cc3c4881504e600840c341db93a231cc4dd41c5838a0d2c70f41d78046008447941c58696271c03b878b0b3e070601088f6837b0a0415e41a7880a1134562419f8f2e10143a6419b93761014444419186762d8a0b6c27502d9061e0db8bf883070e0c64841778a0e317a0b9cd61133d05b61df8ab682d708540ef415f8222011a0a6c023026b13f40af404782d60c64023814d0f4a04d403d8045171e085448884bb165a0e0c50c414d826a0d6c00c816b00f605341e380f910bd053603d813506320804057831105fe0d345c78397159e0edc0a6416b82da04d403d8141171e132c1cb834d02d632240b9416b80f604d40b68b8f072e05040b58cff186905ae09a84cb069a10741ad8019042a127c2d7816b0bbe21720b9c07b17e6244a0b5c07b17e624f20a0c41d02d60502005c00b18422d9a0b6c41d0632011c3d0816b826a01ec10a849f02bf16f42d78311171e132c1cb834d06ce0c7c1be8333025d0536179848303ea06640ca8279022e04641f88e6d099104d6088813482870e0466d413786fe) (q (ReplayFast.packedGroup 6 0x5ec70481ef033200bc04687b1094e1184120408d84be1ef2017c07f039900762d3801d01ee1ed200ec1c5005e007203fc045011901ce00f80a50079012600a889080130124004804500e602a404d8483009101e61c180d680e700240228107090601e45db80b880130114083800d0012152413b8045001a152400481070156063415c8045001a09fc004810700e602440644073885602d451e4049808a01cc024807f00f622da03fc02d00fe222c2918889111e0cdc0ed8bc280ff058c2918097013a032c023830d050202bc1478053097238f40ca807e819738d4454409d82c60ff404e804701962cea04ec8a90fd2037445c4097842a2cec0da88cf19d222b2024c073008a027402488ab0662011446288c7012e096c2a480e4812f011444687eb081a025a04ec073013a0124198888911260dfc1f9899310ee024456f874d10c60ccc5f4409d812201cc02483310572034c04e8ce90fe20bac010887081a7049c458409d8ea233a43ad4073808a0274039802d01a601ec05487b7003e31ec52340d3813a01cc01680d301b6007c70b80aa81b71e243c5878f066e2f0c012876081a70274039802d01ee38d45db87ac81970a04106828e80e7032c069804500e5034e06580910662034c15c80450856048c39e40d3808a1f1c00f804518f62992065c0cb01220cc400a89b513b61e441bf801f1c0d032e04880cb08560ae4198801f016a31ec53a40b596d215c40ea8115016a2a4c2a4841d10a902d65b4857103aa045454980b481970ae4064c331019233a4091873881931f543a181b31c1e1dba04ec0490a45022624180aa801300340028009087a31b41d74049808a10f429a831108ce0cb2020c3830969007649e80491af5002e00e800b1d0e010403d8a468083002c7438041003a01e4044807316ee248c03b8b770f6e03ac10a8d750aba14bc065838b0336292a03cc07b143d007600580411d0e01e404e801d139e02e648c89cf00ee05b43d6401d80f238d4020800b1d0e022403b809d0a1a288448c87ad061a00842d68281015e2d3416e805704f20edc007801d022d02765db807980f200544e9409b939e02aa03cc07917460104055407980163a1c03c408980163a1c0b1809b011202745338141148d0276044809b0082002c743810f16ee2fec518409b81120104095800b1d0e1cc404481b500163a1c020809b175a38d4513409b9c6a2452044cc1700163a1c56a8089011f00544ee4041811e01ec047800b1d0e010404d80770f6e291c0da848304be03d426882251246085407581c30d7d026e743810e811f120c0058041011a1434743802d0b5a0bcc12f828105ba01fc05782010f72264c3688b45124901fe1e9827900fd0106241804080f300544e04041808207240058e8709a2132c00a834d13a62704064881c8083120c0bc851900163a1c01684d102f237b40be8b8f0bfa0bcc24a809b00823402027c215029d0076090801c8017002c0278079011e041c04e408f820e26c2039c0151395013e03c800b009e01cc4e78077015e264c18687a9168a2452039c00b009e376c1cb8079139e01cc04780b9021225bc1588d1d01ce25ca05cc9cf12ee1b4451d408f801601e40278ddb072e273c18581090b3101ce4e789bb0212252a027c0790016273c027807700e6273c04780b100ee273c13984c3122a1ea410a82090afe14bc72a837d070606f451240b180ee05ca047c9cf023901ce03989b4809f002c058804f06a6002460c85ad05022e6c16e83d10386023c092832b021a0f9c1f681bd05f902ae00a89b480f3120c0054071802a277a037c07b149d01b613980d080b309cc0c3404182fa09ec1618057013637b40bc4035804203ac62e400b801602fc01a82270016034c0208077015e01ec49180ef0f6d010628681390a4e01641a98cbb00f20bfc020807101720cac036806f01560f8c140822505520b72069c015006a002c069841d1af2299a069c0d3131100d6005807b001600d405fc0bf139500d602b800b002a00d403b8a4f0f6e085413982090afe14bc552883f09a2043c50f850d09de248c0748df31ca9002e085811300160f7471a8227015e0c3410a81970366036c51484d1108d036e13883bf01b5002e0898057027a14342778077021638d410a800b0292060413983bb156a0df41c181bd0f6237541d241819c6a05ce3da892102db00846c94149842a01dc3d48915145209cc104857f0a5e39541c180e91449002e00583c7042a09cc104857f0b7635e41888301072e2ecc21f8e8314a5002e26882150a1a015c0058b8f099616b41408397069a0b745678125076e045c135872b041206cc2bf8747168a2012005c7c1108e24ac010800a827b042c0af8113027a35e4398413d80ee29843e08bf31255044e01a810b1bb60d4c293839705fe0c14739821502260de466a896f021228ea089c39705fe0bbc1768181076e37241b5403586a60bfc02c8527006a0d4c0278b9b0039042e00a89df021601dc4e0879107762d3401088fc8217277c293805906a6376c17f8397060a04244a980351ce626d2084ccab162a16dc1148a850c1102c61a980b081b7020410a8d791326344422587050a8616ec282857b195a0884151810902160dac3018713027a036c25e860b0a9e04c2087ce531491034e6be8a68817f298c6bc8a6e8157) (ReplayFast.packedGroup 6 0x292406c8a22804f00f40628043002e107c210807701a601fc046802d01de0e0401e802700462e5c60185bd14ee0d9c1cb805e804f1d6401380dc805b00f4231841f04b2129c02f84e9072e00b424c408d80ee0314069807f084200f400b809d004602341c08095180629ec0fe820d0195023600b803d083202540648a45011a12340fe409d815a03bc04a80cf0ebd01fe01e8043002e107c022809d08c628b453687c514c603bc25382cf00ca13a4011807f0ac205fc0ba8498813b005c2108045007a058c0548b970b3a177407280ef013a025420d8a7281cb025451940d381e6031603b8bf1083e011406980c5004603941c08df518062142072c41f1072039451a40c58f5e03143a040d3883e212c3e280e514c502b604a87b4815302543e5409d808a101a048c2c10e19019620c84c502b9017e274853a8087005c10e8419037602440b0819d043d00f620a8043008a017c01b8007083e10840b1803d0a923a1c536816714ee034c60f403d883e3234032885914fe29ac01e87d480cb107c04e885d0fb2008c032409d81c22144531803d0f99010e20a805f008a107c02184d704b228b451e8a350a920e0c10c83cf1481010e02f841f0842027453e82190342010a04ecc8d0a922e2441c87af01522902046c2731241017e20f805f14b208640d0892680bf2fc407a80ad008a03dc07e841f0842105404e805f070202341c084ad161e39c400085030b7214ac2c9856515660ee430082e906ce0e9c1288a7480bf12b420f8421002e017c1b68a3d04320e0c6a880010a0a03245b3852b0aca15c4137826d02de35a4066847708ea11bc0fc81b103490276256801700be28b404e80010a0a14ac2c98565031229ac10c838b177e11dc0fc80cc811b384c04640f7808a107c04a88d91482355c53740f581ea107c056801701de28f4077841f0432068448d40f5815a03ce00b835a81df00dc2ab40e980461eea032c0010a5614142bf857104320e2c6f28b5f019a05bc03281a481b7119c0a340ad883e02b44218a51083e296403b821907b605dc0b78b66815b01145f880ac80f306dc19d800109fe2d8c2ea8a850ada112403c8c5e815b03f420f80e9015a01d451a833904ce37d409640ad883e0cec0db80e5007202b462f817102de2d9c10c80db0f8d03a6428884b174620e2072c023172e16bc2ee80010a360cec0db8177032210b41c9832081c308641c583ce8123005c04840dd8f9a2c3c3d740db8f9e2c3c3d840d9870236aa069c3810a21033e0138b0f0fa5032e49e8b2d0fa5032636985f917f1030e1a984c70a4d02e618882f8816f141c05b8a3b07aa290205bc27300ce2b140e88a34816b129c56e40b3867232f2058c023008a09cc01e80cf158a0744497403d804613f42de8cc507020d9c1fa80010a5618042ce85050c0e15fc1398aeb007a08245fc84b7045e08ac1838309042606bc2c74063841a047a01fc1ab041a056a01ec2730da614142bf83f90a2e09cc5758ac517f2059401f803d0186018c17240ab836e019c61e80ac8153008c13981871469029e28184ff04e6315204ac273012a09cc5ec816f15890276013838c8137004403b409788420412048c1bb02b9023601380230ead01fe0e88e6280f307a4190406f883e1f62033c2731b7d013e54a85bb064217cc57a4049808a02a2023c14b02bd00de02281068017002c004402f809200bc02280091c8d00be004802f002b00544d3402f806e00bc02380e3002a270401380ab161e274a023c4ab17e9010620b82d6806f00dc022800903c200540fb8395044a276c10c81cf0ded00de01b802f01c60cf201bc027026900be20f8ab8805b08a4070402b8432010200ec341006d00262d38009003a012400a81550f21002600e800900e100961398aa4803b011400e8025005635e4461402b803a0094015802d008e128c71a802e808f15143998dd50fc100ae00e8025005638d426b85a7005f1d446ea88668057169c059802b1af21fb2015c27302c606cc278806d09e62a9411485710ade083c108817d1c12309c28f85c303de06fc15586c505920b1c03384b70db61bd435b80d9026215442a7802b014e1622012c01d008a00244658025005a23043af8875004204d40174025808a232c012802f9c6a22d2012c4d701f21fd200ec045001200740168025005e011c03d81550f6d011e004801d004a00bc0aa8009003a0094017802d1c6a130c13987a906b6006410a8aa50e7500be022806f1c6a0114037802f003e2da427e855d0afe16f45208311171e132c1ad8397069a00641b3837d025e0ccc5b188470366013a017c02d008a01bc0b187c10f6a011c12f808d0ee601e43ee4025804a09cc26f402580120074022806f1c6a002400e8523016100760228009003a169c01282df00fe00bc07b87c4805f09cc017822902fa0724562801f01e501fe0228e3514dd00962d3807f04e6169c012822902fa07245d781a880ff29043ec84cb00fe10ac1658a7e805f09cc105857f16d203ca012c27304162c7c2bf81b516d21f3200ec5a7003a00bc1398dd30ade170c25b8aa1083a058c104820b080a083c1088229004a05f40bd8c270a0202dc15586c5058e06b411e85830b1204fc0a286b4805f011471a87cb126a3014534401d803a09cc6e9856f154215c42d3820904162da4551822902fa))) (q (q (ReplayFast.packedGroup 6 0x5fc10b845719d60042034cb4500b9015e17d803a807b0d3403481a50146020c0e48057001100d664b84348037006c1a28574806709ac08b8119023604a406382030069007603c8bb8802701140a5800b168a01c44824011942600443d1803d002603b40044013808a2814019803b002620bc26b89ef06a6376c17f83971a8239a2009c033007600443d1803d002626a40d9811500120d4c74384cb143628344f7801d162500ce00989a900221e8c01e8045140a0ef4040882f006608044f74033812607640198150810300f40228a05094627bc6a0828b1419004600882d913dd00460228a05002626a44e780fd0076004441781b301020024707890e810303f4365803a80f30144023403d80f2004c4d48051007901e64878965002626a441781b300f2383c004808100421e8c26780768103004c4d4882f036602ec5464079905e286c00989a901760092027c2250ded004e009804f007610f406d803c809f2fc44f7804f010203f43d18045140a273c2ac882f141a243c0108078809f02440228a05141a00245f889ef003e2c3a009c097012a002450d80130076013c4f789cf01661564417404f802600ec0278a1a80270254004890f0026006c061401393de273c29383611a8227bc00980170f4620bc0108dab1419025e0228a04812b286c0a18091991a1e8a046c5cd0075016e0da813a807702444d0803b13f6085c04688271b6e01dc02d408d812226840288b40807702444d0803b011a279a048c03b17e2279a046c08d0aba35d44fb408d80821e6c5a2890680ff007c0044073841a343a01dc077008a27d403982df134200ec4fb407380ee1e6c022810113e900ee4f383810296273c3cd803b0ab2209c02d8daa80770e04004803b003e13f44fd80011b5616e42de85ef176608646f08c090a560fd403f405b99e6241a01dc009003e00ec70689f88077007c27e85bd13422fc44f38cc507020d9c1fa83970b3a000428a87290e4e06ac02d8017104e02940d78c1b00e60b9401d825303160cfc078840080b7140c296841902c2083472a890680ab27d419b8a008013227c004889900aa226c0228ba31139002604e800900aa025c44d405580aa025444c4055913e0d6c00d802f011a015420a86e30a92229202acc3700aa1f94017843d08ce14d444c80910a1e016c0048da310f1015621e80550122098444c409d91420b641888bf1034634ea04bc0fd0e9e025c10c8b2d10c9025e02283831139025616f8045113a024402d842e8123011444e8091186e02542ae857f0a1e00241bf8bcb0a62025c0178c8d0e9e086472a8864812f085c551815704e606cc45382b90fc9025661b8091008a227404a850f001102562dd859b06fe3432048c8a11a76227c21e88a71af203840178009012215c403380390fc902460228e031139002604880091a8d024601188a303fe351c4588045118e00244388c8d17fe1d6a047c18f195a056a042c02311fa26d41cc89ca80ff040c066406f8046038a031ca03139e27b202bc057013d00b6210802c804f10840118027095610a2013c02705b201ba013cdd9004e06140318b930875018e02282d9004e29c414e87ca809f02141dd804e80bb01c402e8063120e023c4878c8d00fe126c489407f920a01fc485408f920a023c070890a811f241c4868913087a107406d891080c7241448580451746242202ec905008a2424479890b00ba241c0238337036a0b34031890e80bb24340da8d79122610f402e8dfb10ca1224706405d808a242448289cf01361fe41a0849b1a560174487407f8ec60114484838116aa241c48689cf04e635e454388f310ca376c2938397002e17a41a087f880e30b640388865091201fc48384d7121a1fe40ea8177121501fe03882d90912011409a890880e3120c26884cb17e21fe41a6835311e6241c48585df189635d2028c07100a21e7c485807f094627aa03fc04502d62802028c4a300e201fc028890d0042361a028c07100fe052c028808f03be01946c38021120e2e8c482408f836a01142448e0d11322274047889b18060f142e4408f8296023c451825b05621524453408f893602366bc88a680a306d40a5808d00a202bc2be8dcf0042241c48783c51209014602881b5008a376c1a9839706920cac1ef83e315c6023c2be8dcf0042243a047c95b12be34e44b2408d8912373c706887880ff01143ce8d290f3101c603b809b09ae0ae401b89eb13e60ac444189ee80cb011403d89f480c7085c23c403d883a2862016c023011d009e0388023807a008c0168026807b00f40138023002e003c12c8039991a010c16a8055002e106423084a700ca02442a482cb03fa056401c870707e20fac5714039808a155c0508133017900b601b8006801f0154060800e804700b401381630842107c0b38a77036e323401c8097183e008c0c38e8704e62a02016c027007a10642a4841f00c600a40168d91123601fc04683410a122cc2031c03d0832009c20f854900c601fc0468399070236ac6c8408d808a29bc53180b1068202aa03fc027083e011442583990ffd018e01e8419004e107c2a48063005a02da031c839003602e2016c01b00fd009e0138163168200b420f802700ee011401e87bb1492288c1c0892700c61292016c02d002e01fe05c803c805b01dc20f802701d201145f88a511086) (ReplayFast.packedGroup 6 0xe041c187b1107600840bb807480070114003800100162e54114800316be2b0c5888aa101aa140a001c045000e000402b800b01be000c0c9817903922e5411480fb182600242de8e2b06d21ec41db802108e600cc0028972801310540044007808a00040058c13032603ec5ca822900ae0e9400380450002002c06f8003032605e40e48b95045203ec20a8acd04d609c400485bd1c560d9c1b488e3072e0edc1818099005100262858581034a00fc1034007808a1da448b8931043200c45af4001800e00040068023001201ec701857f001e0834011841f005a12941ff400f8046107c103823511f9003608880068013002400680770022095400740118012003420f80231381003602282df083e05a40424009808a107c011800900de02fa004c0450bb10006003841f00460004088807c8003001c20f8023001200041a3806f136a29041d9821509ed0006003841f004600344e0800d000e107c03b80e900021554007c41f00c21eea006c00700de009c1888e29187a001c011802f083e085418882d90826003417b886f0eb208d401c400d804600bc43485330ea5002600381110046107c4da802301fa107c0a68790800f01140068019000e013400981f3007601dc3cc80251699001e00c800f000e00dc1398c8d007a0052003c045000e006400780090f3a2804414802500b100260038019001e0e0400487371056059c0708011094a38ac039805c80130e0400c800f00121e7c715802509f9002603383410095001e00c800f001200740e58d79000e005200ec04500120064007803b008e334c024879d1402105400b829b00fe029a004c019001e01140288015082a005c0778009014e007c01a879d00d200ea00cc0190076010400e80431bea01dc0278e130f3e20ac00b802b0012007c67d85b912c20edc20a805300bd013e0218041003200ec00e8df51c26269403c882a8087003402189f100aa0044073800d003201dc00e804f0f310156006801900ee00743cc8219009f2cb402e4043801a074a00ec0450082003400c807700760df46a083810f3227ac00e899f0bc227b4146846315c6129c260853b09320e5c1148b6b00b90106022800d003201dc01d89e90f3a01545ed805c804b008402e4019808a003421e8e8703c2006450180ff083a11c450380111a820e542338219028e013a00cc045001a004c00c849b1a2d00667438009001a004c02082191c46035c00f8e031c5615fc2f6853116be082423a806b09160ab41da824c801b006401d8bf100ca01dc0068011002a04d402e84a3171e00841cb87370e321c5c5d985bb008500660068bf10176005416c831109ae38a4244805b151900360228025001a0a9c01d8bf1002a0064023405f80ba00140644025803200945f88014804b011c10a80250076135c0b34057808a2a2c00540438ae2157466b82d301a22f241278287055e079a020c49b002100f602d8cb880732c9c299805a8067140c55086051589006e04784151802006a002c005006500de002809a806b00142af402b800a155a014c0050231006e0c78034801f0114006c00d001e2fc44d6400f801a2824007800900561e9c23d80410021003e00d800d001e2822006c9f3001a282200dc0451412006c4f9800d8702003200dc029003626b2014c34b0012285c4898e111421001e0028006801f021c4198b8f072e003c00884d915ed003e0a5803b0956011a006c00f135a0114504800d1421003e0148011001e20cc7338a1d14220d040dc83fb06e900a60228037001f00a40074037941220cc09b803b1bee244c6dd87a7038e0d4c0f184fc8057007c015800f106500ae08a8a1680332fc4255400f801e00dc4f9400f800a00642ab800901361e9c0228a09007225a40158011082e003c02b4039800a149201bc0451c2e2822014c0051226078c01085470f4d00360028381001a300c6d5803b000e20ca006c913004232343d34005800a0d6c0408029006e273c02f803900ee1e64010800d06c207cc5a689e6807300a401b89cf00be004a006c05f005200dc4e7801300be00a401b89cf001a00144f38043007a27ac4ad8039075206244cf40438052017c01b836100c6273c146403d80be00a401b89cf13ce27ac00e899f00ee02043cc8021168a13f427f80430ae216bc28e8825177206dc01e85de8053008c040823500da00a410a8b6680db00dc4e78088806f011401b806d00e2120c1494081890600dc045805f800a011402f4071890627a2036c4910015017e06f800a807337bc285808d0027017c4128039133e27b40e989f10366004c743849b001200445cc8abb15ed004e4f589f3056201b400885711106004c3cc405f8072267c0e9805113e100e6038805f03a627c402280391a81017e0e989f1008a27a4038805f00720042038cc8d104a074c4f884150a9227cc3cc89eb00b20084482405f80be27cc14f89ea80bf017c4f6843d083a036c4f8405f80ee1e64021890517e627c2021c0230f3201144f4890501d62e0c2968ab300d60044038837d06ce0e5c02f804280e3008c4f6807109260a32038c0230832118c106807113e2152403b8799120a00845b38229016a010a038c02303a501a618c80770f0e01a45f8879880d30c6403b8ba30f3d007618c8077008e00740da80711c7e01a43cc40718aba176c0a981570892)) (q (ReplayFast.packedGroup 2 0x6c1224003808a000c00380010016037c00b8b950452064c07d8c13000a08645af857b15422a140048835054a1cf2004c0450016064c0bc81c91826317c5c187c2800b011402b800b01be005c0c981790392304c3e3884d004205dc5324003808a001c00080570016037c00b819302f2072407d8c130006) (ReplayFast.packedGroup 0 0x8a00040058193082a2e540bc82c10006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24252 : (runProg 6 (evenMask 217) (s24252,get4 s24252 0) p24252).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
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
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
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
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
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
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h10 h21 h25 h50 h51 h57 h67 h74 h75 h85 h89 h99 h110 h116 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s24252 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R Z6929 u75 75),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u96 Z1247 96),(R Z7613 u118 118),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 (R Z2471 u46 46) 48),Z3868⟩,⟨⟨Z300,(R Z7078 u119 119),Z300,Z300⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z7851 u119 119),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,Z2996,Z4458⟩,⟨⟨Z622,(R Z7318 u75 75),Z622,Z622⟩,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z3322,Z5597⟩,⟨⟨Z990,Z7466,Z990,Z990⟩,(R u10 Z2145 10),Z3561,(R Z6789 u119 119)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6957,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z7743 u118 118),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,(R u51 (R u49 Z2590 49) 51),Z4022⟩,⟨⟨(R Z352 u67 67),(R Z7103 u119 119),(R Z352 u67 67),(R Z352 u67 67)⟩,(R u96 Z1557 96),Z3075,Z4618⟩,⟨⟨Z705,(R Z7361 u75 75),Z705,Z705⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3384,Z6299⟩,⟨⟨(R u116 Z1031 116),Z7493,(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u99 Z2229 99),Z3656,(R Z6814 u119 119)⟩⟩,⟨⟨⟨Z180,(R Z7011 u118 118),Z180,Z180⟩,⟨Z1404,(R Z7765 u119 119),Z1404,Z1404⟩,Z2748,Z4162⟩,⟨⟨(R u10 Z472 10),Z7151,(R u10 Z472 10),(R u10 Z472 10)⟩,(R u96 Z1603 96),Z3133,Z4968⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7393 u75 75) u119 119),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1943,Z3446,(R Z6727 u119 119)⟩,⟨⟨(R (R Z1143 u85 85) u118 118),(R Z7542 u119 119),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,Z2315,Z3733,Z6862⟩⟩,⟨⟨⟨Z262,(R Z7053 u75 75),Z262,Z262⟩,⟨(R u96 Z1451 96),Z7817,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u113 Z2921 113),Z4334⟩,⟨⟨(R Z533 u9 9),(R Z7294 u75 75),(R Z533 u9 9),(R Z533 u9 9)⟩,Z1723,Z3211,Z5240⟩,⟨⟨Z934,(R Z7418 u118 118),Z934,Z934⟩,Z2083,Z3500,(R Z6765 u75 75)⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z7564,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,(R u112 (R u110 Z2376 110) 112),Z3826,(R Z6885 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6936,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z7617,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,(R u113 Z2515 113),Z3872⟩,⟨⟨Z319,Z7085,Z319,Z319⟩,(R u32 Z1521 32),(R u51 Z3007 51),Z4506⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z7325 u75 75),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,Z1833,Z3327,Z5618⟩,⟨⟨Z997,Z7473,Z997,Z997⟩,(R u10 Z2152 10),Z3614,Z6796⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6964,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1360,Z7747,Z1360,Z1360⟩,(R u116 Z2669 116),Z4078⟩,⟨⟨Z374,Z7129,Z374,Z374⟩,Z1570,(R u116 Z3093 116),Z4674⟩,⟨⟨Z724,(R Z7375 u75 75),Z724,Z724⟩,(R Z1918 u97 97),Z3397,Z6419⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z7498,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,(R u48 Z2248 48),Z3665,Z6840⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z7017 u118 118),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R (R Z1412 u75 75) u89 89),(R Z7799 u119 119),(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,(R (R Z2757 u50 50) u53 53),Z4186⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z7156,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,(R u96 Z1607 96),Z3154,Z4988⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7398,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u110 Z1959 110),Z3454,(R Z6732 u75 75)⟩,⟨⟨Z1148,(R Z7547 u118 118),Z1148,Z1148⟩,(R u110 Z2326 110),Z3758,Z6867⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z7060 u75 75),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1458 96),(R Z7826 u118 118),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u113 Z2933 113),Z4354⟩,⟨⟨Z565,(R (R Z7302 u75 75) u118 118),Z565,Z565⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),Z3250,Z5263⟩,⟨⟨Z944,Z7422,Z944,Z944⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3517,(R Z6772 u75 75)⟩,⟨⟨(R u32 Z1210 32),Z7590,(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u112 (R u110 Z2386 110) 112),Z3842,Z6893⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z6942 u119 119),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u25 Z1312 25),(R Z7626 u118 118),(R u25 Z1312 25),(R u25 Z1312 25)⟩,(R u116 (R u113 Z2550 113) 116),Z3876⟩,⟨⟨(R Z326 u5 5),(R Z7091 u119 119),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u32 Z1533 32),Z3031,Z4534⟩,⟨⟨Z666,(R Z7330 u75 75),Z666,Z666⟩,(R u116 (R u99 Z1847 99) 116),Z3339,Z5662⟩,⟨⟨Z1018,(R Z7482 u118 118),Z1018,Z1018⟩,Z2170,Z3620,(R Z6802 u119 119)⟩⟩,⟨⟨⟨Z150,Z6969,Z150,Z150⟩,⟨(R u25 Z1372 25),Z7752,(R u25 Z1372 25),(R u25 Z1372 25)⟩,(R u116 Z2674 116),Z4114⟩,⟨⟨Z382,Z7134,Z382,Z382⟩,(R u32 Z1575 32),Z3109,Z4722⟩,⟨⟨Z749,(R Z7380 u75 75),Z749,Z749⟩,(R Z1923 u97 97),Z3420,(R Z6639 u119 119)⟩,⟨⟨(R u21 Z1099 21),Z7524,(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R u48 Z2259 48),Z3675,Z6845⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7027 u118 118) u119 119),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1426 32),(R (R Z7808 u118 118) u119 119),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u51 Z2805 51),Z4218⟩,⟨⟨Z519,(R Z7165 u118 118),Z519,Z519⟩,(R u96 Z1643 96),Z3158,Z5116⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z7406 u118 118),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,(R Z2002 u35 35),Z3463,Z6738⟩,⟨⟨(R u21 Z1161 21),Z7551,(R u21 Z1161 21),(R u21 Z1161 21)⟩,(R u110 Z2330 110),Z3764,(R Z6876 u118 118)⟩⟩,⟨⟨⟨Z286,(R Z7065 u75 75),Z286,Z286⟩,⟨(R u25 (R u21 Z1483 21) 25),Z7831,(R u25 (R u21 Z1483 21) 25),(R u25 (R u21 Z1483 21) 25)⟩,(R (R Z2967 u50 50) u57 57),Z4422⟩,⟨⟨(R u10 Z580 10),(R Z7306 u75 75),(R u10 Z580 10),(R u10 Z580 10)⟩,Z1756,(R (R (R Z3262 u111 111) u119 119) u128 128),Z5306⟩,⟨⟨(R u51 Z955 51),(R Z7449 u119 119),(R u51 Z955 51),(R u51 Z955 51)⟩,Z2122,Z3524,(R Z6777 u75 75)⟩,⟨⟨(R u96 Z1232 96),Z7595,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 (R u110 Z2390 110) 112),Z3852,Z6898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z6952,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u25 (R u10 Z1317 10) 25),Z7630,(R u25 (R u10 Z1317 10) 25),(R u25 (R u10 Z1317 10) 25)⟩,(R u113 Z2557 113),Z3881⟩,⟨⟨Z346,Z7097,Z346,Z346⟩,(R u96 Z1547 96),(R Z3047 u115 115),Z4602⟩,⟨⟨Z670,(R (R Z7357 u75 75) u118 118),Z670,Z670⟩,Z1871,Z3359,Z5979⟩,⟨⟨(R u116 Z1024 116),Z7486,(R u116 Z1024 116),(R u116 Z1024 116)⟩,Z2202,Z3637,Z6808⟩⟩,⟨⟨⟨Z161,(R Z6997 u119 119),Z161,Z161⟩,⟨(R u25 Z1376 25),(R Z7761 u118 118),(R u25 Z1376 25),(R u25 Z1376 25)⟩,(R u116 (R Z2678 u115 115) 116),Z4138⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z7147 u118 118),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,(R u96 Z1599 96),(R Z3128 u57 57),Z4831⟩,⟨⟨(R (R (R Z773 u75 75) u80 80) u111 111),(R (R Z7389 u75 75) u118 118),(R (R (R Z773 u75 75) u80 80) u111 111),(R (R (R Z773 u75 75) u80 80) u111 111)⟩,Z1931,Z3434,Z6721⟩,⟨⟨Z1114,Z7529,Z1114,Z1114⟩,Z2306,Z3703,(R Z6858 u118 118)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z7031 u119 119),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1444 96),(R Z7812 u119 119),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2843,Z4306⟩,⟨⟨Z529,(R Z7169 u119 119),Z529,Z529⟩,(R u96 Z1649 96),(R Z3184 u46 46),Z5186⟩,⟨⟨Z920,Z7410,Z920,Z920⟩,(R u48 Z2038 48),Z3491,(R Z6744 u119 119)⟩,⟨⟨Z1173,(R Z7560 u118 118),Z1173,Z1173⟩,Z2340,Z3813,(R Z6880 u119 119)⟩⟩,⟨⟨⟨Z296,Z7069,Z296,Z296⟩,⟨Z1502,(R Z7846 u118 118),Z1502,Z1502⟩,Z2985,Z4438⟩,⟨⟨(R (R (R (R Z614 u74 74) u75 75) u80 80) u108 108),(R Z7313 u75 75),(R (R (R (R Z614 u74 74) u75 75) u80 80) u108 108),(R (R (R (R Z614 u74 74) u75 75) u80 80) u108 108)⟩,(R Z1762 u97 97),(R u48 (R u32 Z3284 32) 48),Z5588⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z7461,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,(R Z2134 u97 97),Z3555,Z6783⟩,⟨⟨(R u96 Z1241 96),(R Z7608 u119 119),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2404 48),Z3861,(R Z6919 u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z6930 u75 75),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u25 Z1255 25),(R Z7614 u119 119),(R u25 Z1255 25),(R u25 Z1255 25)⟩,(R u113 Z2507 113),Z3869⟩,⟨⟨Z310,Z7079,Z310,Z310⟩,(R (R Z1518 u85 85) u89 89),Z2997,Z4462⟩,⟨⟨Z628,(R Z7319 u75 75),Z628,Z628⟩,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z3323,Z5602⟩,⟨⟨Z991,Z7467,Z991,Z991⟩,(R u10 Z2146 10),Z3572,Z6791⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6958,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z7744 u119 119),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R (R u51 (R Z2600 u35 35) 51) u52 52),Z4050⟩,⟨⟨Z353,Z7104,Z353,Z353⟩,(R u96 Z1558 96),(R Z3077 u52 52),Z4654⟩,⟨⟨(R u110 Z706 110),(R Z7370 u75 75),(R u110 Z706 110),(R u110 Z706 110)⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3385,Z6349⟩,⟨⟨Z1036,Z7494,Z1036,Z1036⟩,(R (R (R Z2238 u75 75) u108 108) u111 111),Z3660,Z6815⟩⟩,⟨⟨⟨Z184,(R Z7012 u119 119),Z184,Z184⟩,⟨(R (R Z1407 u75 75) u89 89),Z7766,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,Z2749,Z4170⟩,⟨⟨(R u10 Z475 10),(R Z7153 u118 118),(R u10 Z475 10),(R u10 Z475 10)⟩,(R u96 Z1604 96),Z3146,Z4979⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7394 u75 75) u119 119),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R Z1948 u46 46),Z3447,Z6728⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z7543,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,(R Z2316 u46 46),Z3739,(R Z6864 u118 118)⟩⟩,⟨⟨⟨Z263,(R Z7054 u75 75),Z263,Z263⟩,⟨(R u96 Z1452 96),(R (R Z7823 u118 118) u119 119),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u113 Z2924 113),Z4338⟩,⟨⟨(R Z534 u9 9),(R Z7297 u75 75),(R Z534 u9 9),(R Z534 u9 9)⟩,(R (R Z1733 u33 33) u50 50),Z3222,Z5242⟩,⟨⟨Z936,(R Z7419 u119 119),Z936,Z936⟩,Z2084,Z3505,(R Z6766 u75 75)⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z7565,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,(R u112 (R u110 Z2377 110) 112),Z3829,Z6887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6938,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R Z7623 u118 118) u119 119),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,(R u113 Z2517 113),Z3873⟩,⟨⟨Z320,Z7087,Z320,Z320⟩,(R u32 Z1522 32),(R u51 Z3008 51),Z4518⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z7327 u75 75) u118 118),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,(R (R Z1842 u35 35) u52 52),Z3328,Z5634⟩,⟨⟨(R Z1011 u52 52),(R (R Z7479 u118 118) u119 119),(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R u10 Z2156 10),Z3616,Z6798⟩⟩,⟨⟨⟨(R Z113 u35 35),(R Z6966 u118 118),(R Z113 u35 35),(R Z113 u35 35)⟩,⟨(R u25 Z1362 25),(R Z7749 u118 118),(R u25 Z1362 25),(R u25 Z1362 25)⟩,(R u116 Z2670 116),Z4086⟩,⟨⟨Z377,Z7130,Z377,Z377⟩,Z1572,(R (R Z3101 u108 108) u128 128),Z4686⟩,⟨⟨Z735,(R Z7376 u75 75),Z735,Z735⟩,(R Z1919 u97 97),Z3412,(R Z6433 u119 119)⟩,⟨⟨Z1095,Z7499,Z1095,Z1095⟩,(R u48 Z2249 48),Z3666,Z6841⟩⟩,⟨⟨⟨(R Z190 u67 67),(R Z7018 u119 119),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1413,Z7800,Z1413,Z1413⟩,(R (R Z2759 u50 50) u53 53),Z4194⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z7157,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,(R u96 Z1608 96),Z3155,Z5011⟩,⟨⟨Z883,Z7401,Z883,Z883⟩,(R u110 Z1968 110),Z3455,Z6733⟩,⟨⟨(R u21 Z1151 21),(R Z7548 u119 119),(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u110 Z2327 110),Z3759,Z6868⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z7061 u75 75),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1466,(R Z7827 u119 119),Z1466,Z1466⟩,(R u113 Z2936 113),Z4358⟩,⟨⟨(R u10 Z567 10),(R (R Z7303 u75 75) u119 119),(R u10 Z567 10),(R u10 Z567 10)⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z3258 u111 111) u119 119) u128 128),Z5265⟩,⟨⟨(R u51 Z945 51),Z7445,(R u51 Z945 51),(R u51 Z945 51)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3519,(R (R Z6774 u75 75) u118 118)⟩,⟨⟨(R u32 Z1212 32),(R Z7592 u118 118),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u112 (R u110 Z2387 110) 112),Z3847,Z6894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z6945,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u25 (R u10 Z1313 10) 25),(R Z7627 u119 119),(R u25 (R u10 Z1313 10) 25),(R u25 (R u10 Z1313 10) 25)⟩,(R u116 (R u113 Z2551 113) 116),Z3878⟩,⟨⟨Z329,Z7092,Z329,Z329⟩,(R u32 Z1534 32),Z3032,Z4546⟩,⟨⟨Z667,(R Z7331 u75 75),Z667,Z667⟩,(R u99 Z1848 99),Z3343,Z5745⟩,⟨⟨(R u116 Z1019 116),(R Z7483 u119 119),(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u110 Z2179 110),Z3632,Z6803⟩⟩,⟨⟨⟨Z151,Z6970,Z151,Z151⟩,⟨(R u25 Z1373 25),Z7753,(R u25 Z1373 25),(R u25 Z1373 25)⟩,(R u116 (R Z2675 u115 115) 116),Z4122⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z7135,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,(R u32 Z1576 32),Z3115,Z4730⟩,⟨⟨Z764,(R Z7381 u75 75),Z764,Z764⟩,Z1924,Z3424,Z6713⟩,⟨⟨(R u21 Z1101 21),(R Z7526 u118 118),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R u48 Z2260 48),Z3680,Z6846⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z7028 u118 118),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1430 32),(R Z7809 u118 118),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u51 Z2806 51),Z4234⟩,⟨⟨Z520,(R Z7166 u118 118),Z520,Z520⟩,(R u96 Z1644 96),Z3163,Z5122⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z7407 u119 119),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R u99 Z2016 99),Z3467,Z6740⟩,⟨⟨(R u21 Z1162 21),(R (R Z7557 u118 118) u119 119),(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R u110 Z2331 110),Z3784,(R Z6877 u118 118)⟩⟩,⟨⟨⟨Z289,(R Z7066 u75 75),Z289,Z289⟩,⟨(R u25 (R u21 Z1484 21) 25),Z7832,(R u25 (R u21 Z1484 21) 25),(R u25 (R u21 Z1484 21) 25)⟩,(R (R Z2968 u50 50) u57 57),Z4426⟩,⟨⟨Z590,(R Z7307 u75 75),Z590,Z590⟩,(R Z1759 u97 97),(R u48 (R u32 Z3274 32) 48),Z5436⟩,⟨⟨(R u51 Z956 51),Z7450,(R u51 Z956 51),(R u51 Z956 51)⟩,(R Z2130 u97 97),Z3525,(R Z6778 u75 75)⟩,⟨⟨(R u96 Z1235 96),Z7596,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u110 Z2399 110),Z3854,Z6899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R Z6954 u118 118),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u10 Z1327 10),Z7631,(R u10 Z1327 10),(R u10 Z1327 10)⟩,(R u113 Z2558 113),Z3885⟩,⟨⟨(R Z347 u67 67),Z7099,(R Z347 u67 67),(R Z347 u67 67)⟩,(R u96 Z1548 96),(R Z3049 u115 115),Z4606⟩,⟨⟨Z671,(R (R Z7358 u75 75) u119 119),Z671,Z671⟩,Z1873,Z3372,(R Z6253 u75 75)⟩,⟨⟨(R u116 Z1025 116),Z7487,(R u116 Z1025 116),(R u116 Z1025 116)⟩,Z2205,Z3639,Z6810⟩⟩,⟨⟨⟨(R Z163 u2 2),Z6998,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨Z1380,(R Z7762 u118 118),Z1380,Z1380⟩,(R u116 (R Z2679 u115 115) 116),Z4142⟩,⟨⟨(R u65 Z450 65),(R Z7148 u119 119),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u96 Z1600 96),(R (R Z3130 u53 53) u57 57),Z4926⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R Z7390 u75 75) u118 118),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,Z1934,Z3436,Z6723⟩,⟨⟨Z1133,Z7530,Z1133,Z1133⟩,Z2312,Z3704,(R Z6859 u119 119)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z7032 u119 119),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1445 96),(R Z7813 u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R Z2865 u52 52),Z4314⟩,⟨⟨Z530,Z7170,Z530,Z530⟩,(R u96 Z1652 96),(R u110 Z3190 110),Z5211⟩,⟨⟨Z931,Z7413,Z931,Z931⟩,(R u48 Z2041 48),Z3493,Z6745⟩,⟨⟨Z1180,(R Z7561 u119 119),Z1180,Z1180⟩,Z2341,Z3816,Z6881⟩⟩,⟨⟨⟨Z297,Z7072,Z297,Z297⟩,⟨Z1508,(R Z7848 u118 118),Z1508,Z1508⟩,Z2988,Z4442⟩,⟨⟨(R (R (R Z616 u75 75) u80 80) u108 108),(R (R Z7315 u75 75) u118 118),(R (R (R Z616 u75 75) u80 80) u108 108),(R (R (R Z616 u75 75) u80 80) u108 108)⟩,(R Z1763 u97 97),Z3317,Z5591⟩,⟨⟨(R (R Z986 u67 67) u115 115),(R Z7463 u118 118),(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,(R Z2135 u97 97),Z3557,Z6785⟩,⟨⟨(R u96 Z1242 96),Z7609,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2405 48),Z3862,(R Z6922 u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z6931 u75 75),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z7615,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,(R u113 Z2508 113),Z3870⟩,⟨⟨Z317,Z7081,Z317,Z317⟩,Z1519,Z2999,Z4470⟩,⟨⟨Z634,(R Z7322 u75 75),Z634,Z634⟩,Z1818,Z3325,Z5603⟩,⟨⟨Z992,(R Z7469 u118 118),Z992,Z992⟩,Z2150,Z3579,Z6792⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6961,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1357 u74 74) u89 89),Z7745,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,(R u116 Z2666 116),Z4062⟩,⟨⟨Z354,Z7105,Z354,Z354⟩,(R u96 Z1559 96),(R Z3078 u52 52),Z4658⟩,⟨⟨(R u110 Z707 110),(R (R Z7372 u75 75) u118 118),(R u110 Z707 110),(R u110 Z707 110)⟩,Z1900,Z3388,Z6351⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R Z7496 u118 118),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,(R u48 Z2243 48),Z3661,Z6816⟩⟩,⟨⟨⟨Z186,Z7014,Z186,Z186⟩,⟨(R (R Z1409 u75 75) u89 89),Z7768,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,Z2754,Z4178⟩,⟨⟨(R u10 Z478 10),(R Z7154 u119 119),(R u10 Z478 10),(R u10 Z478 10)⟩,(R u96 Z1605 96),Z3152,Z4980⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7395 u75 75),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u110 Z1955 110),Z3449,Z6729⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z7544,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,(R Z2318 u46 46),Z3741,(R Z6865 u119 119)⟩⟩,⟨⟨⟨Z267,(R Z7055 u75 75),Z267,Z267⟩,⟨(R u96 Z1456 96),(R Z7824 u118 118),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u113 Z2927 113),Z4342⟩,⟨⟨(R Z536 u9 9),(R Z7299 u75 75),(R Z536 u9 9),(R Z536 u9 9)⟩,(R (R Z1734 u2 2) u33 33),Z3234,Z5247⟩,⟨⟨Z941,Z7420,Z941,Z941⟩,(R (R Z2105 u9 9) u33 33),Z3510,(R Z6769 u75 75)⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z7566,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,(R u112 (R u110 Z2378 110) 112),Z3830,Z6888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6939,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1307,(R Z7624 u118 118),Z1307,Z1307⟩,(R u113 Z2519 113),Z3874⟩,⟨⟨(R Z322 u5 5),Z7088,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u32 Z1530 32),(R u51 Z3017 51),Z4526⟩,⟨⟨Z656,(R (R Z7328 u75 75) u119 119),Z656,Z656⟩,(R (R Z1843 u35 35) u52 52),Z3333,Z5636⟩,⟨⟨(R Z1014 u52 52),(R Z7480 u118 118),(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u110 Z2167 110),Z3617,Z6799⟩⟩,⟨⟨⟨Z141,(R Z6967 u119 119),Z141,Z141⟩,⟨(R u25 Z1363 25),(R Z7750 u119 119),(R u25 Z1363 25),(R u25 Z1363 25)⟩,(R u116 Z2671 116),Z4094⟩,⟨⟨Z378,(R Z7132 u118 118),Z378,Z378⟩,(R u32 Z1573 32),Z3105,Z4702⟩,⟨⟨Z741,(R (R Z7378 u75 75) u118 118),Z741,Z741⟩,(R Z1920 u97 97),Z3417,(R Z6435 u119 119)⟩,⟨⟨(R u21 Z1096 21),Z7500,(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R u48 Z2253 48),Z3668,(R Z6843 u118 118)⟩⟩,⟨⟨⟨(R Z191 u67 67),Z7019,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u32 Z1419 32),Z7801,(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2797,Z4198⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),(R (R Z7163 u118 118) u119 119),(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,(R u32 Z1632 32),Z3156,Z5060⟩,⟨⟨Z894,Z7403,Z894,Z894⟩,Z1977,Z3456,Z6734⟩,⟨⟨(R u21 Z1159 21),Z7549,(R u21 Z1159 21),(R u21 Z1159 21)⟩,(R u110 Z2328 110),Z3760,(R (R Z6874 u118 118) u119 119)⟩⟩,⟨⟨⟨Z284,(R (R Z7063 u75 75) u118 118),Z284,Z284⟩,⟨(R u25 (R u21 Z1471 21) 25),(R Z7828 u119 119),(R u25 (R u21 Z1471 21) 25),(R u25 (R u21 Z1471 21) 25)⟩,Z2946,Z4362⟩,⟨⟨(R u10 Z568 10),(R Z7304 u75 75),(R u10 Z568 10),(R u10 Z568 10)⟩,Z1751,(R (R Z3260 u111 111) u128 128),Z5266⟩,⟨⟨(R u51 Z946 51),Z7446,(R u51 Z946 51),(R u51 Z946 51)⟩,Z2110,Z3521,(R (R Z6775 u75 75) u119 119)⟩,⟨⟨(R u32 Z1221 32),(R Z7593 u119 119),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 (R u110 Z2388 110) 112),Z3848,(R Z6896 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z6949,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u25 (R u10 Z1315 10) 25),(R Z7628 u119 119),(R u25 (R u10 Z1315 10) 25),(R u25 (R u10 Z1315 10) 25)⟩,(R u116 (R u113 Z2552 113) 116),Z3879⟩,⟨⟨Z335,Z7093,Z335,Z335⟩,(R u32 Z1535 32),Z3035,Z4550⟩,⟨⟨Z668,(R Z7354 u75 75),Z668,Z668⟩,(R u116 (R u99 Z1854 99) 116),Z3351,Z5746⟩,⟨⟨(R u116 Z1022 116),(R Z7484 u119 119),(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R (R Z2186 u74 74) u108 108),Z3633,Z6804⟩⟩,⟨⟨⟨Z159,Z6994,Z159,Z159⟩,⟨(R u25 Z1374 25),(R (R Z7759 u118 118) u119 119),(R u25 Z1374 25),(R u25 Z1374 25)⟩,(R u116 (R Z2676 u115 115) 116),Z4126⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z7136,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,(R u32 Z1581 32),Z3121,Z4773⟩,⟨⟨(R (R Z771 u75 75) u80 80),(R Z7382 u75 75),(R (R Z771 u75 75) u80 80),(R (R Z771 u75 75) u80 80)⟩,Z1925,Z3427,Z6717⟩,⟨⟨(R u21 Z1102 21),(R Z7527 u119 119),(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u48 Z2261 48),Z3697,Z6847⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z7029 u118 118),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1432 32),(R Z7810 u118 118),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2807,Z4262⟩,⟨⟨Z521,(R Z7167 u119 119),Z521,Z521⟩,(R u96 Z1645 96),(R Z3181 u46 46),Z5146⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z7408,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,(R (R (R Z2027 u104 104) u111 111) u119 119),Z3488,Z6741⟩,⟨⟨(R u21 Z1164 21),(R Z7558 u118 118),(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2338,Z3810,(R Z6878 u119 119)⟩⟩,⟨⟨⟨Z294,(R Z7067 u75 75),Z294,Z294⟩,⟨(R u25 Z1485 25),(R (R Z7843 u118 118) u119 119),(R u25 Z1485 25),(R u25 Z1485 25)⟩,(R (R Z2970 u50 50) u57 57),Z4430⟩,⟨⟨(R (R (R Z612 u74 74) u75 75) u80 80),(R Z7310 u75 75),(R (R (R Z612 u74 74) u75 75) u80 80),(R (R (R Z612 u74 74) u75 75) u80 80)⟩,(R Z1760 u97 97),(R u48 (R u32 Z3280 32) 48),Z5463⟩,⟨⟨(R Z957 u17 17),Z7451,(R Z957 u17 17),(R Z957 u17 17)⟩,(R Z2131 u97 97),Z3536,Z6779⟩,⟨⟨(R u96 Z1236 96),Z7605,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2402 48),Z3859,Z6900⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),(R Z6955 u119 119),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1348,Z7632,Z1348,Z1348⟩,(R u51 (R u49 Z2586 49) 51),Z3990⟩,⟨⟨(R Z348 u67 67),Z7100,(R Z348 u67 67),(R Z348 u67 67)⟩,(R u96 Z1549 96),(R Z3051 u115 115),Z4610⟩,⟨⟨(R u10 Z676 10),(R Z7359 u75 75),(R u10 Z676 10),(R u10 Z676 10)⟩,(R (R Z1893 u5 5) u33 33),Z3375,(R Z6255 u75 75)⟩,⟨⟨(R u116 Z1028 116),Z7488,(R u116 Z1028 116),(R u116 Z1028 116)⟩,Z2212,Z3641,Z6811⟩⟩,⟨⟨⟨(R Z164 u2 2),Z6999,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z1385,(R Z7763 u119 119),Z1385,Z1385⟩,(R u113 Z2724 113),Z4146⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u89 89),Z7149,(R (R (R Z455 u74 74) u75 75) u89 89),(R (R (R Z455 u74 74) u75 75) u89 89)⟩,(R u96 Z1601 96),(R (R Z3131 u53 53) u57 57),Z4939⟩,⟨⟨(R (R (R Z775 u75 75) u80 80) u111 111),(R (R Z7391 u75 75) u118 118),(R (R (R Z775 u75 75) u80 80) u111 111),(R (R (R Z775 u75 75) u80 80) u111 111)⟩,Z1936,Z3439,Z6724⟩,⟨⟨Z1138,Z7539,Z1138,Z1138⟩,Z2313,Z3706,Z6860⟩⟩,⟨⟨⟨(R Z244 u85 85),(R Z7033 u119 119),(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u96 Z1446 96),(R Z7814 u119 119),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R Z2866 u52 52),Z4318⟩,⟨⟨Z531,Z7172,Z531,Z531⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3191,Z5224⟩,⟨⟨Z932,Z7415,Z932,Z932⟩,(R u48 Z2047 48),Z3495,Z6746⟩,⟨⟨Z1191,(R Z7562 u119 119),Z1191,Z1191⟩,(R Z2347 u111 111),Z3817,Z6882⟩⟩,⟨⟨⟨Z298,Z7075,Z298,Z298⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7849 u119 119),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,Z2993,Z4450⟩,⟨⟨Z618,(R (R Z7316 u75 75) u119 119),Z618,Z618⟩,(R u99 Z1796 99),Z3319,Z5592⟩,⟨⟨(R (R Z988 u67 67) u115 115),(R Z7464 u119 119),(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,Z2136,Z3559,Z6786⟩,⟨⟨(R u96 Z1244 96),Z7610,(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2408 48),Z3864,(R (R Z6927 u75 75) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z6932,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z7616,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,(R u113 Z2510 113),Z3871⟩,⟨⟨Z318,Z7082,Z318,Z318⟩,(R u32 Z1520 32),(R u51 Z3004 51),Z4494⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z7324 u75 75),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,Z1831,Z3326,Z5605⟩,⟨⟨Z995,(R Z7470 u119 119),Z995,Z995⟩,(R u10 Z2151 10),Z3613,Z6793⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6963,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1358 u74 74) u89 89),Z7746,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,(R u116 Z2668 116),Z4070⟩,⟨⟨Z365,Z7106,Z365,Z365⟩,(R u96 Z1560 96),(R u116 Z3080 116),Z4666⟩,⟨⟨(R u110 Z717 110),(R (R Z7373 u75 75) u119 119),(R u110 Z717 110),(R u110 Z717 110)⟩,Z1911,Z3395,Z6417⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R Z7497 u119 119),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,(R u48 Z2247 48),Z3663,Z6817⟩⟩,⟨⟨⟨(R Z188 u67 67),Z7015,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R (R Z1410 u75 75) u89 89),(R Z7798 u118 118),(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,(R (R Z2755 u50 50) u53 53),Z4182⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z7155,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,(R u96 Z1606 96),Z3153,Z4984⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7397 u75 75),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1957,Z3451,Z6730⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z7545,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,(R Z2319 u46 46),Z3756,Z6866⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),(R Z7058 u75 75),(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1457 96),(R Z7825 u118 118),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u113 Z2930 113),Z4350⟩,⟨⟨(R Z538 u9 9),(R Z7300 u75 75),(R Z538 u9 9),(R Z538 u9 9)⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),Z3235,Z5262⟩,⟨⟨(R u51 Z943 51),Z7421,(R u51 Z943 51),(R u51 Z943 51)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3515,(R Z6771 u75 75)⟩,⟨⟨(R u32 Z1206 32),Z7589,(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u112 (R u110 Z2385 110) 112),Z3831,Z6891⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u97 97),(R Z6941 u118 118),(R (R (R u65 Z34 65) u67 67) u97 97),(R (R (R u65 Z34 65) u67 67) u97 97)⟩,⟨(R u25 Z1309 25),(R Z7625 u118 118),(R u25 Z1309 25),(R u25 Z1309 25)⟩,(R (R u113 (R Z2521 u97 97) 113) u115 115),Z3875⟩,⟨⟨(R Z323 u5 5),(R Z7090 u118 118),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u32 Z1532 32),(R Z3022 u57 57),Z4530⟩,⟨⟨Z665,(R Z7329 u75 75),Z665,Z665⟩,(R Z1844 u52 52),Z3335,Z5658⟩,⟨⟨Z1017,(R Z7481 u118 118),Z1017,Z1017⟩,(R u110 Z2168 110),Z3619,(R Z6801 u118 118)⟩⟩,⟨⟨⟨Z149,Z6968,Z149,Z149⟩,⟨(R u25 Z1371 25),Z7751,(R u25 Z1371 25),(R u25 Z1371 25)⟩,(R u116 Z2672 116),Z4102⟩,⟨⟨Z380,(R Z7133 u119 119),Z380,Z380⟩,(R u32 Z1574 32),Z3108,Z4706⟩,⟨⟨Z747,(R (R Z7379 u75 75) u119 119),Z747,Z747⟩,(R Z1922 u97 97),Z3418,(R Z6637 u119 119)⟩,⟨⟨(R u21 Z1098 21),Z7523,(R u21 Z1098 21),(R u21 Z1098 21)⟩,(R u48 Z2254 48),Z3670,(R Z6844 u119 119)⟩⟩,⟨⟨⟨(R Z192 u67 67),Z7020,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1424 32),Z7802,(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u51 Z2804 51),Z4210⟩,⟨⟨Z517,(R Z7164 u118 118),Z517,Z517⟩,(R u32 Z1642 32),Z3157,Z5072⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z7404,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,Z1993,Z3460,Z6735⟩,⟨⟨(R u21 Z1160 21),Z7550,(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u110 Z2329 110),Z3763,(R Z6875 u118 118)⟩⟩,⟨⟨⟨Z285,(R (R Z7064 u75 75) u119 119),Z285,Z285⟩,⟨(R u25 (R u21 Z1477 21) 25),(R Z7829 u119 119),(R u25 (R u21 Z1477 21) 25),(R u25 (R u21 Z1477 21) 25)⟩,Z2958,Z4370⟩,⟨⟨(R u10 Z569 10),(R Z7305 u75 75),(R u10 Z569 10),(R u10 Z569 10)⟩,Z1753,(R (R (R Z3261 u111 111) u119 119) u128 128),Z5267⟩,⟨⟨(R u51 Z954 51),(R Z7448 u118 118),(R u51 Z954 51),(R u51 Z954 51)⟩,Z2113,Z3522,(R Z6776 u75 75)⟩,⟨⟨(R u96 Z1229 96),Z7594,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 (R u110 Z2389 110) 112),Z3849,(R Z6897 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z6951,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u25 Z1316 25),(R Z7629 u119 119),(R u25 Z1316 25),(R u25 Z1316 25)⟩,(R u113 Z2556 113),Z3880⟩,⟨⟨Z336,Z7094,Z336,Z336⟩,(R u96 Z1546 96),(R Z3046 u115 115),Z4594⟩,⟨⟨Z669,(R Z7355 u75 75),Z669,Z669⟩,(R u116 Z1860 116),Z3352,Z5977⟩,⟨⟨Z1023,(R Z7485 u119 119),Z1023,Z1023⟩,Z2189,Z3635,Z6805⟩⟩,⟨⟨⟨Z160,(R Z6996 u118 118),Z160,Z160⟩,⟨(R u25 Z1375 25),(R Z7760 u118 118),(R u25 Z1375 25),(R u25 Z1375 25)⟩,(R u116 (R Z2677 u115 115) 116),Z4130⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z7145,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,(R u32 Z1582 32),(R (R Z3127 u53 53) u57 57),Z4802⟩,⟨⟨(R (R (R Z772 u75 75) u80 80) u111 111),(R (R (R Z7388 u75 75) u118 118) u119 119),(R (R (R Z772 u75 75) u80 80) u111 111),(R (R (R Z772 u75 75) u80 80) u111 111)⟩,Z1930,Z3432,Z6718⟩,⟨⟨(R u21 Z1105 21),Z7528,(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2295,Z3701,Z6856⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z7030 u118 118),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1440 96),(R Z7811 u118 118),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2840,Z4286⟩,⟨⟨Z522,(R Z7168 u119 119),Z522,Z522⟩,(R u96 Z1648 96),(R Z3182 u46 46),Z5147⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z7409,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,(R u48 Z2035 48),Z3489,(R Z6743 u118 118)⟩,⟨⟨Z1167,(R Z7559 u118 118),Z1167,Z1167⟩,Z2339,Z3811,(R Z6879 u119 119)⟩⟩,⟨⟨⟨Z295,Z7068,Z295,Z295⟩,⟨(R u21 Z1486 21),(R (R Z7844 u118 118) u119 119),(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R (R Z2971 u50 50) u57 57),Z4434⟩,⟨⟨(R (R (R (R Z613 u74 74) u75 75) u80 80) u108 108),(R Z7312 u75 75),(R (R (R (R Z613 u74 74) u75 75) u80 80) u108 108),(R (R (R (R Z613 u74 74) u75 75) u80 80) u108 108)⟩,(R Z1761 u97 97),(R u48 (R u32 Z3283 32) 48),Z5514⟩,⟨⟨Z967,Z7452,Z967,Z967⟩,(R Z2133 u97 97),Z3553,Z6780⟩,⟨⟨(R u96 Z1238 96),(R Z7607 u118 118),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2403 48),Z3860,(R Z6918 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z6956,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1351,Z7741,Z1351,Z1351⟩,(R u51 (R u49 Z2588 49) 51),Z3998⟩,⟨⟨(R Z349 u67 67),(R Z7102 u118 118),(R Z349 u67 67),(R Z349 u67 67)⟩,(R u96 Z1556 96),Z3052,Z4614⟩,⟨⟨(R Z695 u46 46),(R Z7360 u75 75),(R Z695 u46 46),(R Z695 u46 46)⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3378,Z6297⟩,⟨⟨(R u116 Z1030 116),Z7491,(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R Z2214 u35 35),Z3654,(R Z6813 u118 118)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z7009,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨Z1395,(R Z7764 u119 119),Z1395,Z1395⟩,(R (R (R Z2731 u85 85) u118 118) u119 119),Z4154⟩,⟨⟨(R u10 Z471 10),Z7150,(R u10 Z471 10),(R u10 Z471 10)⟩,(R u96 Z1602 96),Z3132,Z4953⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7392 u75 75) u119 119),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1937,Z3445,(R Z6726 u118 118)⟩,⟨⟨(R Z1142 u85 85),(R Z7541 u118 118),(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2314,Z3716,Z6861⟩⟩,⟨⟨⟨Z247,Z7036,Z247,Z247⟩,⟨(R u96 Z1450 96),Z7815,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R (R (R (R Z2890 u104 104) u118 118) u119 119) u128 128),Z4326⟩,⟨⟨Z532,(R Z7293 u75 75),Z532,Z532⟩,Z1712,(R u110 Z3203 110),Z5236⟩,⟨⟨Z933,Z7416,Z933,Z933⟩,(R u48 Z2050 48),Z3496,Z6747⟩,⟨⟨(R (R Z1196 u85 85) u119 119),(R Z7563 u119 119),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,(R u112 (R u110 Z2375 110) 112),Z3823,Z6883⟩⟩,⟨⟨⟨Z299,(R Z7077 u118 118),Z299,Z299⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z7850 u119 119),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,Z2994,Z4454⟩,⟨⟨Z621,(R Z7317 u75 75),Z621,Z621⟩,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z3321,Z5593⟩,⟨⟨Z989,Z7465,Z989,Z989⟩,Z2144,Z3560,(R Z6788 u118 118)⟩,⟨⟨(R u96 Z1245 96),Z7611,(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2411 48),Z3866,(R (R Z6928 u75 75) u119 119)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24252 ok24252)
