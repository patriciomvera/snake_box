import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s31915 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 900803493189935128) (lf 134148204101682) (lf 286731)) (node (lf 11745419407) (lf 8043735266125826129950) (lf 11745419407) (lf 11745419407)) (node (lf 1089990970954113218) (lf 76974471872524) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905775456473) (lf 9224110704167666089996) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 113811198713999) (lf 1135017065582231587) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825639449) (lf 9150485876150976970798) (lf 3825639449) (lf 3825639449)) (node (lf 1126021967399051474) (lf 1125988427864424474) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3252619) (lf 9076545759876487626766) (lf 3252619) (lf 3252619))) (node (node (lf 119859250954395) (lf 9150485859658302554128) (lf 119859250954395) (lf 119859250954395)) (node (lf 17114325175) (lf 8043708259921224646714) (lf 17114325175) (lf 17114325175)) (node (lf 1892581) (lf 127554154233960) (lf 1892581) (lf 1892581)) (node (lf 3424553) (lf 108858899480598) (lf 3424553) (lf 3424553))) (node (node (lf 1368103) (lf 6862945485923151052828) (lf 1368103) (lf 1368103)) (node (lf 1044953874766045382) (lf 9372081013107238862932) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1153054011328954544) (lf 891803990382395400) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3309923) (lf 8560036937906308562980) (lf 3309923) (lf 3309923)))) (node (node (node (lf 40134926082057) (lf 819741997224189982) (lf 1108019656671527020) (lf 40134926082057)) (node (lf 16174686383) (lf 7600878305864728363048) (lf 16174686383) (lf 16174686383)) (node (lf 65426781003847) (lf 141296774037518) (lf 65426781003847) (lf 65426781003847)) (node (lf 1702429936633724986) (lf 891789699281633292) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 936845490254913678) (lf 1080980466318344227) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 33539064487963) (lf 9372062977818008420398) (lf 33539064487963) (lf 33539064487963)) (node (lf 16980353243) (lf 1157560355171254308) (lf 16980353243) (lf 16980353243)) (node (lf 3178765) (lf 9002956941965119864846) (lf 3178765) (lf 3178765))) (node (node (lf 1302559) (lf 8043483061248158040088) (lf 1302559) (lf 1302559)) (node (lf 2105533) (lf 9371864833728054919240) (lf 2105533) (lf 2105533)) (node (lf 15503777959) (lf 693631310173929480) (lf 15503777959) (lf 15503777959)) (node (lf 3391803) (lf 6125057707475405668378) (lf 3391803) (lf 3391803))) (node (node (lf 1035923583082487942) (lf 7896044218846057807900) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 630797) (lf 88520082333708) (lf 630797) (lf 630797)) (node (lf 139104664576213) (lf 1044950569250865160) (lf 139104664576213) (lf 139104664576213)) (node (lf 3309935) (lf 945846088949710884) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9887797121270329483274) (lf 963862685005709347) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11363716799950966136882) (lf 9298077839840896450600) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1108007568553951430) (lf 108862456250390) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 114852675792889672658288700) (lf 891790796242731022) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 47830836387863) (lf 7895891089861657165840) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094074925) (lf 8855337975369133785142) (lf 4094074925) (lf 4094074925)) (node (lf 14967070935) (lf 1157560355305472038) (lf 14967070935) (lf 14967070935)) (node (lf 3293463) (lf 945840589646282774) (lf 3293463) (lf 3293463))) (node (node (lf 999903581619609742) (lf 7379481339386699038744) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1630279) (lf 7896161338824648720460) (lf 1630279) (lf 1630279)) (node (lf 132506789159081) (lf 945833992576417800) (lf 132506789159081) (lf 132506789159081)) (node (lf 3211591) (lf 9224119719063502241818) (lf 3211591) (lf 3211591))) (node (node (lf 128104984289447) (lf 9372080982320913285148) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912858267791) (lf 90170758299656) (lf 114912858267791) (lf 114912858267791)) (node (lf 69827109511255) (lf 8559928838321111941132) (lf 69827109511255) (lf 69827109511255)) (node (lf 3506553) (lf 7748524314949199642662) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1171471) (lf 963877534721294388) (lf 1171471) (lf 1171471)) (node (lf 65424633258007) (lf 7822338316140471222316) (lf 65424633258007) (lf 65424633258007)) (node (lf 16711885001) (lf 747686059164614682) (lf 16711885001) (lf 16711885001)) (node (lf 1153061709118423230) (lf 9224065669270903930894) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 17044376608779) (lf 7527028265980833103888) (lf 17044376608779) (lf 17044376608779)) (node (lf 1564735) (lf 9298122883533751631926) (lf 1564735) (lf 1564735)) (node (lf 1827037) (lf 1157540566243360838) (lf 1827037) (lf 1827037)) (node (lf 3359007) (lf 891803990382395414) (lf 3359007) (lf 3359007))) (node (node (lf 1315075283132653602) (lf 9372062965723380514840) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 8486430125394151096454) (lf 9372081008709192351820) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523751503) (lf 738675003700232200) (lf 8523751503) (lf 8523751503)) (node (lf 3293523) (lf 9002956948562189631514) (lf 3293523) (lf 3293523))) (node (node (lf 59927477723173) (lf 8043600158137004769310) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027448465) (lf 88520081457164) (lf 14027448465) (lf 14027448465)) (node (lf 140204310323383) (lf 6125012663782550487052) (lf 140204310323383) (lf 140204310323383)) (node (lf 684626310546522128) (lf 1125991174495895590) (lf 684626310546522128) (lf 684626310546522128))))) (node (node (node (node (lf 1597575) (lf 1080947480969109528) (lf 9002956972751445442630) (lf 1597575)) (node (lf 1450033) (lf 9150566932148176764958) (lf 1450033) (lf 1450033)) (node (lf 12544308438262711230546) (lf 1107974028415385612) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9445854497302812360888) (lf 8560036924712169029644) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 927828394321764486) (lf 981896874993221667) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8120639513) (lf 9150503890549486485550) (lf 8120639513) (lf 8120639513)) (node (lf 6241869909) (lf 90170758414372) (lf 6241869909) (lf 6241869909)) (node (lf 3318163) (lf 1044913185855258638) (lf 3318163) (lf 3318163))) (node (node (lf 51129237069837) (lf 9371864802941729341456) (lf 51129237069837) (lf 51129237069837)) (node (lf 516153) (lf 8043744288718243676218) (lf 516153) (lf 516153)) (node (lf 1892547) (lf 1126027460996972648) (lf 1892547) (lf 1892547)) (node (lf 3506477) (lf 115455969345558) (lf 3506477) (lf 3506477))) (node (node (lf 1324087979945549858) (lf 7527046286976412385308) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 6107537419) (lf 9298239994716249522262) (lf 6107537419) (lf 6107537419)) (node (lf 16846348531) (lf 1098969576328445960) (lf 16846348531) (lf 16846348531)) (node (lf 3309929) (lf 9224119724561060380708) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1006739467) (lf 963857187447529502) (lf 1006739467) (lf 1006739467)) (node (lf 11879653521) (lf 9371765736944066543656) (lf 11879653521) (lf 11879653521)) (node (lf 103367511432038939215052822) (lf 88520216379406) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1144052860663513274) (lf 945832894810177548) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 14295441541) (lf 1144031961552699427) (lf 14295441541) (lf 14295441541)) (node (lf 11585104751533025091610) (lf 8043618184630142189620) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14832803997) (lf 141298384650278) (lf 14832803997) (lf 14832803997)) (node (lf 3162383) (lf 9076842997451894620174) (lf 3162383) (lf 3162383))) (node (node (lf 34636696870927) (lf 6862900447727854010392) (lf 34636696870927) (lf 34636696870927)) (node (lf 1450145) (lf 9371873840927309676616) (lf 1450145) (lf 1450145)) (node (lf 66528037642281) (lf 945832893064773640) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440961) (lf 8560027925209495666714) (lf 3440961) (lf 3440961))) (node (node (lf 26940786663461) (lf 9297996768450533867548) (lf 26940786663461) (lf 26940786663461)) (node (lf 14765654221) (lf 141302814277665) (lf 14765654221) (lf 14765654221)) (node (lf 136905641205973) (lf 127550597431304) (lf 136905641205973) (lf 136905641205973)) (node (lf 3482023) (lf 9076843009546522525732) (lf 3482023) (lf 3482023)))) (node (node (node (lf 95118293082253) (lf 927836086473162787) (lf 95118293082253) (lf 95118293082253)) (node (lf 16443187381) (lf 9150512894450206359592) (lf 16443187381) (lf 16443187381)) (node (lf 8120901717) (lf 127554154201110) (lf 8120901717) (lf 8120901717)) (node (lf 1153060609204125884) (lf 1098956382188781582) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1252047977422454807) (lf 6862891436130552741904) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8389107757) (lf 7896125297933001785398) (lf 8389107757) (lf 8389107757)) (node (lf 14967038159) (lf 108862456250418) (lf 14967038159) (lf 14967038159)) (node (lf 3473689) (lf 1107970178647539734) (lf 3473689) (lf 3473689))) (node (node (lf 270361) (lf 7896026202248525037592) (lf 270361) (lf 270361)) (node (lf 179226167279687) (lf 9371900864724097204300) (lf 179226167279687) (lf 179226167279687)) (node (lf 8855486620552901755048) (lf 1107963581577674760) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3342663) (lf 84669643505690) (lf 3342663) (lf 3342663))) (node (node (lf 828759099802173604) (lf 8043537107742221467678) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 114363102445710) (lf 141300532297736) (lf 114363102445710) (lf 114363102445710)) (node (lf 1684415537923154006) (lf 9224011624975863758860) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 3244411) (lf 9076689888258703278118) (lf 3244411) (lf 3244411)))) (node (node (node (lf 25840603766799) (lf 963877534855512118) (lf 25840603766799) (lf 25840603766799)) (node (lf 135802102669479) (lf 9371864818334892130348) (lf 135802102669479) (lf 135802102669479)) (node (lf 6376087635) (lf 891801247240732698) (lf 6376087635) (lf 6376087635)) (node (lf 1056893) (lf 7748371179367729233934) (lf 1056893) (lf 1056893))) (node (node (lf 50029725442059) (lf 7379508356586416799760) (lf 50029725442059) (lf 50029725442059)) (node (lf 8523341883) (lf 9298239977124063477814) (lf 8523341883) (lf 8523341883)) (node (lf 1826977) (lf 1098987171535028294) (lf 1826977) (lf 1826977)) (node (lf 3178789) (lf 1098969576328445974) (lf 3178789) (lf 3178789))) (node (node (lf 95119098552453) (lf 6715326497336932417564) (lf 95119098552453) (lf 95119098552453)) (node (lf 5973286983) (lf 9298122896727891165262) (lf 5973286983) (lf 5973286983)) (node (lf 201219084517454) (lf 945840589646282760) (lf 201219084517454) (lf 201219084517454)) (node (lf 3318163) (lf 9003056027753991962650) (lf 3318163) (lf 3318163))) (node (node (lf 11879686309) (lf 9150422816960100646942) (lf 11879686309) (lf 11879686309)) (node (lf 16174948553) (lf 738678858970333196) (lf 16174948553) (lf 16174948553)) (node (lf 9372063017957968232630) (lf 693631315676971020) (lf 9372063017957968232630) (lf 9372063017957968232630)) (node (lf 774698303698001936) (lf 945864778902454322) (lf 774698303698001936) (lf 774698303698001936))))) (node (node (node (node (lf 1351813) (lf 878288799225069596) (lf 1098987168515063878) (lf 1351813)) (node (lf 3288702993) (lf 9372026940224896368670) (lf 3288702993) (lf 3288702993)) (node (lf 16443416787) (lf 141296773808142) (lf 16443416787) (lf 16443416787)) (node (lf 2056315) (lf 9224119711366920847372) (lf 2056315) (lf 2056315))) (node (node (lf 1187857) (lf 1144026463994478627) (lf 1187857) (lf 1187857)) (node (lf 16711622839) (lf 9150512897748741242926) (lf 16711622839) (lf 16711622839)) (node (lf 6241820749) (lf 1157533966891794468) (lf 6241820749) (lf 6241820749)) (node (lf 3449251) (lf 1125977980355887118) (lf 3449251) (lf 3449251))) (node (node (lf 10478164998020239958028) (lf 9298275985030361579536) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1564861) (lf 9150566947541339553850) (lf 1564861) (lf 1564861)) (node (lf 15638241445) (lf 141303753916524) (lf 15638241445) (lf 15638241445)) (node (lf 3277107) (lf 1099005860212703254) (lf 3277107) (lf 3277107))) (node (node (lf 127005338443943) (lf 8043591149838238384156) (lf 127005338443943) (lf 127005338443943)) (node (lf 181424653697034) (lf 9150666044325327929434) (lf 181424653697034) (lf 181424653697034)) (node (lf 2007157) (lf 127550328553480) (lf 2007157) (lf 2007157)) (node (lf 3244397) (lf 90167201644580) (lf 3244397) (lf 3244397)))) (node (node (node (lf 122891) (lf 1116979577059827742) (lf 122891) (lf 122891)) (node (lf 11289668611578937106466) (lf 9150422822457658785832) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 135804653068499) (lf 1157562552718147598) (lf 135804653068499) (lf 135804653068499)) (node (lf 2072701) (lf 9076842996352382992396) (lf 2072701) (lf 2072701))) (node (node (lf 14295670941) (lf 1135039055815114787) (lf 14295670941) (lf 14295670941)) (node (lf 16845889723) (lf 9298239976024551850036) (lf 16845889723) (lf 16845889723)) (node (lf 1826911) (lf 1157540564095877158) (lf 1826911) (lf 1826911)) (node (lf 3408145) (lf 1125977980356362254) (lf 3408145) (lf 3408145))) (node (node (lf 52228882882575) (lf 7895918115857467949080) (lf 52228882882575) (lf 52228882882575)) (node (lf 1630403) (lf 9298239987019668127816) (lf 1630403) (lf 1630403)) (node (lf 1621361844068098088) (lf 1107962482066030600) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3547567) (lf 9224110711864247484442) (lf 3547567) (lf 3547567))) (node (node (lf 57727112241161) (lf 8855355975473992138780) (lf 57727112241161) (lf 57727112241161)) (node (lf 14765629580) (lf 141304022384673) (lf 14765629580) (lf 14765629580)) (node (lf 134705544077493) (lf 1126035154961088520) (lf 134705544077493) (lf 134705544077493)) (node (lf 3211639) (lf 9224480012531250675748) (lf 3211639) (lf 3211639)))) (node (node (node (lf 112711552835717) (lf 918829986595848227) (lf 112711552835717) (lf 112711552835717)) (node (lf 1098981675520925860) (lf 9298239969427482083368) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8120901657) (lf 134151224066070) (lf 8120901657) (lf 8120901657)) (node (lf 8523833407) (lf 6125012664882062114830) (lf 8523833407) (lf 8523833407))) (node (node (lf 31337759301641) (lf 6346391609265000529936) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685107357) (lf 8043708257722201391158) (lf 12685107357) (lf 12685107357)) (node (lf 14966972575) (lf 127554154201138) (lf 14966972575) (lf 14966972575)) (node (lf 3244315) (lf 891802890870751254) (lf 3244315) (lf 3244315))) (node (node (lf 1319065) (lf 8043618169236979400728) (lf 1319065) (lf 1319065)) (node (lf 113812943986823) (lf 8855419052257054507084) (lf 113812943986823) (lf 113812943986823)) (node (lf 68727060930637) (lf 91262015422472) (lf 68727060930637) (lf 68727060930637)) (node (lf 3244363) (lf 7748524308352129875994) (lf 3244363) (lf 3244363))) (node (node (lf 1044936280432255142) (lf 7379481342685233922078) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 5436465225) (lf 141302814277640) (lf 5436465225) (lf 5436465225)) (node (lf 140204444672243) (lf 76969169567756) (lf 140204444672243) (lf 140204444672243)) (node (lf 3506557) (lf 9002956955159259398182) (lf 3506557) (lf 3506557)))) (node (node (node (lf 9961593097067841052682) (lf 1144021519950659638) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 135252682408119) (lf 9298140892434703007788) (lf 135252682408119) (lf 135252682408119)) (node (lf 67626072694811) (lf 1044923634571608090) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105597) (lf 9076536752677232869390) (lf 2105597) (lf 2105597))) (node (node (lf 10404369013426501148682) (lf 7896026197850478526480) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8523341871) (lf 9372080996614564446262) (lf 8523341871) (lf 8523341871)) (node (lf 1810593) (lf 1126008769299300422) (lf 1810593) (lf 1810593)) (node (lf 3309861) (lf 115454224252950) (lf 3309861) (lf 3309861))) (node (node (lf 125905424130181) (lf 7822131141761518780444) (lf 125905424130181) (lf 125905424130181)) (node (lf 7047028745) (lf 9150666037728258162766) (lf 7047028745) (lf 7047028745)) (node (lf 1974385) (lf 1107970178647539720) (lf 1974385) (lf 1974385)) (node (lf 3473761) (lf 1107970178648211482) (lf 3473761) (lf 3473761))) (node (node (lf 12684992653) (lf 8043681222930297585694) (lf 12684992653) (lf 12684992653)) (node (lf 185823237144659) (lf 141296639819788) (lf 185823237144659) (lf 185823237144659)) (node (lf 2039929) (lf 6125057699778824273932) (lf 2039929) (lf 2039929)) (node (lf 918813493921341456) (lf 1107994367903711282) (lf 918813493921341456) (lf 918813493921341456))))) (node (node (node (node (lf 108862792384647) (lf 918820090991108124) (lf 9003056058540317540434) (lf 108862792384647)) (node (lf 7583703057) (lf 8855220874082240544808) (lf 7583703057) (lf 7583703057)) (node (lf 1761367) (lf 1157515273717448718) (lf 1761367) (lf 1761367)) (node (lf 69827243499579) (lf 76973062111244) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 82209907429036952849055752) (lf 981897981551394894) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416524441) (lf 9150548926545760272430) (lf 12416524441) (lf 12416524441)) (node (lf 6241755165) (lf 1157552658589745188) (lf 6241755165) (lf 6241755165)) (node (lf 3178761) (lf 9002902898769591320590) (lf 3178761) (lf 3178761))) (node (node (lf 103914386186381) (lf 6862891440528599253016) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105535) (lf 9372080998813587701818) (lf 2105535) (lf 2105535)) (node (lf 15638257863) (lf 1157562559563251828) (lf 15638257863) (lf 15638257863)) (node (lf 3391797) (lf 135247849947158) (lf 3391797) (lf 3391797))) (node (node (lf 100617059360903) (lf 8043600157037493141532) (lf 100617059360903) (lf 100617059360903)) (node (lf 663629) (lf 9298276037806919712880) (lf 663629) (lf 663629)) (node (lf 68727329169461) (lf 137447141163016) (lf 68727329169461) (lf 68727329169461)) (node (lf 3211631) (lf 7748524313849688014884) (lf 3211631) (lf 3211631)))) (node (node (node (lf 24740957921293) (lf 837761893560287267) (lf 24740957921293) (lf 24740957921293)) (node (lf 1482805) (lf 8855337967672552390696) (lf 1482805) (lf 1482805)) (node (lf 999917878962176198) (lf 91270269943830) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 68727329366109) (lf 693632409685639182) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 116560313417880) (lf 1144052852273938467) (lf 116560313417880) (lf 116560313417880)) (node (lf 4094124085) (lf 8043618185729653817398) (lf 4094124085) (lf 4094124085)) (node (lf 8523604055) (lf 141298385125414) (lf 8523604055) (lf 8523604055)) (node (lf 3522833) (lf 738675003700232214) (lf 3522833) (lf 3522833))) (node (node (lf 86441664369572614550765582) (lf 7527028270378879615000) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 178126521466952) (lf 7822347340931912024140) (lf 178126521466952) (lf 178126521466952)) (node (lf 136904835899593) (lf 738668406630367240) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260741) (lf 8560036932408750424090) (lf 3260741) (lf 3260741))) (node (node (lf 89464347826477860678565896) (lf 9150566931048665137180) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 647239) (lf 141296773742600) (lf 647239) (lf 647239)) (node (lf 9150688575524852891828) (lf 6124958620587021942796) (lf 9150688575524852891828) (lf 9150688575524852891828)) (node (lf 3375481) (lf 91266713272358) (lf 3375481) (lf 3375481)))) (node (node (node (lf 918828891648401540) (lf 1116988373152940067) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34638307680295) (lf 7527082324569524437036) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564384921) (lf 137449758998550) (lf 14564384921) (lf 14564384921)) (node (lf 140204578889919) (lf 8559982882616152113166) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 10330573028833030774792) (lf 7895918111459421437968) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16980091061) (lf 9371873831031705026614) (lf 16980091061) (lf 16980091061)) (node (lf 761937) (lf 141303619682354) (lf 761937) (lf 761937)) (node (lf 3391773) (lf 1098968476816801814) (lf 3391773) (lf 3391773))) (node (node (lf 417827) (lf 9298077831044803428376) (lf 417827) (lf 417827)) (node (lf 118211393151111) (lf 9298239989218691383372) (lf 118211393151111) (lf 118211393151111)) (node (lf 1639378441600868428) (lf 127550328324104) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3162451) (lf 9076689881661633511450) (lf 3162451) (lf 3162451))) (node (node (lf 1425580) (lf 7896017198347805163550) (lf 1425580) (lf 1425580)) (node (lf 7583965201) (lf 141303753916424) (lf 7583965201) (lf 7583965201)) (node (lf 136905775308983) (lf 76973061881868) (lf 136905775308983) (lf 136905775308983)) (node (lf 3506559) (lf 9003056034351061729318) (lf 3506559) (lf 3506559)))) (node (node (node (lf 96216999387271) (lf 981891933633462330) (lf 96216999387271) (lf 96216999387271)) (node (lf 1515577) (lf 9150404811357684154414) (lf 1515577) (lf 1515577)) (node (lf 138003542139035) (lf 1098966830100152346) (lf 138003542139035) (lf 138003542139035)) (node (lf 3187075) (lf 7748380186566983991310) (lf 3187075) (lf 3187075))) (node (node (lf 120409073901723) (lf 7527109330774125920272) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325087) (lf 8855355991966666555450) (lf 12819325087) (lf 12819325087)) (node (lf 2105553) (lf 1157559258746617938) (lf 2105553) (lf 2105553)) (node (lf 3227943) (lf 135247849472022) (lf 3227943) (lf 3227943))) (node (node (lf 1026919682631073957) (lf 9150296715071022415900) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1044953874766045382) (lf 9372081009808703979598) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7584161841) (lf 945846087204503560) (lf 7584161841) (lf 7584161841)) (node (lf 3162467) (lf 9224480007033692536858) (lf 3162467) (lf 3162467))) (node (node (lf 3154436111) (lf 9298077834343338311710) (lf 3154436111) (lf 3154436111)) (node (lf 8929206034056162730178) (lf 1044923633632083980) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 113643749955258445950812216) (lf 8560027917512914272268) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 1116971880478433296) (lf 1126015363751493682) (lf 1116971880478433296) (lf 1116971880478433296)))))) (node (node (node (node (node (lf 17314365450) (lf 918817891967852568) (lf 1108019656671526962) (lf 17314365450)) (node (lf 12819226767) (lf 8043744273325080887326) (lf 12819226767) (lf 12819226767)) (node (lf 1744981) (lf 141296640294924) (lf 1744981) (lf 1744981)) (node (lf 136905775456441) (lf 747674507313201164) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 96217938911367) (lf 1144024264971190307) (lf 96217938911367) (lf 96217938911367)) (node (lf 8120639541) (lf 7600977388355065577518) (lf 8120639541) (lf 8120639541)) (node (lf 999920078253867162) (lf 1157562553523453978) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260675) (lf 9224119712466432475150) (lf 3260675) (lf 3260675))) (node (node (lf 119859250970779) (lf 7896125277042280857616) (lf 119859250970779) (lf 119859250970779)) (node (lf 12819226783) (lf 9298086856935755857978) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 141302814310504) (lf 1990885) (lf 1990885)) (node (lf 3457321) (lf 1098987168514752534) (lf 3457321) (lf 3457321))) (node (node (lf 10846928735012546469922) (lf 7379454319987958022172) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 127557846040777) (lf 9298140915524447191126) (lf 127557846040777) (lf 127557846040777)) (node (lf 16577896691) (lf 945847186716147720) (lf 16577896691) (lf 16577896691)) (node (lf 3342691) (lf 747687705345048612) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1188972293469110281) (lf 837756396002107422) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 11879686313) (lf 7896026211044618059816) (lf 11879686313) (lf 11879686313)) (node (lf 47834326425623) (lf 1157533965415399438) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204578660539) (lf 9002902897670079692812) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 936845490254913676) (lf 1080981565829988387) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 67623924949019) (lf 9372080992216517935150) (lf 67623924949019) (lf 67623924949019)) (node (lf 14832853149) (lf 1125990077601628196) (lf 14832853149) (lf 14832853149)) (node (lf 3244301) (lf 9076743918260092289038) (lf 3244301) (lf 3244301))) (node (node (lf 17044242358287) (lf 6198817661073102192664) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515697) (lf 7896134315027861192776) (lf 1515697) (lf 1515697)) (node (lf 1108013067185733798) (lf 747674506507681800) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3506491) (lf 738675004639838234) (lf 3506491) (lf 3506491))) (node (node (lf 1035927981128999046) (lf 8043618171436002656284) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7315628109) (lf 10805583894) (lf 7315628109) (lf 7315628109)) (node (lf 134706483601589) (lf 115455969345544) (lf 134706483601589) (lf 134706483601589)) (node (lf 3408241) (lf 9076743930354720194596) (lf 3408241) (lf 3408241)))) (node (node (node (lf 9887797121271134789642) (lf 1080956277062172707) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 11363716799950966136868) (lf 9371864816135868874792) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5973401673) (lf 141300532297750) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792889672121417788) (lf 945833992576483342) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 47832447000599) (lf 9371630615761105649680) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094074909) (lf 9150485880549023481910) (lf 4094074909) (lf 4094074909)) (node (lf 14967070927) (lf 1125991177113255974) (lf 14967070927) (lf 14967070927)) (node (lf 3326231) (lf 1044919782924828694) (lf 3326231) (lf 3326231))) (node (node (lf 1318945) (lf 6715425574329711493144) (lf 1318945) (lf 1318945)) (node (lf 47834058006599) (lf 8043735291414593568844) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835670185) (lf 1044913185854963720) (lf 136904835670185) (lf 136904835670185)) (node (lf 3227975) (lf 891797393312727066) (lf 3227975) (lf 3227975))) (node (node (lf 128105521160359) (lf 6715371534432717832222) (lf 128105521160359) (lf 128105521160359)) (node (lf 122609439662223) (lf 91270269943816) (lf 122609439662223) (lf 122609439662223)) (node (lf 69827109511223) (lf 639588120148426764) (lf 69827109511223) (lf 69827109511223)) (node (lf 3539321) (lf 8560181054193896308774) (lf 3539321) (lf 3539321)))) (node (node (node (lf 17043571204107) (lf 918834384642424867) (lf 17043571204107) (lf 17043571204107)) (node (lf 34638307581975) (lf 8043699245025388494892) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711884953) (lf 1157516374034399258) (lf 16711884953) (lf 16711884953)) (node (lf 1153061708849987774) (lf 6125057700878335901710) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 32437673631771) (lf 7895963147455695224848) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341815) (lf 9371909859828724056118) (lf 4228341815) (lf 4228341815)) (node (lf 1827033) (lf 1044943976006484038) (lf 1827033) (lf 1827033)) (node (lf 3408159) (lf 945847186716147734) (lf 3408159) (lf 3408159))) (node (node (lf 1315079681179164706) (lf 9372080980121890029592) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 8486466154191170060422) (lf 8043744299713359953998) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523751471) (lf 747682203089190920) (lf 8523751471) (lf 8523751471)) (node (lf 3342675) (lf 9076743924857162055706) (lf 3342675) (lf 3342675))) (node (node (lf 59926403915789) (lf 9150404802561591132190) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027432137) (lf 141296639590412) (lf 14027432137) (lf 14027432137)) (node (lf 140204310192311) (lf 693631311784656908) (lf 140204310192311) (lf 140204310192311)) (node (lf 702640709056036880) (lf 9076897053841562697766) (lf 702640709056036880) (lf 702640709056036880))))) (node (node (node (node (lf 13020217476) (lf 1116976278524944408) (lf 9076743949046417866822) (lf 13020217476)) (node (lf 3288719405) (lf 9298140884738121613342) (lf 3288719405) (lf 3288719405)) (node (lf 14564368595) (lf 1157560353560641548) (lf 14564368595) (lf 14564368595)) (node (lf 9445854497302812229816) (lf 747674511205515276) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 927837190414786694) (lf 1080976068271767587) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12416639157) (lf 9298077843139431333934) (lf 12416639157) (lf 12416639157)) (node (lf 6241869901) (lf 90168610930724) (lf 6241869901) (lf 6241869901)) (node (lf 3326211) (lf 78072573739022) (lf 3326211) (lf 3326211))) (node (node (lf 10478020867438799962124) (lf 9371927853336512643088) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 516145) (lf 9298122885732774887482) (lf 516145) (lf 516145)) (node (lf 1990851) (lf 1157562558757945448) (lf 1990851) (lf 1990851)) (node (lf 3162419) (lf 1108000964973576214) (lf 3162419) (lf 3162419))) (node (node (lf 1324087980348203042) (lf 8043555121041219354652) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 6107553803) (lf 9372026971011221946454) (lf 6107553803) (lf 6107553803)) (node (lf 16577880275) (lf 1107976775717404680) (lf 16577880275) (lf 16577880275)) (node (lf 3342697) (lf 891802890870865956) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1812045835) (lf 981871586225446942) (lf 1812045835) (lf 1812045835)) (node (lf 16174686377) (lf 7379535391378320605224) (lf 16174686377) (lf 16174686377)) (node (lf 119311441748167) (lf 141296774512654) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144052860663316666) (lf 9002956940865608237068) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 14295670937) (lf 1080983764853276707) (lf 14295670937) (lf 14295670937)) (node (lf 12685107355) (lf 8855355988668131672116) (lf 12685107355) (lf 12685107355)) (node (lf 16980353229) (lf 891803996489564198) (lf 16980353229) (lf 16980353229)) (node (lf 3211535) (lf 9224416950041839468558) (lf 3211535) (lf 3211535))) (node (node (lf 52228882915343) (lf 7379409281792660979736) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105521) (lf 8855401035659521736776) (lf 2105521) (lf 2105521)) (node (lf 62129453998121) (lf 1044912086343319560) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473729) (lf 738675008532152346) (lf 3473729) (lf 3473729))) (node (node (lf 31338833174565) (lf 9371783744745506291740) (lf 31338833174565) (lf 31338833174565)) (node (lf 120960239378572) (lf 17247862817) (lf 120960239378572) (lf 120960239378572)) (node (lf 136905641074869) (lf 1108013059601661960) (lf 136905641074869) (lf 136905641074869)) (node (lf 3178869) (lf 9224416962136467374116) (lf 3178869) (lf 3178869)))) (node (node (node (lf 112710479126669) (lf 963864884028997667) (lf 112710479126669) (lf 112710479126669)) (node (lf 12685058213) (lf 9371873823335123632168) (lf 12685058213) (lf 12685058213)) (node (lf 5973385241) (lf 141302814277654) (lf 5973385241) (lf 5973385241)) (node (lf 2089087) (lf 1107963581577740302) (lf 2089087) (lf 2089087))) (node (node (lf 1252047979033067543) (lf 7379400270195359711248) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8389107741) (lf 9150503894947532996662) (lf 8389107741) (lf 8389107741)) (node (lf 17114587351) (lf 108860308766770) (lf 17114587351) (lf 17114587351)) (node (lf 3490073) (lf 1125984577425457174) (lf 3490073) (lf 3490073))) (node (node (lf 270353) (lf 8043600154838469885976) (lf 270353) (lf 270353)) (node (lf 179226167328839) (lf 8855401037858544992332) (lf 179226167328839) (lf 179226167328839)) (node (lf 9150634525732254580904) (lf 1125977980355592200) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3457353) (lf 1098962979258777626) (lf 3457353) (lf 3457353))) (node (node (lf 8560118009301034123428) (lf 6862963501421172195358) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 122059751022734) (lf 115459526115336) (lf 122059751022734) (lf 122059751022734)) (node (lf 1684415537923153974) (lf 693631310174011404) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 3277179) (lf 9224263840848648126502) (lf 3277179) (lf 3277179)))) (node (node (node (lf 43432789811215) (lf 1080963973643681827) (lf 43432789811215) (lf 43432789811215)) (node (lf 135802505322663) (lf 7896134299634698403884) (lf 135802505322663) (lf 135802505322663)) (node (lf 67626341195859) (lf 1157533966220705818) (lf 67626341195859) (lf 67626341195859)) (node (lf 1056889) (lf 8560027918612425900046) (lf 1056889) (lf 1056889))) (node (node (lf 50031738724379) (lf 7527082309176361648144) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309039) (lf 9372026953419035902006) (lf 4228309039) (lf 4228309039)) (node (lf 1810649) (lf 1157559257941311558) (lf 1810649) (lf 1810649)) (node (lf 3195173) (lf 1107976775717404694) (lf 3195173) (lf 3195173))) (node (node (lf 125905692598437) (lf 6862900449926877265948) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047028807) (lf 9371909873022863589454) (lf 7047028807) (lf 7047028807)) (node (lf 201219084517422) (lf 1044919782924828680) (lf 201219084517422) (lf 201219084517422)) (node (lf 3375457) (lf 9076843004048964386842) (lf 3375457) (lf 3375457))) (node (node (lf 11879686285) (lf 9297996769550045495326) (lf 11879686285) (lf 11879686285)) (node (lf 16174948497) (lf 1157515273583230988) (lf 16174948497) (lf 16174948497)) (node (lf 9150697582724241866934) (lf 9002704739286475030540) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 783705503086960656) (lf 1044943972181000242) (lf 783705503086960656) (lf 783705503086960656))))) (node (node (node (node (lf 11208351879) (lf 774704900767768604) (lf 1107994367904022598) (lf 11208351879)) (node (lf 7583703085) (lf 9372080983420424912926) (lf 7583703085) (lf 7583703085)) (node (lf 16443449557) (lf 725164211931660302) (lf 16443449557) (lf 16443449557)) (node (lf 69827377979483) (lf 891789696731332620) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 9346855575561) (lf 1144026468625399884) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622761) (lf 9298086850338686091310) (lf 12416622761) (lf 12416622761)) (node (lf 8389369941) (lf 945846092506480676) (lf 8389369941) (lf 8389369941)) (node (lf 3482023) (lf 7748524301755060109326) (lf 3482023) (lf 3482023))) (node (node (lf 10537361549) (lf 9372080975723843518480) (lf 10537361549) (lf 10537361549)) (node (lf 1564857) (lf 9298140900131284402234) (lf 1564857) (lf 1564857)) (node (lf 16443547813) (lf 137449758998636) (lf 16443547813) (lf 16443547813)) (node (lf 3309875) (lf 1108013059601661974) (lf 3309875) (lf 3309875))) (node (node (lf 100616656707719) (lf 6863008536317934354460) (lf 100616656707719) (lf 100616656707719)) (node (lf 181425459003402) (lf 9298239996915272777818) (lf 181425459003402) (lf 181425459003402)) (node (lf 68727597867093) (lf 7248166920) (lf 68727597867093) (lf 68727597867093)) (node (lf 3309933) (lf 1098968476816916516) (lf 3309933) (lf 3309933)))) (node (node (node (lf 221195) (lf 1134993975837745182) (lf 221195) (lf 221195)) (node (lf 1378131176279400482) (lf 7527172394363048755240) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 135804116164807) (lf 88521021014038) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732084845) (lf 1098955282677858316) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14295670917) (lf 1144046255204073507) (lf 14295670917) (lf 14295670917)) (node (lf 16845856923) (lf 9372026952319524274228) (lf 16845856923) (lf 16845856923)) (node (lf 6376087639) (lf 1044926383820439590) (lf 6376087639) (lf 6376087639)) (node (lf 3440913) (lf 9076897040647423164430) (lf 3440913) (lf 3440913))) (node (node (lf 52231030431767) (lf 8043492068447412797464) (lf 52231030431767) (lf 52231030431767)) (node (lf 1728707) (lf 9372026963314640552008) (lf 1728707) (lf 1728707)) (node (lf 1621357445551554600) (lf 1125976880843948040) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3178821) (lf 747682203894595610) (lf 3178821) (lf 3178821))) (node (node (lf 57727112224777) (lf 9298077833243826683932) (lf 57727112224777) (lf 57727112224777)) (node (lf 120960239378572) (lf 88520081375240) (lf 120960239378572) (lf 120960239378572)) (node (lf 9298276040563618513108) (lf 639588114377064460) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3252619) (lf 891803990382493734) (lf 3252619) (lf 3252619)))) (node (node (node (lf 112711552966797) (lf 927837185984806947) (lf 112711552966797) (lf 112711552966797)) (node (lf 1499191) (lf 9372026945722454507560) (lf 1499191) (lf 1499191)) (node (lf 14564384981) (lf 141303619682326) (lf 14564384981) (lf 14564384981)) (node (lf 8523800671) (lf 693632411296284686) (lf 8523800671) (lf 8523800671))) (node (node (lf 48929945346057) (lf 6715326490739862650896) (lf 48929945346057) (lf 48929945346057)) (node (lf 16980091067) (lf 8855364996966898057270) (lf 16980091067) (lf 16980091067)) (node (lf 17114587295) (lf 141302814277682) (lf 17114587295) (lf 17114587295)) (node (lf 3277083) (lf 945846087204503574) (lf 3277083) (lf 3277083))) (node (node (lf 1319057) (lf 7896107267041817853976) (lf 1319057) (lf 1319057)) (node (lf 127008023060679) (lf 9298140910026889052236) (lf 127008023060679) (lf 127008023060679)) (node (lf 68727060930605) (lf 3355623432) (lf 68727060930605) (lf 68727060930605)) (node (lf 3260747) (lf 8560181047596826542106) (lf 3260747) (lf 3260747))) (node (node (lf 1044936280432255140) (lf 7600842271570151194654) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 7583965261) (lf 10805411848) (lf 7583965261) (lf 7583965261)) (node (lf 136905775538391) (lf 891789696731103244) (lf 136905775538391) (lf 136905775538391)) (node (lf 3539325) (lf 9076743931454231822374) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9961593105863934074890) (lf 927843783054671907) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 135252279746726) (lf 9372026947921477763116) (lf 135252279746726) (lf 135252279746726)) (node (lf 8255135771) (lf 1157552657918656538) (lf 8255135771) (lf 8255135771)) (node (lf 2105593) (lf 9224110705267177717774) (lf 2105593) (lf 2105593))) (node (node (lf 102815008792731) (lf 9150404794865009737744) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341855) (lf 8043681238323460374586) (lf 8523341855) (lf 8523341855)) (node (lf 1777873) (lf 1157562556476244038) (lf 1777873) (lf 1777873)) (node (lf 3326245) (lf 127550328553494) (lf 3326245) (lf 3326245))) (node (node (lf 125906229502117) (lf 7895918118056491204636) (lf 125906229502117) (lf 125906229502117)) (node (lf 99135754527527676485877768) (lf 9298239990318203011150) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7584194665) (lf 1125984577425457160) (lf 7584194665) (lf 7584194665)) (node (lf 3490145) (lf 1125984577426128922) (lf 3490145) (lf 3490145))) (node (node (lf 103915460010125) (lf 9150485867354883948574) (lf 103915460010125) (lf 103915460010125)) (node (lf 185823505580115) (lf 891801246301208588) (lf 185823505580115) (lf 185823505580115)) (node (lf 66528440393833) (lf 738667308058443788) (lf 66528440393833) (lf 66528440393833)) (node (lf 927820693310300176) (lf 1126008766681628722) (lf 927820693310300176) (lf 927820693310300176))))) (node (node (node (node (lf 22541666230281) (lf 981891931620196380) (lf 1098993765584830546) (lf 22541666230281)) (node (lf 11879702701) (lf 9150368779262130241576) (lf 11879702701) (lf 11879702701)) (node (lf 48934106587159) (lf 747686058359308302) (lf 48934106587159) (lf 48934106587159)) (node (lf 1702429936701104218) (lf 1107962482066341900) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 97316511015053) (lf 1080977167783411747) (lf 97316511015053) (lf 97316511015053)) (node (lf 16711622825) (lf 9371909855430677545006) (lf 16711622825) (lf 16711622825)) (node (lf 8389369885) (lf 90170758889508) (lf 8389369885) (lf 8389369885)) (node (lf 3211529) (lf 9224263827654508593166) (lf 3211529) (lf 3211529))) (node (node (lf 12684861581) (lf 7379400274593406222360) (lf 12684861581) (lf 12684861581)) (node (lf 1548473) (lf 8855355999663247949896) (lf 1548473) (lf 1548473)) (node (lf 15638257831) (lf 1126035157578367094) (lf 15638257831) (lf 15638257831)) (node (lf 3424565) (lf 1108019656671526934) (lf 3424565) (lf 3424565))) (node (node (lf 127005875364007) (lf 9371765730346996776988) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315529805) (lf 9372063014101892137072) (lf 7315529805) (lf 7315529805)) (node (lf 1675407239156768820) (lf 945864778902454280) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3244399) (lf 891802893421166628) (lf 3244399) (lf 3244399)))) (node (node (node (lf 42333143965709) (lf 918826688060915747) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538661834789) (lf 9298059825442386935848) (lf 33538661834789) (lf 33538661834789)) (node (lf 1108007568621101266) (lf 141298384551958) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 68727329366077) (lf 738668406630432782) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 116560313385092) (lf 1144052856904466556) (lf 116560313385092) (lf 116560313385092)) (node (lf 4094124077) (lf 8855274924974350483510) (lf 4094124077) (lf 4094124077)) (node (lf 6376054815) (lf 1098969579348983846) (lf 6376054815) (lf 6376054815)) (node (lf 3211543) (lf 747682203089190934) (lf 3211543) (lf 3211543))) (node (node (lf 122606218076303) (lf 7895963151853741735960) (lf 122606218076303) (lf 122606218076303)) (node (lf 21743894600) (lf 8855365009061525962828) (lf 21743894600) (lf 21743894600)) (node (lf 128108474212521) (lf 747675606019325960) (lf 128108474212521) (lf 128108474212521)) (node (lf 3293509) (lf 747682207786909722) (lf 3293509) (lf 3293509))) (node (node (lf 97318121824421) (lf 9298140883638609985564) (lf 97318121824421) (lf 97318121824421)) (node (lf 5302181903) (lf 10804707336) (lf 5302181903) (lf 5302181903)) (node (lf 9298262528114529304756) (lf 639588116256112652) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 3408249) (lf 1098969576328544294) (lf 3408249) (lf 3408249)))) (node (node (node (lf 918828892453732493) (lf 1135002771930857507) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 34638307680279) (lf 9371765739143089799212) (lf 34638307680279) (lf 34638307680279)) (node (lf 14564368585) (lf 141304022384662) (lf 14564368585) (lf 14564368585)) (node (lf 1153061709118619870) (lf 693632415188598798) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 14564139161) (lf 8043492064049366286352) (lf 14564139161) (lf 14564139161)) (node (lf 12684992669) (lf 9371900852629469298742) (lf 12684992669) (lf 12684992669)) (node (lf 1056857) (lf 135250735710258) (lf 1056857) (lf 1056857)) (node (lf 3440925) (lf 1107975676205760534) (lf 3440925) (lf 3440925))) (node (node (lf 1351717) (lf 9371864807339775852568) (lf 1351717) (lf 1351717)) (node (lf 127007486173319) (lf 9372026965513663807564) (lf 127007486173319) (lf 127007486173319)) (node (lf 1639378441600868396) (lf 7247937544) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3195219) (lf 9224263834251578359834) (lf 3195219) (lf 3195219))) (node (node (lf 1523884) (lf 8043591150937750011934) (lf 1523884) (lf 1523884)) (node (lf 14027448525) (lf 137449758998536) (lf 14027448525) (lf 14027448525)) (node (lf 140204310421719) (lf 1098955282677153804) (lf 140204310421719) (lf 140204310421719)) (node (lf 3539327) (lf 9076843010646034153510) (lf 3539327) (lf 3539327)))) (node (node (node (lf 113809185431687) (lf 927851479636181027) (lf 113809185431687) (lf 113809185431687)) (node (lf 3825655861) (lf 8043618181331607306286) (lf 3825655861) (lf 3825655861)) (node (lf 122610245066907) (lf 1157559254988521498) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195139) (lf 8560036925811680657422) (lf 3195139) (lf 3195139))) (node (node (lf 102265185861787) (lf 8043618164838932889616) (lf 102265185861787) (lf 102265185861787)) (node (lf 17114325179) (lf 9298077849736501100602) (lf 17114325179) (lf 17114325179)) (node (lf 1712289) (lf 1108000967859552338) (lf 1712289) (lf 1712289)) (node (lf 3260711) (lf 137447141163030) (lf 3260711) (lf 3260711))) (node (node (lf 1026915284316102788) (lf 9297870667660967264284) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 118761216090310) (lf 8855419056655101018196) (lf 118761216090310) (lf 118761216090310)) (node (lf 111225898279994892218925104) (lf 90167201529864) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3195235) (lf 747687701452734500) (lf 3195235) (lf 3195235))) (node (node (lf 11879702695) (lf 9371864810638310735902) (lf 11879702695) (lf 11879702695)) (node (lf 981902380739748034) (lf 1157552656979132428) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 113643749955258445145505848) (lf 738667311950757900) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 1134986279256350736) (lf 127550597431346) (lf 1134986279256350736) (lf 1134986279256350736)))))) (node (node (node (node (node (lf 1106053) (lf 927825091356811288) (lf 8560235114981610897478) (lf 1106053)) (node (lf 105015105872015) (lf 9371909846634584522782) (lf 105015105872015) (lf 105015105872015)) (node (lf 5973385299) (lf 1098966829160628236) (lf 5973385299) (lf 5973385299)) (node (lf 136905775325369) (lf 7305658327697637818380) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 113811198828687) (lf 927853678659469347) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825541145) (lf 8043699246124900122670) (lf 3825541145) (lf 3825541145)) (node (lf 9224371956933029675162) (lf 747687708901818404) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3285391) (lf 891790796242960398) (lf 3285391) (lf 3285391))) (node (node (lf 1286173) (lf 8043699229632225706000) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 9371873833230728282170) (lf 17114325167) (lf 17114325167)) (node (lf 1876163) (lf 1157559260223012968) (lf 1876163) (lf 1876163)) (node (lf 3391789) (lf 1126008766681628694) (lf 3391789) (lf 3391789))) (node (node (lf 10846928735012546469922) (lf 8043537106642709839900) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 6107553869) (lf 9371927891819419615318) (lf 6107553869) (lf 6107553869)) (node (lf 16846332147) (lf 1044926379994693640) (lf 16846332147) (lf 16846332147)) (node (lf 3178857) (lf 9002758795676143108132) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1188989886728896521) (lf 918821190502735902) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879686289) (lf 8855256902879259574312) (lf 11879686289) (lf 11879686289)) (node (lf 65426781003799) (lf 1044923633766301710) (lf 65426781003799) (lf 65426781003799)) (node (lf 138005018534075) (lf 9076689873965052117004) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 12147990681) (lf 1117010363385823267) (lf 12147990681) (lf 12147990681)) (node (lf 11584834534455804051482) (lf 9150404814656219037748) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14832804045) (lf 1157562554194542628) (lf 14832804045) (lf 14832804045)) (node (lf 3293453) (lf 1044913186124136462) (lf 3293453) (lf 3293453))) (node (node (lf 34636696870935) (lf 6641539518842936737816) (lf 34636696870935) (lf 34636696870935)) (node (lf 1515681) (lf 8855365006862502707272) (lf 1515681) (lf 1515681)) (node (lf 1908841) (lf 76969169485832) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 7305649328194964455450) (lf 3350935) (lf 3350935))) (node (node (lf 1035927981531652230) (lf 8855274910680699322396) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7315496973) (lf 88521021857818) (lf 7315496973) (lf 7315496973)) (node (lf 139104933028053) (lf 1098993765584617480) (lf 139104933028053) (lf 139104933028053)) (node (lf 3441009) (lf 9224317882944665042980) (lf 3441009) (lf 3441009)))) (node (node (node (lf 95117487743109) (lf 1116985074618007587) (lf 95117487743109) (lf 95117487743109)) (node (lf 12416622757) (lf 7896134297435675148328) (lf 12416622757) (lf 12416622757)) (node (lf 8120901719) (lf 115459526115350) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792886373586534460) (lf 1044913185855029262) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 47832447049751) (lf 5829873768000938803216) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107765) (lf 9371846809433940754486) (lf 8389107765) (lf 8389107765)) (node (lf 17114587355) (lf 1157562554328760358) (lf 17114587355) (lf 17114587355)) (node (lf 3408153) (lf 84669643309078) (lf 3408153) (lf 3408153))) (node (node (lf 270367) (lf 7896017195049270280216) (lf 270367) (lf 270367)) (node (lf 1468220762757857351) (lf 8855392030659290234956) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 9150666052579048063176) (lf 78072573444104) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3260743) (lf 945840589646479386) (lf 3260743) (lf 3260743))) (node (node (lf 128104984289445) (lf 7379454321087469649950) (lf 128104984289445) (lf 128104984289445)) (node (lf 122059751022790) (lf 10804936712) (lf 122059751022790) (lf 122059751022790)) (node (lf 66528440148023) (lf 9002650696090946486284) (lf 66528440148023) (lf 66528440148023)) (node (lf 3187075) (lf 891803992932794406) (lf 3187075) (lf 3187075)))) (node (node (node (lf 25839664226315) (lf 927841584031383587) (lf 25839664226315) (lf 25839664226315)) (node (lf 65424633159703) (lf 9150503889449974857772) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794139) (lf 88521021210650) (lf 1794139) (lf 1794139)) (node (lf 2105473) (lf 738668407570071566) (lf 2105473) (lf 2105473))) (node (node (lf 50029859676187) (lf 7379472327789397770256) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341807) (lf 9298140897932261146678) (lf 4228341807) (lf 4228341807)) (node (lf 1827025) (lf 1157552660871446598) (lf 1827025) (lf 1827025)) (node (lf 3490079) (lf 1044926379994693654) (lf 3490079) (lf 3490079))) (node (node (lf 1315079681447600162) (lf 6346391615862070296604) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 8486466157489704943750) (lf 8855401038958056620110) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7583948847) (lf 84665750994952) (lf 7583948847) (lf 7583948847)) (node (lf 3391829) (lf 9224317877447106904090) (lf 3391829) (lf 3391829))) (node (node (lf 11068532865974057410572) (lf 9371765731446508404766) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 16174948557) (lf 725164211797442572) (lf 16174948557) (lf 16174948557)) (node (lf 9372063017957968363734) (lf 7305604284502109274124) (lf 9372063017957968363734) (lf 9372063017957968363734)) (node (lf 711647908310794256) (lf 9224471006431507546150) (lf 711647908310794256) (lf 711647908310794256))))) (node (node (node (node (lf 1155205) (lf 1143997876691820568) (lf 9224317901636362715206) (lf 1155205)) (node (lf 7583703087) (lf 9371927861033094037534) (lf 7583703087) (lf 7583703087)) (node (lf 134705007206611) (lf 1157562552583929868) (lf 134705007206611) (lf 134705007206611)) (node (lf 9445854497302006923448) (lf 9002758782482003574796) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 927837191354318991) (lf 1117004865827602467) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416639145) (lf 7896134300734210031662) (lf 12416639145) (lf 12416639145)) (node (lf 8389369947) (lf 141298250432548) (lf 8389369947) (lf 8389369947)) (node (lf 3350935) (lf 1098956382189010958) (lf 3350935) (lf 3350935))) (node (node (lf 10478164998020239958042) (lf 9150666003643397701648) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 499761) (lf 9371909862027747311674) (lf 499761) (lf 499761)) (node (lf 133056343867586) (lf 141303619682412) (lf 133056343867586) (lf 133056343867586)) (node (lf 3195187) (lf 1126015363751493654) (lf 3195187) (lf 3195187))) (node (node (lf 100617059377319) (lf 6862972507520915324956) (lf 100617059377319) (lf 100617059377319)) (node (lf 181425459019852) (lf 9298276023513268551766) (lf 181425459019852) (lf 181425459019852)) (node (lf 16846315731) (lf 108856349179912) (lf 16846315731) (lf 16846315731)) (node (lf 3178861) (lf 945846087204618276) (lf 3178861) (lf 3178861)))) (node (node (node (lf 106507) (lf 981891931754414110) (lf 106507) (lf 106507)) (node (lf 16174686353) (lf 8043618178033072422952) (lf 16174686353) (lf 16174686353)) (node (lf 135804250415303) (lf 1157559254183215118) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135045111048782010) (lf 1044912086612508684) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 12147990661) (lf 1144034160575987747) (lf 12147990661) (lf 12147990661)) (node (lf 16845873339) (lf 9371864822732938641460) (lf 16845873339) (lf 16845873339)) (node (lf 14832738461) (lf 1157533967026012198) (lf 14832738461) (lf 14832738461)) (node (lf 3244303) (lf 1098956382189486094) (lf 3244303) (lf 3244303))) (node (node (lf 52231030431771) (lf 7526983234382605828120) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105505) (lf 9150548940839411433544) (lf 2105505) (lf 2105505)) (node (lf 66527500509225) (lf 76973061799944) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506497) (lf 9002749782979330211866) (lf 3506497) (lf 3506497))) (node (node (lf 22542605918217) (lf 8043681221830785957916) (lf 22542605918217) (lf 22542605918217)) (node (lf 13960323212) (lf 141303619682337) (lf 13960323212) (lf 13960323212)) (node (lf 139104664461525) (lf 134148204101640) (lf 139104664461525) (lf 139104664461525)) (node (lf 3277173) (lf 1098968476817391652) (lf 3277173) (lf 3277173)))) (node (node (node (lf 112711552868493) (lf 1080958476085461027) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702859460773) (lf 8855401018067335692328) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120901705) (lf 10805411862) (lf 8120901705) (lf 8120901705)) (node (lf 8523833463) (lf 1125977980355657742) (lf 8523833463) (lf 8523833463))) (node (node (lf 1252047979033116695) (lf 7526974222785304559632) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12685107381) (lf 9371864823832450269238) (lf 12685107381) (lf 12685107381)) (node (lf 14967038111) (lf 141300532297778) (lf 14967038111) (lf 14967038111)) (node (lf 3522841) (lf 747687700647411734) (lf 3522841) (lf 3522841))) (node (node (lf 1319071) (lf 9371765728147973521432) (lf 1319071) (lf 1319071)) (node (lf 118211393167559) (lf 9298122895628379537484) (lf 118211393167559) (lf 118211393167559)) (node (lf 9150666052579047833768) (lf 84664140349448) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3162443) (lf 1107970178647736346) (lf 3162443) (lf 3162443))) (node (node (lf 1044931881915957412) (lf 7527046288075924013086) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 999913480378695822) (lf 141301337702408) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1684412239320891446) (lf 738667307118805004) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 3391869) (lf 8560235097389424853030) (lf 3391869) (lf 3391869)))) (node (node (node (lf 43433863553039) (lf 1116992771199516707) (lf 43433863553039) (lf 43433863553039)) (node (lf 104465954168998) (lf 8043735273822407524396) (lf 104465954168998) (lf 104465954168998)) (node (lf 8255135827) (lf 945844442769276954) (lf 8255135827) (lf 8255135827)) (node (lf 1056881) (lf 738668411462385678) (lf 1056881) (lf 1056881))) (node (node (lf 50031738740763) (lf 7379517363785671557136) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228309023) (lf 9298276005921082507318) (lf 4228309023) (lf 4228309023)) (node (lf 1810641) (lf 1107994370789785670) (lf 1810641) (lf 1810641)) (node (lf 3227941) (lf 1125991174495322134) (lf 3227941) (lf 3227941))) (node (node (lf 99517145063557) (lf 7379409283991684235292) (lf 99517145063557) (lf 99517145063557)) (node (lf 4899528713) (lf 9298140911126400680014) (lf 4899528713) (lf 4899528713)) (node (lf 201218144714798) (lf 84669643309064) (lf 201218144714798) (lf 201218144714798)) (node (lf 3408225) (lf 9224416956638909235226) (lf 3408225) (lf 3408225))) (node (node (lf 12684992677) (lf 9371783745845017919518) (lf 12684992677) (lf 12684992677)) (node (lf 1728595) (lf 747686058225090572) (lf 1728595) (lf 1728595)) (node (lf 9372063017957162926262) (lf 9076491715581447454732) (lf 9372063017957162926262) (lf 9372063017957162926262)) (node (lf 819734300642795536) (lf 108858899480626) (lf 819734300642795536) (lf 819734300642795536))))) (node (node (node (node (lf 13355835527) (lf 783712100156727324) (lf 9076897071433748742214) (lf 13355835527)) (node (lf 3288670225) (lf 7379481348182792060968) (lf 3288670225) (lf 3288670225)) (node (lf 16443482325) (lf 1157509776159227918) (lf 16443482325) (lf 16443482325)) (node (lf 69827377979451) (lf 945832893065084940) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 82209907429036952849072140) (lf 963883575726948387) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416622745) (lf 9371873826633658515502) (lf 12416622745) (lf 12416622745)) (node (lf 6241820701) (lf 1157540563961659428) (lf 6241820701) (lf 6241820701)) (node (lf 3514795) (lf 8560181040999756775438) (lf 3514795) (lf 3514795))) (node (node (lf 12684861595) (lf 5829873772398985314328) (lf 12684861595) (lf 12684861595)) (node (lf 1564849) (lf 9371927876426256826426) (lf 1564849) (lf 1564849)) (node (lf 134155989721252) (lf 141304022384748) (lf 134155989721252) (lf 134155989721252)) (node (lf 3326259) (lf 1126027458379579414) (lf 3326259) (lf 3326259))) (node (node (lf 127005875314855) (lf 7379517370382741323804) (lf 127005875314855) (lf 127005875314855)) (node (lf 181425459019786) (lf 9372026973210245202010) (lf 181425459019786) (lf 181425459019786)) (node (lf 68727597867061) (lf 134148203626504) (lf 68727597867061) (lf 68727597867061)) (node (lf 3342701) (lf 1107975676205875236) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1155085) (lf 1144001175226703902) (lf 1155085) (lf 1155085)) (node (lf 1378133375302656034) (lf 7600959370658021179432) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 135804653068487) (lf 141297579147286) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727732019293) (lf 1107962482066817036) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 98966516727940) (lf 1144046259834699888) (lf 98966516727940) (lf 98966516727940)) (node (lf 1126004373065261210) (lf 9372080995515052818484) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8523604059) (lf 1157552658723962918) (lf 8523604059) (lf 8523604059)) (node (lf 3457297) (lf 9224470993237368012814) (lf 3457297) (lf 3457297))) (node (node (lf 86441664369572614550798358) (lf 6715371531134182948888) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 5704884297) (lf 9372062992111659581512) (lf 5704884297) (lf 5704884297)) (node (lf 1621361843598065704) (lf 78066802081800) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3195205) (lf 7305658335394219212826) (lf 3195205) (lf 3195205))) (node (node (lf 89462576903014139050622984) (lf 9371864809538799108124) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1695823) (lf 141296639508488) (lf 1695823) (lf 1695823)) (node (lf 9298276040563618513076) (lf 5682236762817187397644) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3277175) (lf 945847186716246054) (lf 3277175) (lf 3277175)))) (node (node (node (lf 774704907479523460) (lf 963865983540641827) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 31339772796967) (lf 9372062974519473537064) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384969) (lf 135250735710230) (lf 14564384969) (lf 14564384969)) (node (lf 8523800639) (lf 7305604285601620901902) (lf 8523800639) (lf 8523800639))) (node (node (lf 10330573028833030774806) (lf 7379409277394614468624) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12685058221) (lf 9150512902146787754038) (lf 12685058221) (lf 12685058221)) (node (lf 778329) (lf 10805411890) (lf 778329) (lf 778329)) (node (lf 3293467) (lf 1044925280483049494) (lf 3293467) (lf 3293467))) (node (node (lf 303139) (lf 9371846792941266337816) (lf 303139) (lf 303139)) (node (lf 118210990497927) (lf 9371927886321861476428) (lf 118210990497927) (lf 118210990497927)) (node (lf 62129722466349) (lf 108856348950536) (lf 62129722466349) (lf 62129722466349)) (node (lf 3293515) (lf 891797395863027738) (lf 3293515) (lf 3293515))) (node (node (lf 12550791341) (lf 8043564129339985739806) (lf 12550791341) (lf 12550791341)) (node (lf 5436448785) (lf 17247862792) (lf 5436448785) (lf 5436448785)) (node (lf 140204444672215) (lf 945832893064855564) (lf 140204444672215) (lf 140204444672215)) (node (lf 3359103) (lf 9224317884044176670758) (lf 3359103) (lf 3359103)))) (node (node (node (lf 9961593105864873598986) (lf 963872580610506787) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1107989974287311014) (lf 9372080991117006307372) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 138003542139091) (lf 88521021685786) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105585) (lf 747675606824828942) (lf 2105585) (lf 2105585))) (node (node (lf 120407194837147) (lf 9371765723749927010320) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325111) (lf 8855337977568157040698) (lf 12819325111) (lf 12819325111)) (node (lf 2105561) (lf 1157552661676752978) (lf 2105561) (lf 2105561)) (node (lf 3162407) (lf 7248166934) (lf 3162407) (lf 3162407))) (node (node (lf 125905692565637) (lf 8043492070646436053020) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107132035271) (lf 9372026966613175435342) (lf 128107132035271) (lf 128107132035271)) (node (lf 7584194641) (lf 747687700647411720) (lf 7584194641) (lf 7584194641)) (node (lf 3514795) (lf 9076897047244492931098) (lf 3514795) (lf 3514795))) (node (node (lf 846773498580074636) (lf 7822338308443889827870) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 185823505596499) (lf 945844441829752844) (lf 185823505596499) (lf 185823505596499)) (node (lf 66528440393817) (lf 7305649320498383061004) (lf 66528440393817) (lf 66528440393817)) (node (lf 963849490866135056) (lf 1044950569250865202) (lf 963849490866135056) (lf 963849490866135056))))) (node (node (node (node (lf 40133852274697) (lf 756691601501478942) (lf 1099005860212736104) (lf 40133852274697)) (node (lf 11879702697) (lf 7379517376979811090472) (lf 11879702697) (lf 11879702697)) (node (lf 65426915254343) (lf 1157516373229092878) (lf 65426915254343) (lf 65426915254343)) (node (lf 1702429936701104186) (lf 7748524300655548481548) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 114908697059469) (lf 1117005965339246627) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711622809) (lf 9150666020136072118318) (lf 16711622809) (lf 16711622809)) (node (lf 14832853205) (lf 141298250907684) (lf 14832853205) (lf 14832853205)) (node (lf 3293449) (lf 8560235084195285319694) (lf 3293449) (lf 3293449))) (node (node (lf 14832345229) (lf 7526974227183351070744) (lf 14832345229) (lf 14832345229)) (node (lf 1548465) (lf 9150503904843137646664) (lf 1548465) (lf 1548465)) (node (lf 16577781959) (lf 1157562559697469558) (lf 16577781959) (lf 16577781959)) (node (lf 3473719) (lf 1126034055449444374) (lf 3473719) (lf 3473719))) (node (node (lf 819750800968704134) (lf 7379535384781250838556) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 761933) (lf 9372081028500401651824) (lf 761933) (lf 761933)) (node (lf 1675405039931916340) (lf 1044943972181000200) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3260783) (lf 9224263839749136498724) (lf 3260783) (lf 3260783)))) (node (node (node (lf 42334217707533) (lf 927833887449874467) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987412517) (lf 9371846801737359360040) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108004270019068102) (lf 10804936726) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 68727329235005) (lf 747675606019391502) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 116560313417860) (lf 7379382255796850196496) (lf 116560313417860) (lf 116560313417860)) (node (lf 4094124061) (lf 9297996782744185028662) (lf 4094124061) (lf 4094124061)) (node (lf 8523604047) (lf 1157559255793827878) (lf 8523604047) (lf 8523604047)) (node (lf 3227927) (lf 84665750994966) (lf 3227927) (lf 3227927))) (node (node (lf 999903581619609754) (lf 9371702677753190219800) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 21743960136) (lf 9150512914241415659596) (lf 21743960136) (lf 21743960136)) (node (lf 136905372803273) (lf 78068681129992) (lf 136905372803273) (lf 136905372803273)) (node (lf 3342661) (lf 9002758790178584969242) (lf 3342661) (lf 3342661))) (node (node (lf 101716168335525) (lf 9371927859933582409756) (lf 101716168335525) (lf 101716168335525)) (node (lf 647183) (lf 17247158280) (lf 647183) (lf 647183)) (node (lf 9298276040562678857908) (lf 7305550241306580729868) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 3424633) (lf 1107976775717503014) (lf 3424633) (lf 3424633)))) (node (node (node (lf 918828892453707908) (lf 900818886352863267) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 30239992635415) (lf 8043618180232095678508) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885013) (lf 738678859909857306) (lf 16711885013) (lf 16711885013)) (node (lf 1153061709118619838) (lf 9002704740385986658318) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 118759605141657) (lf 6715371526736136437776) (lf 118759605141657) (lf 118759605141657)) (node (lf 16980091053) (lf 8855401025763917086774) (lf 16980091053) (lf 16980091053)) (node (lf 729121) (lf 141303753916466) (lf 729121) (lf 729121)) (node (lf 3473693) (lf 1125990074983677974) (lf 3473693) (lf 3473693))) (node (node (lf 29140078370853) (lf 9371909843336049639448) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466157489772093634) (lf 9298276018015710412876) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1639371844329504812) (lf 134148203397128) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3227987) (lf 8560235090792355086362) (lf 3227987) (lf 3227987))) (node (node (lf 1523886) (lf 7379517371482252951582) (lf 1523886) (lf 1523886)) (node (lf 14027448521) (lf 725157614727577612) (lf 14027448521) (lf 14027448521)) (node (lf 135805995245751) (lf 1107962482066112524) (lf 135805995245751) (lf 135805995245751)) (node (lf 107212987195422) (lf 9224416963235979001894) (lf 107212987195422) (lf 107212987195422)))) (node (node (node (lf 96217938927759) (lf 1080973869248479267) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825655833) (lf 7600959373956556062766) (lf 3825655833) (lf 3825655833)) (node (lf 138003676356763) (lf 1107974029354909722) (lf 138003676356763) (lf 138003676356763)) (node (lf 3219847) (lf 747675610717143054) (lf 3219847) (lf 3219847))) (node (node (lf 119857371906203) (lf 7527172381168909221904) (lf 119857371906203) (lf 119857371906203)) (node (lf 12819292335) (lf 9371864826031473524794) (lf 12819292335) (lf 12819292335)) (node (lf 9445732885817342951584) (lf 1157560358258262098) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3309863) (lf 945864778902454294) (lf 3309863) (lf 3309863))) (node (node (lf 1026919682362613892) (lf 9371657643955939688476) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 127557309112518) (lf 9298140914424935563348) (lf 127557309112518) (lf 127557309112518)) (node (lf 140753663492272) (lf 1107975676205760520) (lf 140753663492272) (lf 140753663492272)) (node (lf 3228003) (lf 7305658340891777351716) (lf 3228003) (lf 3228003))) (node (node (lf 11879702671) (lf 8855364983772758523934) (lf 11879702671) (lf 11879702671)) (node (lf 1089988771796639938) (lf 76973061971980) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 113643749955257345633878072) (lf 9002749775282748817420) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 1143993478645309456) (lf 1099005860212703282) (lf 1143993478645309456) (lf 1143993478645309456)))))) (node (node (node (node (node (lf 1597573) (lf 954846689523687448) (lf 945864780647383110) (lf 1597573)) (node (lf 855780697969049742) (lf 8855419026968287068190) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7852433491) (lf 1157559254048997388) (lf 7852433491) (lf 7852433491)) (node (lf 9445854497302812360920) (lf 7748380185467472363532) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 783713206245908614) (lf 954875276826345507) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8120639529) (lf 8855355985369596788782) (lf 8120639529) (lf 8120639529)) (node (lf 1126021967399051418) (lf 90163309215777) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3293443) (lf 945833992576712718) (lf 3293443) (lf 3293443))) (node (node (lf 33537051025421) (lf 9298077826646756917264) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325151) (lf 8043735281518988918842) (lf 17114325151) (lf 17114325151)) (node (lf 1990887) (lf 1157560359734657128) (lf 1990887) (lf 1990887)) (node (lf 3440941) (lf 1044950569250865174) (lf 3440941) (lf 3440941))) (node (node (lf 1324083581899038754) (lf 9371702679952213475356) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 5302231051) (lf 9150666042126304673878) (lf 5302231051) (lf 5302231051)) (node (lf 16443662547) (lf 91266713174024) (lf 16443662547) (lf 16443662547)) (node (lf 3211625) (lf 9076545771971115532324) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1188989886728962057) (lf 927828389891694622) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 16174686381) (lf 9150404808059149271080) (lf 16174686381) (lf 16174686381)) (node (lf 65426780905495) (lf 1157552657113350158) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144052860663513306) (lf 8560235083095773691916) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 14295474329) (lf 1135024762163740707) (lf 14295474329) (lf 14295474329)) (node (lf 94905178124558541550665754) (lf 9371765743541136310324) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353237) (lf 91270270042150) (lf 16980353237) (lf 16980353237)) (node (lf 3326221) (lf 9003056021156922195982) (lf 3326221) (lf 3326221))) (node (node (lf 52228882915351) (lf 6715326495137909162008) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105529) (lf 9150512912042392404040) (lf 2105529) (lf 2105529)) (node (lf 66528037642313) (lf 891789696731021320) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408193) (lf 7748371185964799000602) (lf 3408193) (lf 3408193))) (node (node (lf 1384489) (lf 9150422815860589019164) (lf 1384489) (lf 1384489)) (node (lf 7315496973) (lf 141300532297761) (lf 7315496973) (lf 7315496973)) (node (lf 139104933028021) (lf 1108000964973576200) (lf 139104933028021) (lf 139104933028021)) (node (lf 3457393) (lf 1044925280752042020) (lf 3457393) (lf 3457393)))) (node (node (node (lf 112709673787525) (lf 918828887084204067) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702591025317) (lf 8855364989270316662824) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973401625) (lf 141301337702422) (lf 5973401625) (lf 5973401625)) (node (lf 1153060609606779068) (lf 78072573509646) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1252030385236410391) (lf 6715317483540607893520) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4094009373) (lf 7822338321638029361206) (lf 4094009373) (lf 4094009373)) (node (lf 14967070879) (lf 108856349179937) (lf 14967070879) (lf 14967070879)) (node (lf 3424537) (lf 1098962979258581014) (lf 3424537) (lf 3424537))) (node (node (lf 270365) (lf 7379517368183718068248) (lf 270365) (lf 270365)) (node (lf 179225630408775) (lf 9298113888429124780108) (lf 179225630408775) (lf 179225630408775)) (node (lf 9150666052579048063144) (lf 1098956382188716040) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3293511) (lf 1044919782925025306) (lf 3293511) (lf 3293511))) (node (node (lf 128105521160357) (lf 7895963155152276619294) (lf 128105521160357) (lf 128105521160357)) (node (lf 999913480378695822) (lf 108862456250376) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 69826975031351) (lf 9076437672385918910476) (lf 69826975031351) (lf 69826975031351)) (node (lf 3219847) (lf 9002902911963730853926) (lf 3219847) (lf 3219847)))) (node (node (node (lf 43431850270731) (lf 963870381587218467) (lf 43431850270731) (lf 43431850270731)) (node (lf 93696104730989123407855654) (lf 9298077842039919706156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8255152219) (lf 141297579343898) (lf 8255152219) (lf 8255152219)) (node (lf 1056895) (lf 7305649321597894688782) (lf 1056895) (lf 1056895))) (node (node (lf 32437539397643) (lf 6715425569931664982032) (lf 32437539397643) (lf 32437539397643)) (node (lf 4228341791) (lf 9150666024534118629430) (lf 4228341791) (lf 4228341791)) (node (lf 2105567) (lf 141300532609094) (lf 2105567) (lf 2105567)) (node (lf 3522847) (lf 91266713174038) (lf 3522847) (lf 3522847))) (node (node (lf 99517413531813) (lf 6641539521041959993372) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646665) (lf 9150548944137946316878) (lf 1646665) (lf 1646665)) (node (lf 8523472943) (lf 891797393312530440) (lf 8523472943) (lf 8523472943)) (node (lf 3539287) (lf 1044919783193903130) (lf 3539287) (lf 3539287))) (node (node (lf 90673421238059478307602444) (lf 8043618172535514284062) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027432081) (lf 1157509776025010188) (lf 14027432081) (lf 14027432081)) (node (lf 9372063017957968363702) (lf 8559982881516640485388) (lf 9372063017957968363702) (lf 9372063017957968363702)) (node (lf 756683904920084496) (lf 9224480013630762303526) (lf 756683904920084496) (lf 756683904920084496))))) (node (node (node (node (lf 11074117765) (lf 711654505380560924) (lf 1044943972449714246) (lf 11074117765)) (node (lf 3288703017) (lf 9150666011339979096094) (lf 3288703017) (lf 3288703017)) (node (lf 14832804051) (lf 88520215674894) (lf 14832804051) (lf 14832804051)) (node (lf 9445854496202495295672) (lf 9076545758776975998988) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 927837191354310790) (lf 1135019264605519907) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12416639129) (lf 8855364992568851546158) (lf 12416639129) (lf 12416639129)) (node (lf 6241869853) (lf 891802896977936420) (lf 6241869853) (lf 6241869853)) (node (lf 3416479) (lf 1107963581577969678) (lf 3416479) (lf 3416479))) (node (node (lf 85837127663781805736280076) (lf 9372026932528314974224) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788214909369626001440) (lf 8855419042361449857082) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16443580645) (lf 135250735710316) (lf 16443580645) (lf 16443580645)) (node (lf 3227955) (lf 127550597431318) (lf 3227955) (lf 3227955))) (node (node (lf 96218610196615) (lf 7379481341585722294300) (lf 96218610196615) (lf 96218610196615)) (node (lf 1486237360290627594) (lf 9372081014206750490710) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 1126035163149394130) (lf 115454224252936) (lf 1126035163149394130) (lf 1126035163149394130)) (node (lf 3195245) (lf 1044925280483164196) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1812062219) (lf 1080950779503992862) (lf 1812062219) (lf 1812062219)) (node (lf 32439284441139) (lf 8855274917277769089064) (lf 32439284441139) (lf 32439284441139)) (node (lf 122609976631495) (lf 1157560353694859278) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144052310303523002) (lf 9003056020057410568204) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 14295474309) (lf 1117024657037197347) (lf 14295474309) (lf 14295474309)) (node (lf 12819325083) (lf 9298086853637220974644) (lf 12819325083) (lf 12819325083)) (node (lf 16980353181) (lf 945847192018108454) (lf 16980353181) (lf 16980353181)) (node (lf 3293455) (lf 1107963581578444814) (lf 3293455) (lf 3293455))) (node (node (lf 34636696838159) (lf 7600770210677578252312) (lf 34636696838159) (lf 34636696838159)) (node (lf 9445588753034933305504) (lf 9371909869724328706120) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1621361844068098120) (lf 1098955282677071880) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3522881) (lf 9076536759274302636058) (lf 3522881) (lf 3522881))) (node (node (lf 57727112241189) (lf 9371846795140289593372) (lf 57727112241189) (lf 57727112241189)) (node (lf 120960239378572) (lf 141303753916449) (lf 120960239378572) (lf 120960239378572)) (node (lf 139104664461493) (lf 135247849947144) (lf 139104664461493) (lf 139104664461493)) (node (lf 3309941) (lf 9224471005331995918372) (lf 3309941) (lf 3309941)))) (node (node (node (lf 95118293049477) (lf 1135001672419213347) (lf 95118293049477) (lf 95118293049477)) (node (lf 16443154597) (lf 9150548923247225389096) (lf 16443154597) (lf 16443154597)) (node (lf 5973286937) (lf 17247862806) (lf 5973286937) (lf 5973286937)) (node (lf 8523833439) (lf 6051225688587089690638) (lf 8523833439) (lf 8523833439))) (node (node (lf 1253401) (lf 8043483056850111528976) (lf 1253401) (lf 1253401)) (node (lf 12685107373) (lf 7896134305132256542774) (lf 12685107373) (lf 12685107373)) (node (lf 17114587343) (lf 141301337702450) (lf 17114587343) (lf 17114587343)) (node (lf 3195163) (lf 90163309215766) (lf 3195163) (lf 3195163))) (node (node (lf 1319069) (lf 7527109335172172431384) (lf 1319069) (lf 1319069)) (node (lf 127007486189767) (lf 9371909871923351961676) (lf 127007486189767) (lf 127007486189767)) (node (lf 9150666052578913616040) (lf 90162369576968) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3195211) (lf 1125984577425653786) (lf 3195211) (lf 3195211))) (node (node (lf 1044936279962468516) (lf 8043555122140730982430) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 122059683840142) (lf 127554154201096) (lf 122059683840142) (lf 122059683840142)) (node (lf 1684415537855774774) (lf 747674506507763724) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 3416479) (lf 945847188461338662) (lf 3416479) (lf 3416479)))) (node (node (node (lf 43433863667727) (lf 1144014369366392867) (lf 43433863667727) (lf 43433863667727)) (node (lf 1107989974287311014) (lf 8855419034664868462636) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 6107586587) (lf 1157540563290570778) (lf 6107586587) (lf 6107586587)) (node (lf 2105599) (lf 9002749776382260445198) (lf 2105599) (lf 2105599))) (node (node (lf 10404224882845128286218) (lf 7527091316375616405520) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4228243487) (lf 9372062982216054931510) (lf 4228243487) (lf 4228243487)) (node (lf 2105565) (lf 1157560357452955718) (lf 2105565) (lf 2105565)) (node (lf 3260709) (lf 108856349179926) (lf 3260709) (lf 3260709))) (node (node (lf 125906229469349) (lf 7526983236581629083676) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259986953) (lf 9371927887421373104206) (lf 57729259986953) (lf 57729259986953)) (node (lf 201219084238894) (lf 1098962979258581000) (lf 201219084238894) (lf 201219084238894)) (node (lf 3440993) (lf 1098962979259252762) (lf 3440993) (lf 3440993))) (node (node (lf 11611185293) (lf 7896107270340352737310) (lf 11611185293) (lf 11611185293)) (node (lf 50033618231379) (lf 88520081686540) (lf 50033618231379) (lf 50033618231379)) (node (lf 9372058511608756486326) (lf 9224065668171392303116) (lf 9372058511608756486326) (lf 9372058511608756486326)) (node (lf 900799095143424016) (lf 1098987168514752562) (lf 900799095143424016) (lf 900799095143424016))))) (node (node (node (node (lf 13356032135) (lf 878304192388087836) (lf 1044950569519480914) (lf 13356032135)) (node (lf 7583703081) (lf 7600842277067709333544) (lf 7583703081) (lf 7583703081)) (node (lf 1098999269854716114) (lf 738678859104550926) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 68727731871803) (lf 1044912086343630860) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 82209907429036952849072136) (lf 981897974504865827) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622837) (lf 8855401021365870575662) (lf 16711622837) (lf 16711622837)) (node (lf 8389369933) (lf 1044925284308811812) (lf 8389369933) (lf 8389369933)) (node (lf 3547567) (lf 891790798793261070) (lf 3547567) (lf 3547567))) (node (node (lf 14832345243) (lf 6715317487938654404632) (lf 14832345243) (lf 14832345243)) (node (lf 1564833) (lf 9150666026733141884986) (lf 1564833) (lf 1564833)) (node (lf 16577798375) (lf 1157560360539963508) (lf 16577798375) (lf 16577798375)) (node (lf 3375413) (lf 134148204101654) (lf 3375413) (lf 3375413))) (node (node (lf 127004935774343) (lf 7896026204447548293148) (lf 127004935774343) (lf 127004935774343)) (node (lf 1679437) (lf 9372081016405773746266) (lf 1679437) (lf 1679437)) (node (lf 66528305913909) (lf 135247849472008) (lf 66528305913909) (lf 66528305913909)) (node (lf 3162479) (lf 1125990074983792676) (lf 3162479) (lf 3162479)))) (node (node (node (lf 15944059559947) (lf 783718697226534947) (lf 15944059559947) (lf 15944059559947)) (node (lf 1378133375436873762) (lf 7896107275837910876200) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 9076798002144061571270) (lf 90170758299670) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727732019261) (lf 9224479999337111142412) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 116558702772356) (lf 1144050653250650147) (lf 116558702772356) (lf 116558702772356)) (node (lf 1548349) (lf 7896044233139708969014) (lf 1548349) (lf 1548349)) (node (lf 6376087583) (lf 91270270517286) (lf 6376087583) (lf 6376087583)) (node (lf 3490065) (lf 9224480000436622770190) (lf 3490065) (lf 3490065))) (node (node (lf 86441664369572614550798350) (lf 7379454317788934766616) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 178126521466952) (lf 9372081006510169096264) (lf 178126521466952) (lf 178126521466952)) (node (lf 128108608430249) (lf 693632409685573640) (lf 128108608430249) (lf 128108608430249)) (node (lf 3227973) (lf 7748380193164053757978) (lf 3227973) (lf 3227973))) (node (node (lf 89464347826477860678582308) (lf 8855419025868775440412) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 663631) (lf 88520215609352) (lf 663631) (lf 663631)) (node (lf 9298276040563618382004) (lf 6051171644292049518604) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 3309943) (lf 1044926379994791974) (lf 3309943) (lf 3309943)))) (node (node (node (lf 918820095555379332) (lf 1080959575597105187) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 31339772698647) (lf 9372080988917983051816) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711885015) (lf 141303753916438) (lf 16711885015) (lf 16711885015)) (node (lf 115457138711704186634616894) (lf 7748326143371455447054) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 84628054252200188107210760) (lf 7526983229984559317008) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685058205) (lf 9298086854736732602422) (lf 12685058205) (lf 12685058205)) (node (lf 761945) (lf 17247862834) (lf 761945) (lf 761945)) (node (lf 3375389) (lf 90167201529878) (lf 3375389) (lf 3375389))) (node (node (lf 319523) (lf 8043699234030272217112) (lf 319523) (lf 319523)) (node (lf 127008023109831) (lf 9150666036628746534988) (lf 127008023109831) (lf 127008023109831)) (node (lf 68726792233005) (lf 115454224023560) (lf 68726792233005) (lf 68726792233005)) (node (lf 3342667) (lf 9002902905366661087258) (lf 3342667) (lf 3342667))) (node (node (lf 12483674284) (lf 7600869293167915466782) (lf 12483674284) (lf 12483674284)) (node (lf 7583965257) (lf 141303619682312) (lf 7583965257) (lf 7583965257)) (node (lf 140204444672183) (lf 1044912086343401484) (lf 140204444672183) (lf 140204444672183)) (node (lf 3383707) (lf 1044926380263669798) (lf 3383707) (lf 3383707)))) (node (node (node (lf 87420906365063) (lf 963877535123947578) (lf 87420906365063) (lf 87420906365063)) (node (lf 135252682399910) (lf 7896026214343152943150) (lf 135252682399910) (lf 135252682399910)) (node (lf 121510733439131) (lf 141297579819034) (lf 121510733439131) (lf 121510733439131)) (node (lf 3162371) (lf 7305658328797149446158) (lf 3162371) (lf 3162371))) (node (node (lf 120409073885339) (lf 7379535378184181071888) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325103) (lf 8043699252721969889338) (lf 12819325103) (lf 12819325103)) (node (lf 1777825) (lf 141301337915474) (lf 1777825) (lf 1777825)) (node (lf 3211559) (lf 134148203626518) (lf 3211559) (lf 3211559))) (node (node (lf 810742502202318980) (lf 8855148809891132719132) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 128107668906183) (lf 9372062995410194464846) (lf 128107668906183) (lf 128107668906183)) (node (lf 7584194609) (lf 90163309215752) (lf 7584194609) (lf 7584194609)) (node (lf 3539297) (lf 9224470999834437779482) (lf 3539297) (lf 3539297))) (node (node (lf 1433647) (lf 8855355976573503766558) (lf 1433647) (lf 1433647)) (node (lf 120410953392339) (lf 1157540562351046668) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528440393785) (lf 7748371178268217606156) (lf 66528440393785) (lf 66528440393785)) (node (lf 1080943082922598416) (lf 115455969345586) (lf 1080943082922598416) (lf 1080943082922598416))))) (node (node (node (node (lf 40134926016521) (lf 783713199668355102) (lf 1108013059601694824) (lf 40134926016521)) (node (lf 11879702673) (lf 7527091329569755938856) (lf 11879702673) (lf 11879702673)) (node (lf 52232641470487) (lf 88520215904270) (lf 52232641470487) (lf 52232641470487)) (node (lf 1702428837122097210) (lf 8560181039900245147660) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 792721505079378060) (lf 1144027563506122787) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1531963) (lf 9298276001523035996206) (lf 1531963) (lf 1531963)) (node (lf 14832853197) (lf 1157559255659610148) (lf 14832853197) (lf 14832853197)) (node (lf 3326217) (lf 945833994321805326) (lf 3326217) (lf 3326217))) (node (node (lf 8117414157133615939724) (lf 7895909108658213191704) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548449) (lf 9298077857433082495048) (lf 1548449) (lf 1548449)) (node (lf 16577781927) (lf 639588113840177160) (lf 16577781927) (lf 16577781927)) (node (lf 3359035) (lf 1126035154961088534) (lf 3359035) (lf 3359035))) (node (node (lf 1035927981531660455) (lf 7822257242551085383708) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 893005) (lf 9372081032898448162936) (lf 893005) (lf 893005)) (node (lf 1675407238955171892) (lf 108858899480584) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3285391) (lf 8560235096289913225252) (lf 3285391) (lf 3285391)))) (node (node (node (lf 42334217805837) (lf 954855485616750627) (lf 42334217805837) (lf 42334217805837)) (node (lf 93091568025198314593337380) (lf 8855355982071061905448) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568621101254) (lf 17247387670) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 114852675792889672658419772) (lf 78068681195534) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 30238650343447) (lf 7526956208386795044880) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107771) (lf 7896107283534492270646) (lf 8389107771) (lf 8389107771)) (node (lf 8523603999) (lf 1107976778603741222) (lf 8523603999) (lf 8523603999)) (node (lf 3277079) (lf 891797393312530454) (lf 3277079) (lf 3277079))) (node (node (lf 8191210140627843104910) (lf 7527046284777389129752) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 21743960140) (lf 9298086866831360507980) (lf 21743960140) (lf 21743960140)) (node (lf 136905372803241) (lf 891790796242665480) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162439) (lf 9076545766473557393434) (lf 3162439) (lf 3162439))) (node (node (lf 128104447402149) (lf 9372026939125384740892) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302181903) (lf 88521021014024) (lf 5302181903) (lf 5302181903)) (node (lf 2023543) (lf 7748272099076415275020) (lf 2023543) (lf 2023543)) (node (lf 3449251) (lf 1125991174495420454) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7527046286980976582788) (lf 963869282075574307) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 65424633258023) (lf 7600977387255553949740) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564368537) (lf 1157515274522755098) (lf 14564368537) (lf 14564368537)) (node (lf 9445881521099733975230) (lf 9076491716680959082510) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1269787) (lf 7379454313390888255504) (lf 1269787) (lf 1269787)) (node (lf 16980091037) (lf 9150548930943806783542) (lf 16980091037) (lf 16980091037)) (node (lf 106390194915959185433296928) (lf 141304022384690) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490077) (lf 91262820859926) (lf 3490077) (lf 3490077))) (node (node (lf 10773132750418941878306) (lf 9372026936926361485336) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 7896134315035445444742) (lf 9372062994310682837068) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1639378441399271468) (lf 137447140933640) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3277139) (lf 945840591391571994) (lf 3277139) (lf 3277139))) (node (node (lf 1417261) (lf 7896026205547059920926) (lf 1417261) (lf 1417261)) (node (lf 16174948559) (lf 1157503178955145228) (lf 16174948559) (lf 16174948559)) (node (lf 140204310323415) (lf 6051225687487578062860) (lf 140204310323415) (lf 140204310323415)) (node (lf 113262784528419) (lf 1098969576329019430) (lf 113262784528419) (lf 113262784528419)))) (node (node (node (lf 113810124972175) (lf 1117002666804314147) (lf 113810124972175) (lf 113810124972175)) (node (lf 8120639543) (lf 8855337970971087274030) (lf 8120639543) (lf 8120639543)) (node (lf 138003407855771) (lf 1157560354500165658) (lf 138003407855771) (lf 138003407855771)) (node (lf 3227907) (lf 9002758783581515202574) (lf 3227907) (lf 3227907))) (node (node (lf 981886983952629915) (lf 7896107262643771342864) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819292319) (lf 7896134307331279798330) (lf 12819292319) (lf 12819292319)) (node (lf 2900002) (lf 1157562557281550418) (lf 2900002) (lf 2900002)) (node (lf 3326247) (lf 1044943972181000214) (lf 3326247) (lf 3326247))) (node (node (lf 1026919682631049348) (lf 6715371533333206204444) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 127557845983430) (lf 9372026969911710318676) (lf 127557845983430) (lf 127557845983430)) (node (lf 140753663295664) (lf 91262820859912) (lf 140753663295664) (lf 140753663295664)) (node (lf 3260771) (lf 7748380198661611896868) (lf 3260771) (lf 3260771))) (node (node (lf 12819226791) (lf 9371873817837565493278) (lf 12819226791) (lf 12819226791)) (node (lf 1089990970819895490) (lf 88520082161676) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 136905775554793) (lf 9076536751577721241612) (lf 136905775554793) (lf 136905775554793)) (node (lf 783709901133471768) (lf 1108013059601662002) (lf 783709901133471768) (lf 783709901133471768)))))))
set_option maxRecDepth 524288 in
private def p31915 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x126c088515d8676456e27f873322b31f143bc5157a12607d28aac321063208c415a50cf8b1a433a8a9c031072145461dc8cf2a29f0fd4001875f0f3e1a0a8a6c4f909ea0e0a34cc7c50d31452e851818aa29302bc07e50cf8ce219bc313847f04611bfe37f90cf0691451e12e9024a28b088c0b381c885d71114335827f05d6171418785fb224e1ca28a1c33106c945061f1837a827f0c64273813ea27f137c32b87d50ed544f638c8242a27714440be45818cea0fa42c051398cea160289bc727061d44d62b9856ca26707240e9851b034944c60c78206a25f059c0e950f38bd243cc2f3850b0b16002c1aa8438a25b43cc2f245e98bd2141c2f6512b8b121792894c6970eed449e34887bca203137c36c87cf0ed9042e880810a895b053c2568053023d1d963e787648ee71a543b984dea24b0d4400c47d58fae1f5235dc7c70d75448e2378fa4a243074400b8380a23f118430650f9802e43e2368c7b30da1447600b837aa237059c0fa51198a86183a88bcbeb17d20cba88ac2f503b9444e25284169947328c652832ea223054487a84f5065d443e08882430db644363df871aa217162428651098b0a1432883c167220b0b5412851038a361432880c6df061e1a5439650ff802e002a87ec245037a05f287dc0b521ee302a87cc521034943de22f90f582a20372879c5090a3e1474878c019001543be342875ca1db40bc3a750eb8f661ab2874c39700ad1c7e3eb871e86bb0cc41ae50e78f9e1e8a872c7b30f91438e0f78054a1c3144c286478d8f8a1e3286fc6790f1a156286ec24f02fd28c68518186945f1dec27f46bf8f3e1afa515c6750ce628c45158527145d41de2c59076a1b71da43a3467f8cfe000a86cd0790de9431e33a8673218d435e00186878d121a1a86ac39520960d1a346c68d0dfd434e37f90d18696433e34687488d9f048c07880750d9e1aae3e386aaa19b0eec82f502582ae40940c550cb8846315a864c42518852b9e33a86730a5614b457350c78a5614b45c350c5884241461a583f50e821f1c3ad46858f661d42118c1570ce219bc118862b0c4e16142c4858d20a2336466e8ccf080e1a1427f50c3867e42e639986790cef19dc00146858efe1a143af90b907e1414614f9050a18307bc0bf508d82ae423285fc265187d319e2378c66a17b04f44f246f38d1a1bca85dc407215d42e62128c3ea16f411c3ac50ada15a0fd2820c00320820592118c4ef09ce08c4241503f8ace158c56947618a0e14040ab86730ce21d841fa83f30832100c2d990b7207e08da84ec157213942de339866f04a6097c2f48d168ec3141c28081570ce619c43b086890e2608dc11a825d047216d462950b58b2a164c11a909f07e542ce3b48760a07f1c44342877f207d42c601e8c02a15b42b427f50af89fe0fcc856c77f21571e7c3af50a9802205fa853c20703b9429633a86730cde2bbc573856115a9428e27f86f70f8e1dea850c3f5046e427e3b087690e2542760fc818aa137101c68b5051a136055c83642318302055c338866f0b1a18a414f823120ee4144836909b84be421a847c1af0311420e0ab825f20db13fc8368236a0ef19cc3378327063209b42f342318462414666b8c67006611940ab8be3873e4152118c58d0ce219bc314818108ca41dc14f90512106055c118825d17c508c611882390b1a19c4337862908ca41dc14f90510a02055c008908ea13300cc82a508f82fa069c0c490258dee19f438682369817004405e42318b1a19c4337862908ca41dc2778181053e41448418321065a047c1188c0a97c71194812803317c5302e27a832d064e004406e80b697c72f8c1d290548463119483b8181053e4144841833307ee424c277801106420cb408f8501053e4254847817b03aa08c484b90988463055c28e801506b6302c12f907b046142660c086730cde0c9c18c852304da17a284bc5010cea19cc27c84f50a320dec2a7509589ea0cb419380dd0169424e008800aa12340bc386508f8472069c0b3908f03b1302e27784f9075e30bc60583bd03f20e94541508f853e055c0fb81870dee19f43868234a10f097462b5083866613e427783a921054146280815720e2421c83d90511a2e423612f8236a0a3060433a84f909ce0cac193851d0a2e0f1467581cb20a234141dc8573148d422e34290898efe13fa843c4ff0efe1a14388839f20ea41540198c5ea0ff1c2c83cc7c50dd141de14f83330302055c83c9077072e41fc84190858742300a841c32b0632003c0f7805903b2081c840c079001541fe2808c9d20e2343483ed07520f741b427f5079806631da83bc15720a941d611e82348d431f143505073a0621d42838c6730ce210442d9506f846a41b63bf906b8f3e1c42834c01103e9419e3d9867ea0cb171c55050638b8e41862e28b76a0bb00cc82e505fa09e0e5282ec4ff07721e0482dc39520b31da43aa5057873e0e4a82ad04f0725414e00a800aa0a3327c0d78d04a09f1a043a8504d8696412e81c874ea0931d34823c7c50e654116339866f08661792821c00320831ba43e28676a07f055c27f503d89fe0d2c81dc77b20731f1c3a046818d0240de3be84fea06b10e42f250338aaa155c5c950318f661df2817c7c70ded40b61dc834aa057055c0c5502982b208c2813c1590465409623f8c34a04713e427a834d06f1) (ReplayFast.packedGroup 6 0x19cc38885110cea15143afc36706751c46339866f16be19c45b0867516b6340c2a98a690e22144c0b98d050b2a2ab2388c66f0ce22d8468188910ce62d7c4cd8d050b2a18cc2c98d0b14b616342c48cf519a6341c84587110ebe08cc2e283f094b719c43378629053e13fc8378cd294531c4411a499b8ce219cc4cd916093cb1de427f499b8b2219bc3388b611a06056c3398b5f0b0a161c685824f0c6e2ab419c8403050633d4332833f04861ccc38c86790d1e1d643dd83f1088a17f24a6c4ff20e60e4247ad16502c121c634987a68f47004c050476595fa185c5aa464588a245aa02fc10503be154c01c805f1805153e2a785010a9916f65e4836b17a116de3d4874a867316f428185b682670cac095c32703a1014633a86730ce219bc3328af115d62bbc0288ac507ae1134293812b129a0524144876514b6084c2a9857b0f4a1a4436380d9026600d4337812b129a014456284f9065a0cac00e80a311e904ce337867515d6014456283d70ce62bbc293867115e21d9452d85530cca084c2bd87a70d261dc439587a50d221b1c3d1868f0db219146868595154e04ac4a6828902920ce422680b101aa04cc4cd47658cde04ac4a683390cea2bac3398aef00a22b14293867115e221c427c832d06560c9c19089e50b2a2a9c3b28acd0aa2340c89e81f5016602c4897800b00ae00840508a290026451289ec6750ce605cc0b3854ea25f19bc33a8aeb0ce22bc42a88bd48ecb19bc3398aef02562534144814900a22b14226867515d60f5c3b28ae3006a014c026899b11ea08648b786b10d661ad434786910d261b64363872b0ee204cc06b4ae389f22b6e27783b293cb19bc095894d0c8a19d4575867115e213e42778d0d0aa22b343b28ae307651d96337812b129a0144562801d0eca23d2095c3390cde19d4575867315de01445628527089a19c4578866506560c8456d89e50156029c553899b058a0a0c2fe812b0f7607d4347815b2279279619c866f0ce62bbc33889e515e12b6e32283390cde19d4575867315de19c45788a5b0aa634344f2c59513c9191619c866f0cea2bac3398aef00a22b1429383d70ce22bc4332859115b6143c2a285070b6a44bc52d82130aa60b242bd87a30d1e1f34322849b0162266a897cadb0a1e19cc338867500a2151428385b50a36153c193914495c700d4337867515d619cc5778051158a149c22683d70cca0a242fe87bd0d2204ac0a486b31336012447a8219013104ae01a866f0cea2bac3398aef00a22b14293844d0ce22bc4332916b0256154447a804d15992b6e2c883390cde19d4575867315de01445628527089a19c457884f909de340c2a9855114b62b341d98035009a014c47a899b02560a24141894d13cb02ac55343398ce219bc578867315de2b6c2c9867515d60144562852709f213d42778327066a2b341d980350672060c686855314b6013402988f5133645d48bf433989de13e4337867115e219d45758051158a0cd456683b3006a19cc577852706560c9c681855314b6013402988f5133645fc1438283145244bc55341838cea19cc338850f0b66141c2a240518cde21bc3398aef0cea2bac3388af109f213d40288acd0aa2060c56d85931a1a0e0c1bd85190a1e151c2de81a70472335c119870b049e19e464e86e902c5060e337867515d619c45788051159a154427c84f5065a0cac1bd81830672028c60188f5007645ec057899a8673003427a84f906f645ec0c1c66f0cea2bac3388af100a22b342a884e7065a0cac1938321063200541aa81412222313c57189e501822532028d1790cde21c427c84f509de0cb4195832706420c640288a2922820ecc006800b002a028488888f500362532028c4f909ea45f402891771a1a0e5c27c84ef1a0614ec19c818307650ce61b3866f10de19cc33885bd0472335c119870b0cf21ccc19d418380a2069c1cb836709ea100c8a083390e661cd433c867d0dea1a6c0c1866f10e22b66006800a830745e41b3866f10de005400b8351004a30ac65c8ad900da060a8bbc66f0ce62bbc3388af110e213e427a84ef065a0cac19385930b2a2b6c553914101620ecc006800b002a005c050914500a90146337867315de19d4575867115e221c427c84f509de0c9c2a9917714b61d9447a83b307060dec01a805100a614944cd91830256165455390ff2289460e337867315de21c42228ae323030d54005412b8ce219bc57882cb093619d457583d90432052c3398aef0cca0cb4095517f8ce219bc57882cb093619d457583d90432052c3398aef0cca0cb42c98449025717f43dd87bd0d1e1a4436c86b30ede043c04a84df01be04ac030813f13c945f62928382a2f719bc438800aa17b026435986910d8e0362099c6710cde2bc433284e7065a0c6424d82cb09be043c187813301be42f28bcc66f0cea2bac3388af109f213bc5ea85530aa2296c56683b3006a013402988f51336052c10c849b059645bc358868f0db204428bbc66f0ce62bbc27a832722eb0a2487a894ca2df00d402688f5029645ba8b9c33d22e3411c39f516f87b202628b6c21907b215ea8b5c2cb093617f432287bb22d31f3c3e6476589f20cb41958764a12f425c2a34765809a028a204c5930892124c2fe84090eca1eea8b3c58720e1459637891638ed21cea366c6970d99458612785b4a2bf)) (q (ReplayFast.packedGroup 6 0x28c0fa891314ea00f42aa8c0281570014195832706420c640559111016d02ae00280ab212904c633a866f026109fe195832706420c6488840ab882200142c8805f0ce619bc27a84e706560c9c18c824f0b6202ac2d18409002e004c21c912d04e2014413f86db03a509fe27a84f906f619d4339866f0cca153c12185510e3609fc3bc8a3d135e19144aa47798a4e16f4395c36d19c91c6e33a867309ea13e41bd854f0cde2cd44b08a55004216f2204c6750ce613e427a832b064e0724204909707051026193832b039219d4339866f0a9e090c2a88409166a258452a852b04251026193832b0392090c33a86730a9e19bc3328409147a26bc4aa82870c8b14a43224409864e0cac0e4866f0cca11342938c99196a2f440d68987127a0a248b542438cea19cc2a7866f1736257c5298b330a5a084e0108bd082db33748438cc0826315442ab8a7280bf19d4339866f1126017c121871b02da04c4287800b212e13e427a832b064e102402b8183223a07220c1c50f0cea19cc33881830a8a02c410946db8cea19cc27c84f506560c9c0e4837b0a361512235c327063209c2204c4f9065a0cac19387a3039104c633a866f16b619c45b081310aa6090c292805f112219cc5af8665064e0c841288aad0b2a0a0c64f86db034e11ac1f6840911ea0cfa235c6730cde2d7c3388b6100be0c9c1908251155a16545d68283058a05b401a82430a4a199427a84ef09ce33e42358b4f088a17f43dd868f0db21f3420b8b4909260fbc088864116aa26d43088113090911ae20c86730cde2d7c3388b6100be0c9c1908251155a165467c86db034e2eb464f8283058a19d45ad81310aa6090c29288910cca13d427784171692058422484930dd21bc42fe86790d121eec3de87590e761a3c34883f506761f343b783d70c8211ac26f46db8cde19cc33a82430a9e0d9c19d87330cf21de444884fe8c7b0cfc8b28162826304c438d866f0db504c631e8013026118f65ea805f193a19bc1958327148504c612185250cea19bc5ad84f906560cb40508909043219941ec857b0f4e1a4c3b8872b0f4a1a443de8c2b175619cc5af867116c2139c19383210632313c888814112b627ec2288289026204bc2fe84df0c7a0c3a0b6c71b00be19d43378b5b0ce22d84190832b03ea29a42a9816d1212224c0058c03193a0c9c5ea80931856004c521c1c9197206b45214afd8402068238dc05f0cde19c45b0867516b60cac190871b001a07d4534855317a91ae634b86b88e370034193832b00be19bc38d8a43039200143388b610cea2d6c27c84ef065a0c840fa80a314d224242a98c030072024c4da8c2b023e08040eb80f3010d1c6e02f866f0ce22d8433a8b5b09f20cb41958321001a07d40518a691212154c64e8c0302ba00e455680ad1369090e02f82430cde224c190832b03ea0034005867316be19d45ad871b148614a45d48217050e00d43388b610cca13e41968afd01be044c4da80570596042c3d18cd3064e0c6465a8259164309b40284afd8ce619bc5af867516b61c6c521852919a631cc5908cb50462455468582a315f92c86339866f16be19d45ad871b148614a463984e7065a0c640098c4b027a309c09189fa8e4f006c5e8471b80be1c66195832703a51b6e449800a8487017c337867316be19c45b0867516b60cac1938a690aa6340c29481d31485017e337867316be19c45b0867516b6017c0078243148614a436d8a6902f6154c2888d028e0b40ec27f46db83de017a109c5070b69079e10985530592079c2bd90e70e09090e02f800f0cde19cc5af867116c2090c2ca8593155a2d240b380b100b9090e02f800f006a056c339866f16be19c45b0824312121b6c4da805d09360b2c0b38aad0506051c88746db80be003c337867116c219d45ad804914d2154c68686b18a264372121c66f0ce22d8433a8b5b0486059c5348553049e3432121c6750cde2d6c1ec82190296017c01a815b0ce62d7c3388b610cca2ab416282831642256c12187190e361a3c34886b10e4e1b6c04a830f1792457c4da4bc980c219cc338866f065a044c053813f067227ec0948c7a964319cc3378b5f08a20a0c3388b61058a19d45ad83d90432052c02f803502b61994273832d0632090c38c868f0d621b14393809501aa0c3c030812f028227ea02fc05f0ce619bc5af867516b6149c590852522992a9e27c84f506560c9c8904711802e074211fc513049e42a20b6c4f9065a0cac051405f8ce619bc5af867116c219d45ad823f155a05b4388816700be29a44da85531a1a02c42c98b488e231c4433788910ce62d7c3388b610cea153c1b38aa715df164c4cdc99b09fd2bae338866f19ae32a43198cdf0c520acc1184aa78e2219d428886730a8e05b45538cd882db19bc11f824f1559017e337823f155a19c45b0867516b613e4196832b02ce05b453480a300be2422562c5110cea19cc28d81bf0a8d08fe339866f0ce208e43888511112219d411f85b50a0e151427f8367047219c433983390806266e3bc86790e660cda11fc66f0ce22d843398b5f05060b142ca82390e2214440ad88910cca2b1411f87190d1e1eec2fe844d1642004427f817d0a6e266a562c7110ce619bc5af867116c216544488aa7133613fa553c3270632146c28b8cbd1a2e09bc52dc25f00a1266e3bc86790e66) (ReplayFast.packedGroup 6 0x19e45598595009201e4603805f074e3432055c05f009219d43378a73015642c226cc0490ce219bc33a8b9d0ce62e6c27c832d06560c9c190831901464444487895f09b2017c01d8bb50036294c03c8c070b2a2acc33c86958156300a33cc32b0642446a26cc4f900922b6a256c3f30eb219e4399833e892f0c9c18c826d0a3e09c21c2cc730be631fa186c7a90e050b1600681ef02f5090e3df86c683071ca41874049801a012433786751169012e19583192261012633786730cea2e6c13f895f0512114401a8671173a0c9c190804b061a0b2c16282c9137e2acc5398113095a012402f890f07aa1a4400e801b1666294c553914502ce14ec00b86da809719bc3398675173609fc4af828908a200d43388b9d0cca0cb41c284d90936124c24b89bf16fe017c08980b100a6012c5598a73121e16541088183027e284412185fd0a4a1a4400e801b16662a9c5294691829242f2347c6c70f7e1aca121c1490f7a1f0434886950d661ca43658095061e04bc06a41838ce219bc33a8b9d0ce62e6c0588ab30b2a257c27a8015002645041218b33030600745eb43858cde19cc33a8b9b04fe257c14484510cca0e1400a80130486149434785fb0bfa16fc2c886c511851a3e33786730cea2e6c13f895f051211440a480350ce22e74273832d064e0c643dd87c10d1e1a5436c86cb0e5603544df8113027a284405f8b208f9b2dfc0588ab2848713e427a832b064e07441c082428d8b19d433784f509ce0c9c18c843f04ea2e2c0618050870b19bc33a827f12be13e427a84ef09ce0cb418c814114221b140608b8b12120f1c21c8b750f9a24f41fb8b9507520e1402f493d800a09fc338866f0cea2e743398b9b16fe02dc2c9811318f6048c61647cd89f213bc1d480788d8b19bc3398675173609fc4af828908a2052401a8671173a199427784e701aa230c36285910d1e1b643e6872b0c8226fc3088113090e30d42398b94921319d433784f9065a0cac1ac835516ea0284599890f003a01ac5dc48c38cde19cc33a8b9b04fe257c1448451029200d43388b9d18a603542c985950d8a2dfc559868f01621b6439589be916b22d40054893828e039425b87d7a202043a3d8c7750d951e9e1dc8ce48edf004c005472b85960442393c69502921b2c06c42138cea19bc393852704251c9e33a866f11862cca370c5290e4d1ad636387bf0edd1a4e34986b48d131f5c370467d8cfa1d041a346838f8e1ec2322c15502b23232119c1590ce619c433785830bca179c2da841904a608e41f8909f0465029e3418002814b0984028407980be01e432285bd09ea13e41bd80a70c8a19cc338832b064e02940e9824f0a260ce42da84110b061a222dec5bd06e21caa344c4e709ea10dc33780a7165e339c67b84211a21191627a84f906f619d433986710a1e153c2a286db0a0e4582053c6750ce219bc59b8551166501e633a86730662029c28785190a8e15141b380790c8904c602b8091004902ae33a86710cde04c40558b9c80f3143c03c86730ce21a242da85b30e7702cc0054689834e01e402f86890472093c39d8ad90ef30cac19081f50262102239dc15906560c8464e81630dd219e43858235053e002c0ed800d03e91a262c38585034e01e433986710672100c3448cf71a2a0cf439986790eb21c6e23683f28d13056402f86750ce219bc1d38779067a1cec34486f10e3605823bccad921262faa322c0790c8a017a38dc5550aae2e72322ccd7074e2b645f840a780f2017c195832706420c6488880a6814b13e427a83830cea19cc33780a51a062e6c59982138a5a294a0c9c51302f9029e27c84f507060cc4339867109ce0cac19380a703a6074412785130a420ce42da83630822160c21d40a789f213d41c186730ce219bc12180a50aa22e7c59b896314ae149c10940a589f213d41c186730cde340c5ea837111862cd203cc05f0cde13e427a832b064e01e43d3864507060294053801703a2090c2a88d0317aa32e40d883711479029e03c80a50c8a1e9c02f832b064e029c38d824f03a5029e004864500f2029405387a700be19cc33884f509ce0cb4195832706320ce4208871b03a607440cb81930a26004c2868051087205042c18893073e344238dc4f909ea0e0c33782430e3615443bc8d03118714a451e40a789f213d41c188c3121102963398671014e029419c490989f213d41c186750ce619bc4af89610ef22552461c6730cde13e427a832d06560c9c00a80170142074487a88c3048624f44b089550a52007c5e8464580f21e9c02f86730cde13e427a84e7065a0c9c18c850f030619141bd83550b06005400b8275028243d4028816d112625842e2895c912719d43378909140a2e2c05f8892921319d4339866f0b8a030c5cd88938aa2313a3d3c6710cde13e427a84e7065a0cac19383190f4e005400b80a1028243d44898a1312c622440c1912506aa2de45c7806b01823042448c6710cde19cc5cf8675173a13e427a8383166e149c00e8bd08f4f19c43378673173e19d45ce84f909ea0dec0c18779166d1e8e33986710cde2e7c2e28b8e8c8b19cc33885b5016216ca055c55514e901e60558005064e01e412790fa80f3001402f807900ae102203cc6710cde19d45ce84f9065a0cac050807900f62a8c2b28b78881319c43378675173a13e4196832b0642))) (q (q (ReplayFast.packedGroup 6 0x1f1c3cc495b8a4e293a4aac25f199d24265c1861517091e0e3c184fe91eb2e64528852d1661230e27c84f506f122ee65c8d1104be335a45cc67100a22ae43098abc9123186430b804c8f7b1e945b7861516d91ea61dc8ce68f4b19c43378b01160a184c58147a38ce2017c57d861315ed1de627c84e70a420f122b2c5670aca01223a5c15714611cae33a866f13fe27f42b189d28e072d4c5a8855314c51bfe02f86750ce22cec2b08a5f0aa62cfa373ca7d1652158c59246ad824601d400190670d591b1e0a3828501b116862d085ad0a1915ee33682170a5615ea362c56d072241643d046b794f2419454c437f87d608b4050437d86fa13cc1bf46b585be191a1e3c3db078d1ace33882970b4e182a321c2cb0c851a5619183130d891266008913a8223052c01d8499022114de2c3833308220ffa03cc28908a2137c35a80d4809b19bc33884f906560cb403c80a31226052c3398b9f09ea0c9c06e89630512114429b87bf0d8e013459b801d01b101363378671065a0c9c27a80dd12c614dc3df86c709f20cac03c80a3122619cc5cf84510512052c0268a5700360362026c66f0ce213e4195832d00f2028c489832709ea03744b1889106f6146402680150ce62e7c33284510512149429b87bf0f7a17ec2df88bb212600541958327063207241008271034914de337867109f20cac19680790146244c448852500920f6410c814b009a018433284f509de1acc3d2809722da007400d8b3714ae0ecc1bd8b610a6e00543bc81690d6d01e6338866f11760034005804d0ce219bc33a8673065a13e427a84e706560c9c00a801306f6037459b89630b7a153c0e485110a8a145c21f80788b47162431445378cde19c45b08a75007a1a52204c6ff031109fe10081dc809b19c4337832d09f20cac02680a1122502a628e85a2809b013439584030dce09fc60c86710cde22e400680a9015e2ee45ef89631382007400d803911ea0cf2026c04d04fe30b437386710cde19cc5cf832706422e042cb8251156909fe19684f5064e0374373804d09ea13bc193832104fe105c128874a84ff19c433789630cde19c427c832b065a102413f85370142244c273832706320504509806900d62a8c5bc834d171e1ac40608703177a2bc400d8275031a295a3a5c66f0ce22ad427c832b065a0284489804d0ce62e7c5c0859717ae024c60385f7801a02ea29bc6710cde0cb427a832711861b9c338866f0ce62e7c024832d09f20cac19380a103a614da13fc909009219c43378673173e2cdc2938bd10ce6102428c827f0ce219bc45d836300922cdc1eb8b9f089a0d0429383730e961ea4364804d065a13d427383270632050450981450f4610cc5eb80dd17b2258c2fb80d8921319c43378b37065a13e427a832b064e0284489801d118703744b146b18b161ac23d1c04d17ae19c433784f509de2f3420b840717011cce14381b88dcf19c433780110dcd168e2c5904488131ccc337867109f213d41bd8409166e16f456285a2881313e4338866f09de0ecc2048b608e6709fc338866f11762b622d1c4f909ce0cac18c85a28d6f19c433786b68e5719c433786e784fe1ade45d800a8b470f3410386b684ff19c4337827f166e0cb427c84f509ce0cac19383190142244c2d1801701ba05044b18a13003a2ee403482071545168e2d184f9065609fc33a867309ce0c642a783cd22621ade338866f16f201242b28aa28b4719bc33885a304ff1b9c338866f04fe2de22d8c7750d6d09fe00286710cde012433984f509ce0cac18c85651546081c13f8199002e258c57890f30b611b9e27c84e706a20f32370c21907b20252358c6730cde145c2f240798ce219bc193831900f116c621f87028a6f244c3708a5680f309c429b404d8ce219bc45d88c3009a19c4337832d09f20cac19380050d6201e400b80150392028448989090a1e1cca03cc6710cde13e427a80790a1e0de42d1c5bd166d01e633785a30ce613d4273907100f210e42f484970bc9168e2c3858300f3139c27a8079086e19c433783270632168a03cc6710cde0cb4273831900f1168e1388af104fe1caa29bc70315e101e600a87a312a9013602686e680a7160c28785170a19013603c80490cde19c4026891307b20864029800d006a19cc5cf88bb04fe258c05a80b7051211442d885a30d22006c00e889114ae2cdc29b850c92ab0504509493d89f2139c1e5490f89f213bc1d449098ce219bc3398b9f00920cb427a832b064e005c0e580dd14ae1b844b148c395b21b9a3d1c6710cde19cc5cf84f509ce0c9c18c843b04e22e3c02885c5018a315a34ac69500bd1c0e338866f0f461c0c5c742338466100c2d946df8eea1b7a45accdd214233f23e6c5830a190d9619884f909ea0d941af87bb8a320e0a399c6750ce614642a3472b8f462e3c4b187038186315a373cae300f11b662b98cb88cf319e44de89ab01da25f233cc67913da039458a46cb8ce219bc2c286288d8b148410346978d2e1b9a33cc0eb01c6283226cccb51a0e02ae12f8cd28093012427780ab09f20eca056c6730ce202b40578338815719bc33a84f906560cb402480a3121e136427a832700f22f5c0558a53003643d44af44d98cde19d426c89bf0ce22e743398b9b0b2616543e640ab8cde19d427c832b065a0124051890f015619c45ce86731736) (ReplayFast.packedGroup 6 0x7e44848d070d6e094c8a54747864e0c6465a8cc10426171c13789b482571d8428e84f509ce10ec095836500c21d8429083190656081c33a866f0aca2862095c7610e8e0cac290851902551d1e1b280610ec2148418c832b040e147427a84e706ae10ec4af435786ca018429083190656081c28e8519064e0d3c1ab8747196a341c0fc826f0d6d1d8627385070ce219bc27787610c52189c1598482942b0efc6724a058cea19cc338866f15fe2d945b58b6716d2291429486151a151dfe5248b6a8ec31d8428f89bf09ea139c3b0851f086e146c3bf819b0322230c502874714211dfe27a84e70ec2147c21b84f906ca01841e683bd12bd1d863bf8760921319cc50a46e780c20c64195820709ce13e41e686750ce632d450d86e70426261c2b18908930f19d433989868ec30d9403083190656081c27384f9079a0c9c13784f5086e19cc338866f03ba0a7c54b8a25153629cc3bc83bf02ae07e435b8a9515222a4c66e876119f92a5e1b2806106320cac10381dd05662a5c8aa8a1a9537018418c832b040e139c27c83cd09ea10dc51283bf12bd26ae33a867313551de667987791a3929ce5398cc094d719d43388b6516d2154c5354a978a0e19c43378627056611948aa8cad159e330251ac15919a5286e1df8cac94332a5c2b08a9a942b286451a8a1b0a4e2852539ccad084232c23a3c6730e8e29ca567d0c5196127f62948d0292fb1934319804c92b718cc6754779884233fa3a3c67312fa431c4ad43658a0e19c433783650a421d1c3148627056611943bc8c23184230540ac905c8ef30d9400982010e8e19bc28386710c520acc19684e706321de44fe4ac382b208da3a3c31906ca147c193827106ca1d1c10081d90a12004c005851b06560c9c0ce8ac182d2074a3a3c3650a3e146c6188c27185e19343a3804894e725f45968529146d289e0b286e989fe4564374463d82aa18f21b2c5070ce219bc2de851d06ca18a445cc2b3046232a40ac907b1952056414f8ac086cb16f428e8519144e005409988b906ca1e6618c832704de1e621b2c34f06c922e628e8319064e09bc28c83530f3305b453989b514211d1e2b98c2a815719340288213015632d2387c8b9112219c402888b90c2a2b9236cc6750ce201243098b728b7b141c338866f0e8e18a431382b308ca08c4631870f0a2e230c65a8cad09f2139c1e283b900660e543a787c70f3216f40fb86d90ad91d460ac829f13fd1c3e33785070ce218a4159823118c6189c232829f1952056465683b900660e543a887b30e1e2b060b68236957b11941fa4abb869615b453f8742956b13fc3bd87c70e822ace1b58348955b18cc27f861f21ca1df22dec5bd0dcd19f627f877b06d619f2551c57319cd2a662b185611519011602281f4951b434c81546e78cea19bc3734a818ce219bc5b48b6b0c262d8a3e4c6710cde1f244488b0d0c262c2a53fc7b30f3529f68a88d1d19fe320c23790c494f301442b08adc949b154402f4a31806628ae2398394921314b45b847c98ce219bc4848b088d03188434087c88e8f25843a3877e9453056483648f582ae069c518477f8ce619bc27a84e714991d1e28b8747195a339466684970266230c4da825d18851d1e28b85070a0219cc338866f0266230c24b85e914e61d1c53c8cb519520564515829f0db223d465c863309fe32f43bf85b50f3e08e45144a198cea19cc50c4a2b8266230c65a86d9145529e646181330a0e140453c8cd319ae15cc47a8aeb22ce336253cc8c30266140412e8c4b189e15cc47a863322ce314a53bc573189d1d1e20c89b5196a334c0ab8747053e409411b856514eb434438a4a73998a342c52b89b494d30a8c6394a5f83161a1e00186870df9296e2b98cd694af337c12e8c5a8e8f014420c81dd03ee19d4338815703161bf43b4874706960d242b0836715762ba430a8d0b026626d23b0c6130ec125865128319064e09bc27c84e702da01441e28a570c9a258252bc319064e09bc0b680510ce234746608cdd0772294430a8ad69487055c8a54a2586320c9c1378cf319de32b45128ccc947b13fc00186870f0126fe4df8a4319dd26fe4df8a3c94ab27fc2f44a518cea2942529cb771522158c5b8495f8cea19bc4af8a8c94a3409481f8050944f289c6184a4f83ee4092526c497087217a2524cacf0b862d9a523c6750ce62e1c2e18adc9487432467049bf8842109c623497d8cea25f20b6c9bf187605b41308ca89457084c33a867311ea18545158b170a5a2bd247ac6750ce619c447a4a3da19633f2502c4e709ea10fc33a8cf31a16347462d8427140a25f652690c71655084e339866f0092084c4be852b166928d6294852b1501286654e8a190a5a29fa513c319064e09bc60e8c2f184228963268a5a942302946834761a16a1d82502c5731a2927fe129906c93fb04f404749fb883240f24e9c34b00061d043e3867a936b19d433989b515ce2b042948ac2937f05b412f90be89b332d426c902519a526d633a8673144a289c2938a1c935f428c0c449ab95ba288c2948ade930f291c5248527146925f6339866f042629523d3c7a712c719342b74961a2a2337c67984f509ce10fc62d842704c22b3a35bc6730cde1ada052cc4b19a61934052495f96d6158c5b246b78d6e257c2e185c114ed257e33786730d6e01442e28a9a92bb)) (q (ReplayFast.packedGroup 6 0x32c41038c1d077e077414f88a7083225562369050914f0564339866f14a908de12988a719fe337c62d8159084608da453c253145219c43378ccf187e108c828834b0e821f1c3bd84ff114e184c45446e791720294339866f09ea139c195832712aa080400981a103b210e42f2850b0dcd25562f688b89187230c28648b9917204cc338866f09f213d427383c511e625543e483b913f61634313846513e610fc4fe49fb9a3a337c0ac89fb13fb0c9c18c89e384e204fa4aac133117223cc27c84e7078a19c433784f5086e1f241dc895513c60acc315846508d604fc4f9ccdd185e0564018905e93c722e409988f30f920ee44f18cdd19fa30bc63f8159006211bc82f49e3917213e427383c5026623cc1dc89550cde19c427784830c560a7c27a8437027e094c4f184211452333a4f1c6750ce62d9c4af8b65031a07545228a6b13f9261e27384ef090613d421b8327063209c44df813f16c633f42378c7e92ab13d427384370cea19cc68e8d0b0ef204fc5b3895f16ca14a40c68a449203063450248f389f2139c1e286710cde13d41938319198233141dc826f1952056409f84370b1a189c232847f09fe318c3c0877f8066416a09fc13f0ce619bc3bf48c3814a080400988c3034122e627384f5087e04cc27c84e7078a23cc3e483b90f7a0c9c18c82711422240409f8cdd02b200c4827839511721b623dec66f16d6193461780310f7922e62b988b91a2124066178427182123ce339866f09f213d465a8cc10c9a0ee40248b770a4e0de459447bd95020d2c23287bc91870cac193820103b205ac0e947c9814a0c9c18c82710f491e9e4df87a68f7b412c1ca47a789f2139c1e283b915011e96100801303491e6615981dc8e5708c453e46818c9a1a02099c181014a04cc83b85ec8e1f08c4371c2b30b4719c433785a288e31e9444884708d5f0ccc28644718ce219bc3de413388e20604867813311861e6226cccef19ca33cc55184858c9a0122238c4f509ce10dc0c081570ce20cac19383190f4e09bc23880df03ba07dc103806102da26fc028818b156e2b8437e82e90c2a0afc3b482a90d821c843e786e3090a33bc5d38c430ca604dc0664485830205b418c832704de13d42738437137e19d43574471830213d42738437046228940ee81f709b229f427384ef046212140c08319064e09bc33a86730f921c3c3958c7f19fa3374151847116222c3c294874a8f4f13d42738437030219d4193831904de45541598a250f4e07dc0b689bf0d5f29e435747a78302455415984f509ce10dc5128319064e09bc14f87a711e6159435b8cdd02da2942479c181144a13d427384370f4e26fc4af47a783020c64193826f09ea139c21b8675076a05b44df86af00a2158c56e415f82b2057a11bca75046d17b605286730cde13d42738327063209b42f6472b88422552357c16d137e2a320afc23d02bd17b621c85ec89b3342c26c8cd28b7b1da4357454d814a19d433984f909ea0cac19381c906f615321adc427069502962de83270a420294195835a8b7b16f40528191032e146c284832b064e0764373cac10015125e52b8cc486cb277c03588f086b714640e8413f8ce619bc055906100a102ae2e085c715a902961b280610a0e19c433784f909ce02ac28d85210a3e0f343958d07142a334c05281f7033604fc1ad8d0b056618a21adcce50c9a0d6c3d3413f82b20d94639802f0d5a312a052c0ab0a361cac28f8d0703ba04fc1598d0b092e029209fc51b0a42139c27c836500c20f3450a832d027e1b9a45cc42714ed0d6e02887a121b60d6a395c0ab0e560d9403080ab0a42139c27c83cd077a04aa395c5210a36230a055c36500c20cac18c82070155136653484d88a47278c03588f286b719cc337906306950d5e2f985cc869f27cc0358900825719d44c3812b0a5a14a4592412b8cea19cc5b8852b164d02ae1b280ab0256146428e8cc11a0e07e4484834f077a0d6a095c0ab06ca018427c84e706ae04ac6608517079a286c1ad8cb482570d5c055812b06ca018433a86730ce219bc27c84e7219e0f341de8a9506b62a4c29185170a9e33bc68e83670c2600c486a452386ca0ef409590cf0ce619bc2918ce51a16184c01883950e9e1f1c3a086f70696427420c82530bd11b9e639872b0246312a1abc0ab06ca285c6568cc10a2e286c373836711710d4e0ac84fe815704ac1ab8a190a32292435b80ab06a6433c4848cb4949316fc193831904e902ae28c86b706a624240558d0a94330d5c2df8327063209d42df84f509ce10fc35b435786ca19d433983570a32153c1b38a17195a286c45ccca9068e0564382474788ca0e521abc5bf03ba0d94030832d1172285c2b2835714320acc09f8c630e56048c61d4357869e1d1c1ab4a1783f20d9245cc5bf0a451f2e1a585cd0e8a1ed63cf87b482cb05540b247618f3e1f2a1adc6750ce6285c5488529151d04ae3b085210656146419381d106ca01843b0852106320cac10381dd0a3a22e43b0851d06321484193826f06b60d94030832b040e077414f812b0832146450c86b7198233740b69024943319cc337856503f232d46608cc50c9a01245bb852914950d6e1b280610ec2148418c832b040e076428c8509064e0d3c1ad8a19039605a40054a1986ca01843b0852106320cac103812b0832147428c874702ae) (ReplayFast.packedGroup 6 0x52406a40d78292035a320c6690c811b963ba86e480071c9400147158e4a1c52361c7250d851a9e39286a68d3f1c9434f46d58ed21b52360c7690d811a963b486a48d3b1da434e47218f9e1c823aac79f0f591b4e3cf86d28e831ecc3c846a38f661a8a398c7c70f0d1a6e3e3869a8e5f1f143d5472d8f8a1e1227fc78109fd137e3bb84de8e571dc426f47298eda137a345c76b09bd0c3e396830e80071a2c001467b8cf6000a09ac145026904de0a28136812f052c04b457b82b241d211ac159046906260ab8188830b055c0c2418782ae061a09cc14502710f5e1eb857a878f130c1e347018ce6447a35ac6710d691b860a586e08def116c8a046e78526451236dc00f21c51ade14991068d63004487e40a382a6028a04fc153013d02860a980a0823f053c08f4141829a050209ec14d027915fe33a857e8afb19d42be43fd86660ff21fdc33307f50fe619983f886c70cc41b1435f86620d7a1b0c33106c10ffe19983fe88030ccc20046498ce21922307c6730c1d198e33786628c1b19cc306460b8ce6182a304c6730c11181e33986068cc319bc330465f8cde197a32ec66f0cb9196e337865a8c8f19c4323437f82a60dfa2d1c30f0e520f3e3df870087930c3c26f91290e5d0d4e0898100865b0c3c398872e846f055c847418b884225520afc4ff20621e6a099c3cf09ca0f2206ec0a5065a13e4273832706420c64099815f066603742c5818b0b46014c28690770566144409e83c504a2230c11b8c43199a33ac6358c911846048c11e83bd13ad062e0af80dd0b160ccc09980a50cea19c427c84e7064e0c8411b8cf300a6143467585110d6e3244673804d02aa062c6568ccd04a21ac411e83cd06a5062e02680a50b1619cc33785e704a613fc3bd877d0f8e1ecc37b8791031607dc2b181d903be156a358c33306560c84100801303b22b640fa46ad805e1ab211bc0dd046e04cc562864502be1ac420c8437877240f211bc15f01ba02942c58133066608da06ec15f066604cc05286710cde03742c686270a1a119423f85110c8a10dc6358ce70d9700cc5f1443782be0374867866f0ce21634313861111e604cc05283330a1a144432284f909ce0f1423284f5064e0c6421f82710f4a0ee409f8c2f0062433206ec13312c203746798cef0c9a013435b8ac5014a19d433986da81bb0c9c18c827102662584562864509ce13e436583cd065a13d418c843f02820ee409f8d1d185e315c3de803101ba119482f40dd865a13d419384370186031406e892e8d971f244b046b78a1e256c67345ed83ee07722a6c13f0aca1ada26cc5870a1910de338805115ae184c56842378a1a14442a6415f814a19cc33784f509ce08dc373823709b2057c6778ccd09ea139c21b84f9078a1f243aa8c2282bf04cc26c8ac509ea139c21b8237014a19d433986710cde13e427783c5077217b424182b30c521b2c0ee81db0a06077c2a2854706ce069c0c6813f19ba345c650815f068e40e437545ed846e0ee427c84e7078a19c4337862b0566261a26cc4f509ce10dc27c8327063209bc26c8ccd19de32b412f8051078a04fc85285610b82291a26cc2370c2204cc05286750ce619c433788f302ae1cac15986290a0615142a38367034e26fc0b6840886a72ac42b08aae846f08dc3a085ed09b20d4a2f6c5ed06a708dc6798cef0c9a13d4273843719c219bc277848108da26fc5c24237846e0d4c0998ac5014a19d4339866f09ea139c21c85e50a061b6e36d85468ef307d40ec44d982662b1405286730cde13d427382010026068421c85e50a061b6a1a9c5ed046f08dc27384f9079a13d421b832706320ee41a989e31a390d4e27784e7090213d421b87a6846f1f2427a84e7086e19d4193831904de08dc6628cdf1a3a1de412f805115322b7211bc319064e09bc27a84e7086e19c40b689bf00a2219c570864d0c2a184c45a4133814a19cc338866f046e0d4c26c858d199a18a40ac829f026627fc2f34133846e136466684f909ce0f140998cad09ea33bc3e48c23087e1d5226cc23719e60d4c05286730cde229c61184d90b1633342f3825302b20ef427f906d00621e04448905a92030a7c45cc1df03b5229e1a98133046e32b426c858b114d0d4e05286730cde13d427388b90dce22e411b83531846139c27c83cd199a13d467784370eab0564338866f077a00c409f84ff04a61e048368769053e1d543a3862a917308dc1a9874198463384666815919e613fc3c087690eaa0ef4236890089b308dc26c4353826608dc65680a50f4a094c666815904fe0a7c8364237846e22e4339866f014a162c2f284190bce094c338832d09f2139c18c83530b46189c83b829f0566119409e83c511860ee41a587410f8e1c343a78ac318422406018839491870804009808e86a7029445c82370b1619cc33785e5083241dc453835319a6309c0ac86d9877e40f21a9c2371172162c0529077114e19cc33785e50832139c27c83cd07720d2c3a087c70ef61b641a98cde8db30d2c3a087c70ef60d4c610803106961d043e3874f072a296c36c48a7814a0ccc461423791720294339866f09ea139c11b86e78b1240d2238c159214108de27a84e7087222e445386e70cde19cc2f484e709f20f342778481077208dc14f847119fe316c211890112bd229e37388b902660cac18c8cc51952)))) (q (q (q (ReplayFast.packedGroup 6 0x14b466281570f061a3424b81888c6f0294338866f0a1a18ac2c28589053e0acc31b8231198121660fc874a8faf162421d446b86ce037400b80a506c211ac5d3876989f2139c10083ca88d70d9c06e8331002e02941b1846b0a1918de2f985c3145233621e8c0f9014a0f4468a863701ba1c46198850c8c6f16142c48d0d0be6344231ac0a506560c9c31a43d1873e149c29683670a4a029433a84f909de0cac19383d109fe41641c683b50752037451f86358e220d821e8c67509f213bc1d4888a81f319d433284f909de139c308885900921da45c486150c2618d431b8c6d195a11341d48b5111162be424384ff01ee03e406f9059136227dc25f814720aa0e3401683d10fad32b633a867309f213bc654c3a916ad31b61cf8768973319d433888ab916222aa34bc69709bd2e26338867510b222c43b488ab93ca1e341cf85588ed3216433a86710ed222ac5c9846d19ee121465448ab8ce219cc33a88590ed22e64024861109de139c24088ab1a2217cc2e08d0d1712161c63685b2915713bc273848101520dac673476990b20124308867509de139c30a861301ba32b43268d11015233dc24088ab0f061c543b48cd6997b10641fa47698c26185433986710ed208d468682390b0616d2656c0dd0c2219d433984ef09ce22bc5c8878309021c540548d1118e7335c5b18c4e90b30d9c293857301ba029427c84e714a60f2c00a83630832216451790890d0642ac2e48d110152308c67b45c98c9a172242cc15710b2080465c48598ce619bc42c8563116d294e0528c7314a52a7605283b518e62a72654cd1101520372551caa30abd324600690fe951b097c5464c8d82aa31ba641c1af030d31ce623836098df1ba40b046e381ba02a427784e709021b8c2414c6d89de139c1fb84808f17061c346878a9663069c5984385870a31ea635c1551855314e8b28164989709c40d14c4786560c6400a8017040d310e2818628987f101c3c34c3b8e262b0a61ac7610c4130c627a84ef07ee105a616c1f9030d30ae8ad833c8e5345a43944a53953a19d4339866f14a5308e23683f48bbb1ed4844446b8bba11aa610c157206d306687a80ba982b33d42038d04980f09745144955805225523e2c0290f892fde685864d1a0d2fc600b81c897d70ed41c647698c2a1da25efc6eb205e06225ebca2f15431cc429a46878d0e0622393c727061d2a762b286750ce619bc54e856115412426484856502552f468b88346979b12a4168811e979312742434bb58386068a5d5c2210afd2e9e00b81a4973715cc551855c971f163423f83fe97170d9c2a44b85802205ea453c1f7114d2e0e2648440970310941fa4b7f8d0a0e425bccc4b18920cba5bbc64122d244da5bac39f067e0e4c5b9c40308ca0ffa5b8c25303452dbe12f818896db09940c44b6b88322da620183fc96cf11fc54c4b6584a640aa5b1c26115852d86199800a8e030a6c3804b5f85aa086c1974add8c5e18a42508adc969f2fdc5fa832e969331bc636832e95af2b5c6bf4b3784be061259ad04715c92cce113857e966308e40be4b2f8f6a1bea58bc51b162d2cb61b68d36965718ec24683c8964f0db46b54b2588420d22590c3df06c12c5e0df81a0961b0dc44ad4b0b8d0a0e4a123c1c7048e064a582c40308ca0fca581c3f115ff0d9c20c836295eb10641a54af1872215542b64aeb8a320d82574d13303392b961cf833e95c719fc54a86850f212b8683580a695bf18bc31382d30c912b7616c864895b70a443054ad786da256a568c33b04ef45940b0427384ee0c4c139441d83ee23d21b4c369083a0d22567c29f21192b060fb902a957b09845144ab783620622558c40f07fd1e461b38790955f119420c8a98846f099411b4aa38f1a279254dd07914ad2a662c684008137026c02a4a97849216e254ad0b906752a4e00b896095230f7c2bf4a8f88061e1a540d0db069129f655e862a94f315cc2994a77853e0d4a53ac58514e7143c286489188de2242535c261143529a61c88a5ba0920cea52bc1ad02c10d161dc834494ab099481546e58dca0c3a528c7b50ee1292e372872294930e7c4a64a47a2b6256a512c4570c151c863909136943708f48134a19835a1d2a50bc64b0c5128561b7834894230dc46b347878f0e13fa502c3bb209a0e424ffc0cb0d7e029a4fed0d713f71c4c81349f3851a09c24f1c247037a064a4ebc3e7014126fe23180ba930f092c0bf496186622b624afc23902ed256e1cf833a92ab024c020492f847216e2479c36d06911e463c88360916b06cc0b048a784a60692449c419076a450a448c39521de1dda438c1a703411f3e34283948f930fc484f90268f8f0d9c1da83608f8b024c33f86a300811efe11e87bda04e1ece83f81648f5b1cdc3a0855e8f5728bc2e6c6830b991e9e20383f08f3f18c42b885588f37044c02e4791876a0e423c3d0b307e11e1687783928f031614870477d8ae215723bdc7150ead1dde23783f48eeb21c439547718b9e0fd432584650c5d1db60aa8a268217051c0854079829201e23b5c48f11251da60ac90b483cf19a40f346c788961b1a321c6690c851c9633991188bfb19ac2fe45fb8cd617ea087c147021d04360a3810c8caf199c32b45f98cd617e231fc6690c7d05860aa816082c705540b140998296026204ac14b012903660a480d881ab) (ReplayFast.packedGroup 6 0x140c05286730ce219bc1e885f31a22179420c844d09fe436c1a28ce7015230fc67b444d90ba165444043d18a6a21fc1e8437380920134107816f09f213bc1d48573073e0a1e33a86730ce22d645ab85951555012627c84ef0752013433a86711a1a15cc1cf804911162d6406e863515de0ed458d420f8e320132095c46f07e50136107839f08e201342968563041e15cc2bb8a3501ba04ac28180a50ce619c4337866509f2139c1b9890f167e2a2c5208b5d111e0f2c1a68085050e17945a689f90b82111425c814505e632842fd87b90f861f54196865703c22bb21b9c4710ce619c427c84ef06e60ea45ae43738cea19cc2a784710ce213e4277837307522c7a1b9c20f0a5a15cc0958c9902aa2ea4238804d0ac615d451a80dd0682199422683730b6e40dc25e86851a160e3432784670e550dce33884f909de139c1b983a9167e2a2c52083cb0102007c483452d88e22e641074471946a0374107812b0a06029433a867309f213bc1d484710a2a153c29680490b320e7c5ab8a3f16760d341a88b4b0b8232845ec81ad133633022ccc0a50cea19cc33785e5069a0e7c59d452d86ce13e427783a90a06029433986710cde13d42a8805f0ac614b42f280a9069a105c54186ff110a2cf459c81d50b2618a45778d188a5b154c2a884f909de0ea402f8bad0a5a34642cc8ca48a5b140c338866f0c4e11941c686850c8a40da238c4f909de0ea4107850f0a5a15cc2a8805f08e21b8e25e8bf688e3083c29685730a1e154c2a884f909de0ea402f859101ba140c338866f01521b8c5c486271a16184c238452d8a5a19bc33885030c4e119427c84ef075228d4107839f0cea222c543452d8092143c27c84ef0752037410786750ce629342968bf6975b19343098ca1073e05545434a4d8092143c27c84ef075219d427380a909022934685839f0c262d42526c4ef0ce613e41d486750a5b0e7c5ab8a3f149a14b419d4b1b9a3219bc33885030c4e119431490370d0a0e54159803318f52bbe28180a50ce619bc32686130c2a345c2f285e7015210641298cf921423362547c03307292a1e827838c946b19d433884f909de0ea4543805f146a15845ac4a87873e083a51ac20f09f213bc1d48a350aca0ed406e80a50cea2a1c4458c4715ce0d82526c88b22b524260528361188e242251ac561149916660aa878313ca1bcc82381650b320cf2107c20f01b9057e0af896293371da40d0483f880e0cf2107c12b193a055427c84f5041e143c681883f1a224224835899b1a2a19341c182129337140c338866f0c520a7c6394887802e068a2eec5dd0b9120fe28180a50ce619bc2f285e7015210641298cf7151e19cc33883390472335c3d4d0890cab41ac813420f825632740aa86750ce61454686854f06ce141428189e5208e0cf419d8403080e0e8467b8c0307fa00348c0412b8a06144c288820f1a1a340c09586550f5220fc201840719ee02a41fe8d110832313c552849719ad20fe289820f0a22340c09586550f520044443883f154a279241fc5131a1a411c397859d047220fc0bb48a1908a2f5a443c20f0a220de4681483f866e0e840f78c028f53343428180a50ce619bc27a84ef0a5217cc68885e50152106420b8cf7080e20fc3c34655841e144c68685110256340c28180a50cea19cc33784f509de19542f98d110bca02a420c841719ee101c45087868cab083c2888d030cea19cc45789e50e5a14bc1bcc37117a904ae68184f909ea139c1e283790f5204aa107c4f909de0ea428885130a0619d433986710cde083c682839f00be03742498d070c9a342c31384bd16b22d5c63685c118622d2a25ec66f0ce2140c31384650ac20e343428a35206d124e28180a50cde19cc2f2841909f213bc1d485110a2613d4054841719ea30544438786841f0e7c2b9804909f213bc1d485110a26140c05286750ce619bc3328bf116ae28fc44582870a5a2c6c5778bad13362d142248493041e345c2fc85e50f82408c59d84bd076e1dca107c2870c9a19545cd82c9041e2dda4cdc40313352bbe33a888b0ce62bbc5ab4c6d8cea19cc5ab859316892fc633a86730ce22d64520852916b92e9e195832717e109de13b833c972307dc0ec4b8999ea143c67c4b37801a044c05e44718a06029433786730bca10641fa875d21561d042af8673014a19bc28185e704a6179420c86330c2a11c466c85130c8a422257cc0490aa20132576c9e517361e34683855f0a1e18cc68b4ae786ce4572552c15919ad2a760ab8a53a14642724fbc42521591b3e01786ce93db044c07e48bb8c2627b23d5c41107f90f463988a2e8463037407cc0f907a208c43a88d150cea19cc27c84ef0ae632a23a8c39f1a2909be00b8362846309bc3a883d106ce13e42738a9d14a60f2c00a86750ce615cc45780a509de139c81b8a2f14fe1cc489a853103ee069c3cc81a10462120c6318cb108de2e423a8c3310e23029435bc58d0a1918de052871088d7149431a812a84df0d9c052826f002e11ac1b0449784c21eaa235c0a509f2139c3b483cb04fe335c3a881a484df0cc41e88367014a19cc338866f064e0c6465c82310a1a1c3c15985850b1a1e6466b8d11117609bc31581db1a1a33dc0fb8ae715da26d42328b370d6e1bf455290b30b320fca1e8c46b01ba0cc41e884650a4e012431b80f908d6)) (q (ReplayFast.packedGroup 6 0x12c338800d212603d46068ca503c6299a0b7c4e7063204f407a80f38566076a056c23105920b2c079834f015a243c02682330ea205ba119c0490ce619c41ac4231809219cc3388233069e243c07980ad04620d662c280b38b6a02cc2d9423180be013433a87511362154c0b7c98901eb0374198804b06560c840069156815b02b41a740f389ce0c6409e86710cde05bc11880f301ea18aa118c34f121e017c33a832b06420044006837903ea26c42a9898882df0c6402680dd0662012c02480a50cea19cc19583270642346411880a91a3a17cc6858547034e05bc8498ca28463013468c85950b2603742738319027a0d3c198804b09de0cac190848106b21c4c1e88101015e003484981f504610f46026829f046a337a1acc05f22c62b921a8c7d1050f1b7c086423389ce0c6409e814100c20d6427c84ef075e126c06f804d01ba0cc4025832b0642424c08681f50dba1b7c34987d10c82164c2ca82310466028c1bc88eb050e296401c86e084670374198804b0e7508c627c84ef075e017c33a837907a22982087c10f0dc21a4c36e41e789f213bc02f83a9090904fe06e80490c6d017e0268d1501ba0cc402480a500be1adc67b405f809a345455286710cde017c27f90b30eee31dc1598a7c80bf017c6888425189d017e0268d1500a314b406e404d81ba012c05284f909de0ea402681e700be193468880a9027e33dc64e846d02aa01420f3c0dd06a20de209fc04d01ba02a467b81e70466335a026c39f097a13e427780dd04620ea4242864d009219d405286730a8a0d9c2a381a70c22139c222804d090202a4660813f0e6a1cdc8178685030e15941c64445897a13e427780dd04620ea424286510c9e012433a80a50ce61514338866506560c6423384730c262d645ae85630aea15845458b3f040e02141a6806113f22d340a28137088a1a5a25ec231009219d405286730a8a0d9c562895b0c8a456a242caf900bd0dce33a8671090a298c538855114dd013633a805f009a0dcc5a881d50ac62a12242c1df0cea19c4819804c889b05548ad436582ae26ba0f3c15b19ee11b4277861109ce120411884f9075219d4292867109ea343420b840716862df45bd83a107320de40f381ef14d908c606e823101521214688836509f213bc326844d075e0de402f444d81ba0cc4025800b001e1132242c0dd046202a40248331014a12f424284d91a2d12161b28573090912f631983650cea19c42b988aa88d700440be436581ba08c40548d031a0e0d944be8d0486cb037411883310092029426c4051a06e1a1484490ab00a20e32119c049014a19cc3388583046508c6118835981ba0d46198804b15b10d3e06e83310096002a118c4ef0c22139c2408231069e2a94601802d06f241521a7c4f909de0ebc1a8834f17f50d4627c84ef075e0de433a857316a10d3e01683a507262224827423189f213bc1d786750ce20cac1938321063211b467a8cf7169e0e9402f86130ae62d62109c39f19ed04fe06e80a912b63442028c3b5197a450a025c0dd0096012405286750ce6005c02884bd06b20d542a28599196901460258017002a307427c832b0142139c18c81410092029433a8673064e09d4660805106b20d542a28635196a08c42358213136a170c1a740518096005c6608327063209d400a8c1d127a0ef409f404b8092029433a867309f213bc0c080510a8e151406e801506a20d5402583a9097a0d946178d11073e07e41de8a8286cb0c9c18c8181097a09d42a6405181ba060427c84f509ce0cac1938319002a43d40a080a103a215dc1b3835106aa12f413a805106ca30445dc8c2f036209944e18a23018224d21b2c3270632060425e827506ca26ac29181b117b209945de4523938e291403588e286cb0c9c18c818104ea13d487a867306ca148c5de8c5703621714450452384ca03140618bd90362248a1b2c6750ce60ef45698a210a522b52028c3270632060425e827509ce0504339832b0642309c5bc8d07027e099402883650b82148a2bbc0150302055c2bb80a9097a10642db8c2719ea1c3c0188d0b08da453a2dbc1810aee12f41ac859986560c9c0e889088aef0cac193818103a2005418c82750aee05b44da457782ae0cac19383210632309c5bc8d0704ca294a29dc25d204d14b602485890c6d12f6339866f064e0c6413685e889272c4c07189ba88e3003402c444d86560c9c8a681d304250d161a28b5687a3154c5a243738ce2017c5a986150f45013633a86710e050126282804d009214ec553837302e305c40054379873e42121b9c04d009214ec38c40498092144402680a509f2139c195832701ba2e9c1b083cb06e6076410081c886e70124288804d01ba2e9c052836106e60cac19381df0392144406e8ba70a1e069c3b48379191a327a1bcc4f909de0ea41cf805f07a2158c1bc43d189f213bc1d485050cea19c41438b590e7631b21bcc39f0ce619c44288a8b151227942c98b3486e70124288804d034e32740aa837303be31ba1b9c04d0092144427c81a7014a139c06e8ba706c20f2c0ec81f704021d2c65c416f82aa16540b74049809a0cac19380490a26074a107c15502df1ba40b14049809a13e4277820f075205bc0248d031a0a0e7c06e805f050e124c37143458ce619c45ae855314c90126024804d041e05bc0d3837306f2) (ReplayFast.packedGroup 6 0x3e5c236864d115919c623781231055193e0ac81550c9e3992337c2b30205199615681da8c9f05640aa8f9102ae3dec00b852122860ed41b1836712b60e7c39b868522a5191600d88088c6f37cc0498d76899b01d40918ece87af148400b83d6897b076417a828d0c690f5e0d0828d03ba0bd41e9c63703b906660ac815502ae3dec25e83d70332133432283d31f1614848a1464587ae12f432744cd85fe122e266814087a70f5c17f84bd028219141e98873091611940ac8155099a134c44a889f0c323e5c317858d0b123e342108f9483330f5c1e9815902aa055c7bd819903b919463268f968c9f0bfc268814089171914327848b09a2225a327c4bd07ae0bfc263c4c7028119160aa8159097a12c61de8e6487af0f5c245c3d302b2055425e81571ef607740ff814087a712f417c83d307ae0502221c64d113d0f5e0aa815902ae3dec25e8e6509a2133426384d3077a227c44b889510ca171c7ca851f0bde16242c58f9708da3e321e9c15502b2055c7bd84bd1cca04846458c87000219140fb8199031a07540cd85c50962134426684c722863e2c1de8075107a212444b889521d61aac2de87430e9e1e841a3915315e215b422183d309161dd41eb464582aa056425e8e6503b2191427284d109a60ef444f88530ac62ccc44d464585f212f40a045c585f2050225ec15902aa055c7bd827f02aa05640ab8f7b097a069c10080130c8a0c8c0e1829b051a3e3c6bb81a50a42147c7c58f9506de05540ac8f8f1f2215f42b98a7910d622bc3c485c51501191617c815502b213d40ab8f7b097a080431bc1d90c6b088c16780f4897b05640aa81571ef6080400981a1033a148428f82531f163e54090815502b23b3c21383b90979189e0df851b0a9518960de86b10a0206822dbd115033916660f481d88b2b004c2bb4593829e054400880b68a9b054c0a6857689eb153427a8153029e056436d8bee8a9b054c27d84f102b200d42a684f5076633541d387f102a2200c008814f02b202d40b3883b00362f122bbc201010d153601a854d0acb13c427d83b28a9b054c0a7854d108e1fa401d88128a9b054c2a6803f00721fc22a6c153029e206401e87e28a5b003402a4523a16e0fca27ec1ad030e2a6c37a44f9829a054481c902f0696062406180c5124513d60ac8155191113be1ef82212271139e86d878889bb14841b044bd819a0d2c242c6c30e910116112804488cf055c12e8686889b028c10f81d88837115c30643a388a60fdc21d439b89ae136c26e861505d22dda1c2c29b0e490de626583738602178c32f435988c611642f4434f82360d1600680b4865f118c307432b8a2205e2193c5090a0a151a190c1d905ee076a18cc80310020cd440342c989da13ac27080050026005c21f84390b160b2410984a309520ffa164c49f094a0ffa109c05d00ae089405041e789d60474207816d817a02dc14a90f4827f070c13481a2809301245af40f9809213f207ac049065d03760178a3c81670a7c0ee40a98926282a052c0e5135101fe01490d680bf458c3d74051867a45940b1404d834e05f2025c5f301e90126026804b18b6243c06e833106b20d3c006834f06560c84834837900be121406e83310092029402880a903c614340ed82b30c4a0dcc059807f18be11bc64a40b38cea19cc1a2407f814a012406e83310a1a16140ed82b322aa162403f846f18c62b141c240a980be12143398a65015201fe06e83310092029428681db199e162414f807f19f902a602f867314ca121406e83310092029428681db0b120a7c159862506e611bc6338c7f00ff170c514405186560c9c1908319169e017c06e83310092029428681db056618945f3846f06e5012e06e83310ce619c4028804b00fe02a407c8b8c815301fc025805f0166014406e83310cea19cc2a880f9170d020625f82f3227d01fe059804d0ea1012e059804d0ea202cc0258425027e084a025c419009a0374025841b00fe02a409f8d1c80ff33fc0b68cfc8097013420c81e701ba012c052914300be02cc57c84b907460e941cd80510ce619c433284f909ce1dcc39587d90d26195c18582f305e20f2c030809500fe154454f8081122101fe33a8673141e01fc48641e797622ebc0b6c0a50ce619bc89540b389f213bc1d480b2827f0374198835881f3012405284f509ce0d643eb850c816702cc028867309f213bc1d4888d15ce013406e8049014a19d43398545163a03e468540f58ae622ba059c05101ba0cc40258049014a19cc27a84e7064e0c641ac850d0b1209c421d8acb22860b240b640ad889a0cfa028c34f03ce013427c84f509de139c1938319027e01441d480ad0b06161421d82711a3a1d4423340ad809219cc33880b280a302b41a7813f00a2017c02686750ce213e427a84ef1a3233fc1d484170ea2101c5a38b450aa603d453040ad86320c9c138813f069e02b40f384f909de0ea425e800d06f112f627784f5082e139c21d846719fa426c4fa8b41018a2b1a233c5c10b862b2209fc04d01ba012405286750ce602a409f858d0b0e337c68e8d1902b217cc27f8d0b22c615141b3875106751116517873114f10f464b980bf123d0d6602487108593012c0528769034908ce23f80fc846325944e780eb139505be1c48a3c815b0d3c27c84ef075202b4026816f0ea2017c02680dd0662))) (q (q (ReplayFast.packedGroup 6 0x43d2273c15502b23e3c2778527116512c6038815502b2055c7bd820102650b4e038848502aa05640ab8f7b03fe07dc7ca812f10ca1f7c16984b11f16110c55d834b112a1d0c53f856f0b862274064851b1f1e13362b98f908193115c06444b180e21214097886502b205540ab8f7b040239940ff8f950a4213740d191430ce2198c44f85c3113a150c14d841a890b05640aa81571ef608042584195833204bc41087dd02b205540ab8f7b00e2080473281f71f2a000441380750b7a1e842b789630b86171c7cb88311052115c09980170a4203260d1829b083629d43054071825e05640aa81571ef601c40cf81951f2a066427a81dd07a6133417d82b10ca220d2038c15502b2055c7bd8f95032a12146bb8ecf0026399409790f91f16110c1e3834b0e8a1afc3a190eb033200040cb84cd00e2032400d881c899b05640aa82a503b207740ab8f7b1f2a06542428ecf0026399409790f91f16110c1e3834b0e8629fc27a81231e461e641578f970cba03d43268963044a01a43fe448582aa05640ab8f7b025e43e47c58443078e0d2c3a1868509ea00040ce81dd07a60abc1588f2314563e5a0cac15502b23e540ab8f7b025e43e47c58443078e0652221c15902aa109c76743c782aa05640ab8f7b025e43e47c58199076a230c381419582aa05640ab8f7b025e43e47c5834b0e8a42ac0ca8f8d078e0fc20cac15502b2055c7bd812f21f23e2c7ca834b0886146c7c78d7706de141c39f9047090a065400983fd07fe130421f84f308aa0f3443d4485880605640aa8f8f06de0cf2221c74521561cfc396815502b2055c7bd812f21f23e2c0d2819f000a069c14c81c3052635dc7c7836f0a6a17cc7c980bb080610441f88f8c878f05540ac8f95025e055c7bd8403032a00141e3819f05320a4c05d43c782aa05640ab8f7b1f2a100c0ca8017000a0f1c14e829701750f1e0aa815902ae3dec28d8f8f0a0e14047ca83c70be62a5c7c943c7913a2e0c4524195825e05640aa81571ef606740d281a703860a6c14985010a0e14847c785b91aee3e2c7c9836f069617cc2738534825f05540ac84f502ae3dec097820107ae13d40ac815502ae3dec097820100260654135851f04d21b8a0cac15502b23e2c27a81571ef604bc0cc8201002615dc7ca83c7032a06841e982f504fd06560ca81d9054a16dc11280f4878f06640ac815502ae3dec09782010026023c1da8253051a0a2c14881a11d9e1404283851b06b6109c7c7873f0f9617cc8238f930b72100c1bcc36b067904be0ac8155025e3b3a169c15502b23e547cb865d08850a960ee82cf03b104be152815502b20de47c58e650332055c7bd84f5025e20a42138f9504d609a416980f503f6076411281eb0c6e1f92113c1fb044e0762169c15902aa3e2c73283bf0332209c0aa81591cca133479183c7053e0ab416982cf1f2e20cc2428613106a168e2678660890b2e4436743c7833205640aa882303b607c416d8f911be6203c075882b078e0e9c412439585561212097c15502b20de47c58395025e05540ac8e6502463c8c266c2ab0332121608a80fa872b05640aa8702825f05640aa8e6502463c8c15283791f16094c0ab8f7b09ea000409784850846109c7c68f950b160ff4135851f04d2100407a846508fe3e5c1ca87530ec213340fd90f70ffd13360fb81dd053e188432585e508ba04cc87a8804890b0d2c24280ca825f05640aa8e65025e0a941bc8f8b04a6055c7bd84f5018222541a587450f6a13340fb80690fea0f8432788a30ac622a42e783011f2a09a407a822503b113360aa815906f23e2c1a5874321d60a947328c8b190e055c7bd84f50002215403981fb03fe063407a884105162aec10b81b510be0b0415c884b03aa21d2152c15502b20de47c58e6504a6055c7bd84f500021064387834b0e861d148758a7f0d7e178c0fb81fb03fe063403a8073157615bc10c82f3099a3c8c38880cb054a0aac15980f51f2e09a433942a582aa056479184190332055c7bd84f5054a03d41348f950c9a0ade7cb86870cdd0a960aa81591916321c15b831b04e217640da8839108a0a941448720836b05540ab801b050a168c0da471182aa056476744cd800205640aa8e6506f23e2c20c870f06961d0c87585e303ee13322f1c15502b20de47c584190e1e0d2c3a287b50bc604cc0ac81551cca06644138853113e01a43f9856306fe226a2f1c41904a605540ac864b0bc6173c7ca470f82aa05641bc8f8b0e070efc73246e387a6068235ec3eb0c9f08b42bf437982b20554732864f077a05540ac83791e4610640ab8f7b0a42005c129800111223e342198ecf1f2a048c06686bd0d8243ac34287b700ea2a3c51585cf03ee11947cb864b03421634146862f05ea09c21bcc41902b20554129800106f211943438f970dc60fd47c684331f2a0ef41ca874f0d061bfe32685ce8dc71d74342837908ca000436ec3bd07291a1e232815902aa000423f8f8d07ea1d741de87ce86f305640aa819906f219bc7cb4675a1de0fd21bcc61106f205640aa841902ae3dec290801704a6066433a846d1f1a10cc0818f9505ea09c414681a103ee0ef432689630b9e1ed43ce4675883205540008159115a0ef41ca875321560fd47c684330ce719347ca4671833205640aa84c1086a10bc2658f951f1a3b3c3388f230cde) (ReplayFast.packedGroup 6 0x89e064807109ea14440df851b044e151c1d886ab065607640f483c6865707ec0ea832a8d57076c0ee81ed03d21aa60ff80f48c0f0ee4742422789ea01c406482270a220cac0f683c703ba07fc07a83b117560fa431343b18a3606fc288829705220ec40be43c783da146c0df851103aa2c5c0cf800505ea05f414580f4865706fc28881d903b60f1c19581ff0516181a2dec1ef0b791a1e28886738a2e442a338c5130f9916f60ec81db064216f22b3c36b067512b620384ac8ac7158c42b85671135158e2b1856110a5197618282fb03b9194617e91148b9315cc2e4464f8c56188631785850c9113761d0833a819305640ab80c909ba0ee47d98331212601c22f1c06d00d6207a064c15902ae000406485e31f721cdc1cf8b7e8b7b003c0f782c509de16f40bf4607859a03d22f1c15902ae2b947dc45c18e52190218cc00503b607640bd817f0aaa0b342e040c98bc6055c0ac8e030742171c303800107221d34397878d208e1a847dc8195110a032456b8fb2819305640ab8fb906ce380c20180710c420c64008815902ae01c428c8fb902f605fc0e28a910472211c0ac8157111603242a285530be2169c2cd8fba863305640ab8d7f0a320d9c00081df0082157400f801d0ae220ec18c8545053618de23190f48c4305640ab86211f6d181e0ab8159080601c428185130a223eec0ca8fb7080e0dac7da8fb307fa10ac2198fbd0c0e17cc44645e382ae056403885e30a223ee47db839f0b8e18861b88d7e8bc701c400781ef09ea0b14277817f03b6076419085bd859a16f22e3c00114d1170e159862c89bb05640ab83bd0772137473a45c185ee16f610e80f48aab05fc149817a8aa30dc419d44ef83de003c162829302fd139e54c83ff08a610fa26ec0151f6505c603881ed02e20b444c344cd802e1372242c0930049110e221802488af0ef4745417180e2115c2428501034614140b844b186da3faa242c07103da144418d831d03b60b340e88471802205da22bc0710a220c6c18e800503da0a940ed82cd02ee063c0e843c7837e146c0bd83b1800a068a1d6c01722850b4e0f681da85a30044038419983da07620cac3b109da0eb2064c0c91116211c2a9888e825f275c02e40c9819215542a8884e8193032442640ef8ae622ca064c557116101c60aa815900e235da039c5e70bde115c307407182aa05640ab8f7b025e01c428f80c9034a068c0d3848503fe07ec0fb87a51cca13d407780730122024c6f983c7072e066419d87350e6225740ca805503b60b4416944438d3e1cf21e3c15502b2055c7bd812f00e2147c3d28e65019206940fb84850346069c0778073012637cc04883c70f2e065423843c782aa05640ab8f7b025e01c428f87a51cca03240d281f7090a068c0d380ef00e6024c6f9809103fe07ec27a872d033201640f882d381ea3e4409f8a791f1d06660aa815902ae3dec09780710a3e1e9473280c9034a07dc24281a3034e03bc0398093001a37ca0cac15502b2055c7bd812f00e2147c06481a5090a07fc0fd81f709ea07c407a8f91027e44d47c74073800201cc01286990d5103be1b3815902aa055c7bd812f00e2147c06487a506da3e2c26e8363099203bc1ed83ca81df05640aa807106da3e2c1b381571ef6147c06483631d9e0dc47c7813f085a43d42198f8d025e06940fd84f503fe03d420c848503ee1e947328199000203bc19a83f10eb61aac03980750122048c7918195012637ca0cac1f10232016a077c82510c602fc40140c982b205540ab8f7b002e3e2c6bb836d02b205540ab8f7b025e01c428f87a51cca065400b8f8b01920f1c1a5873f0d32067c0d38d77004a024c6f980b302b205540ab8f7b025e01c428f87a51cca065400b8f8b000228141cb80c9078e0d2c3a186d10e7e1a640cf81a71aee3b3c00280250122015c08281131e46048c07742b786da0cea0cac0c9025e05640aa81571ef601c428f819f002e3e2c76784f50832108c7c6858b0bde17ac14d81dd05f60f4a064c15502b2055c7bd80171f163b3c038851f025e00040fb8485019210642118f8d0b1617bc200864b08ca15bc82d87a0819305540ac81571ef612140fb8d77002e3e2c767812f00e2147c3d28e65033200041a5874321d601cc03a8093024637cc79189ed06961d0c34280010e8d01c60cc815902aa055c7bd8f9500e207dc1008e65090a065406480171d9e3e2c1ad812308861d0c7918a7f12c60ada064c07102b205540ab8f7b040239940ff81fb1f2a04bc27a82d30192133427384b10c9a146c7cb81a3038635dc07a82ad03b607c46f9809f01261fb42e387f4899b133c33144b1819205540ac8f95025e139c26684b10b86170443344cd80e20b4c277815502b23e3c0648f95025e055c7bd84cd10ce110c7c5852106c61c040d144cd82b205547ca85c7099a228a273c0c900e212140ca815502b204bc43788a9018a3b3a258c86d114a171c45b40c985a601c40aa815902ae3dec0ff81fb1f2a04bc27a84c90cc612c41988521069a068c2738f97019216f47c784ef099a172643588b30b8622ba2dec1c301ea0ab454881db0a8a0b7462144e782b205540ab8f7b025e0b4c258852103460d3403881ff0992198c20c8485040239940fb8f95000219344b188830f421e742de87b500e6172427381c31aee0074406857788b2)) (q (ReplayFast.packedGroup 6 0x1b6c1dc81c918ba0e340d684f90e9d11062ff85b4887b0a7c0a9814f03ee075402a843c84b7096c2b2443d97c22fb413bd14717dd096e0a7814d01f600140a98055072e11940ea808d076a00060008a86833718cc5514135821a04d434486d680cb0034032410b81aa090c0c140ab897e0bcc09b406985961902033c50f0bfe152a032c153029a02ac46a814f12da110403389dd00d2066c4e2818d13a200140438bdd00ca0c9418f8329062e004488b84f5029e054413b40ab80d22ecc21e84410156096c0cd810a879b2b84561410b862e0ca4192831f0022445c27a814f02a2042c13bd0d700061bc439e84a084b72ecc21e8067088200440a988f704b62fbc0a988e911da0c5c1948325063e445c81482510e1a1a6c01281a703662fe428d850f0a9617fc138425b976611040088005029e054411c80b90806096c221833c84b70c5c1948325063e445c0a981a703662fe428d81a102ba0754472419b80362eca034c00502a605340a78151117a246c495844100ce01a44a389410336096c5f0827708320d8c5f9842317ea162c1fe840322e60d1c0028153029a0ed4035808917b909de27a810b13fd096e0a8814f1236019c4a38325062e09c2055c14d029e0a7c07180fb17c9019e220800509ee13a40a9814d02a2094c5f080ab03ee019c0d381a31766147c2908c09087e2fcc21383270036254a055c005029a13dc274832502a613ec18b90f9034a021c5f9851b0a3e2f741e68c09087e198c30683bf164602ac59440678022019c5d9410b80c614ac5ee4067862e0ca4192831f222e110427a85270d36009c012827d00ce058c37890d70a5600c45ee406782a22f845d084f5029e08e416180b9080609dc19e82110e7a000c2958bdd00ce1ab4085825b17dd14ae002854c8a4f053c0a886eb0e6a1282264c4030171115e0a68151138a02fc49b4441864a054c0a6831f06520c5c0a88bed08ae2ecc0089117035a237c4e2893700d2132422081848993053c0a886fd0dea458c83c84a1867a058c238c403047202e2034c00502a60534034446382a6054450e8947003623b2034c1f700d2021c5ee4457864a0ca4231443d864a054c0a7832902a2232c48d801b130610f422b818d08c700440e4445782a2053c48d814d12da2654220c0bf17c110f60a7814d12da054c4658005010e263c0348bdc878f0a4c14581a286fb0dc42f9833d036a14d2195c1ed130d0c9e46c80bf11810bae1df836b068d088610e8221064d035e144845101ae1a3c04b42e18882138c21e42d380d20bbc09c42d1851a08740c681d084f30a242fc426789a60502113c45b08a60d8a10bc3f1216e0cf20dad1630f1105d628f910a82e3108c1f840ef880602da04fc11301f501c60d182fd05160122025c04b00e2027c064c1ef03b5027e04f8159019206d41008457044e3fec0b881f7000238640ca83a10d8a171c295883a813f03240da81fb09ea07fc038804b05a603d40778017013e085c19881750015085e03880c9036a07ec27a81ff00960b4c0dbc6b101e904ce1c1836281df03240da8201009601c427a81590266083407786ab0b7e06d40b88227019207ec2be889b107a085c025887302aa05640ab827904d2219417182670e3a0c342b981b682e303240da81ff03f601c427a81bd031a05c407a40ef8096076c06481b5040205641068133044e07ec2be889b00e207bc077420d877a181a077c0ef0ae600040ac8e171de63ffc7f583a5084e28120dac04b03b9065e20180ba82d3128432340ef8266056474486070ae6226a025c0c900e213d402581fb03fe075404f80f502e20b340c6847080df003c037409f80e203240de82d100df09140bb404b844e0324038815900de0c8c0de81d903de06d40028013002e027c0258e171d1203bc14a828f02fa14040cf40ef82b236440648071037a0df4077404b8646027c03880c913c606f411381590afa065c0cf8291051e09a4025820d0ae60df40b48e18832f01c40cb80c8841b1fdc3228842809705646c98d97009636520b4c15902d203bc2b98e8a836b01c4064862500dd065e28086b082d31fdc421801f10f903be04987e10fde00843f3406f83b2089c064807109ea07b40f481ef01ea0b8417a82b105f20abc17d90f9065603bc0ce819f0026147c04f857d078e01bc0cb83cd09c2138c2648647023e43d41c08168832f01bc064819f0a3e067400990f909da139427983dd0c8e047c87a843f02d308340a581690cda08640cb846300d2208440e8833101e20a429482cb05d5065e0a5885b106e20543ff82cb036905a642b8069105d03be03880c902d203bc284819700150f1e0ac8e891d16172474740ef80e2032427a81ed03d203d417a90f905f60be40f782270f4a027c1e384f309c644e41e680ef00df01bc41385e30fc901be29387eb00de1fca293c0690bc6214a077c1591d123a2c2b180ee878f13d403881ed03d203d40f7816902ce0abc87a83c688c705643fc883110da202c03480bf1c7d0f1e05d8bcd016908363fb87eb0fda1f8c3f787fb0ff21fd410681470596149c175432b819201c40f68227065605ac0b383c7034a002428684630c1a160c307446380e207bc0f684eb08c6117408f80b8878f141c28f860d0c1213ac22e86470b750cae0648071044e06740cf80050a02147c0be824f0c11) (q (ReplayFast.packedGroup 6 0x7d20c8c0d105ca085406c815311f6025c054819107b22c3a172c14d13ce053c17982ed0cf2090c55c4215829e03444d1814d13ce0c7c27882c305962aa42eb8492832305444a8814f1346054c47d814d13ce13dc0a1830f226e1ec48b4811115e60e140738b07092a112c3c483c882231ec4227863881cf16442d284930936190206cc15311f6085410c8a2d01522c3a068c09702a605340a1814f01a2064407182bd11b6036426a84db09ae112c223844f08a2280450189f11412039c118867902220b9419682150432272431f8a0685cb13dc0a68285050227244ed85ab0709044627b8325029a1f6c3e986570b7e182c2c885a5022108c627483170baa198a073c14d029e0b8c17489e1048619e206cc14d0322038c0a988db057a03440a1814f01ce272400d8215050a0b9433c8775140e19b41ec82a105c627841218a090a521a441428215003605340a7831f065200d401c823101b207d4364815b061a1cca150c28505410b96068828502a6053407188db057a050c33382e90541039e0a6819101c6054c46d80d1012e050c0a7831f09e21324073830904fa0a2414089e11412276c0548a0707b2090c33c82e50b7e176450184b90cae1f643b9853f0baf169c32442e5829a053c07182430cf2054c46d83d9057a13dc0a186b315b614fc505862b0b22346c32087d10ca61dca121c4e9062e175c33140e78322038c0a6882d029e039c17282e305d227544f08679031b06340e5c4e9062e090a0c6c18d09d20c9418f84f106520c5c32386490ba2072c33185e10f01090e33187970cc1039e0c880e302a6053446d84fb0652039c10c857f140d04463208a0a81cf0644071814d01a2054c46d814309920af40c18243061e18e436f80e709ea044454a463f89f60ca42a091388c73007406c44c9829a19b43358a0701522822108c14f02a213220c8c14f063e13c40a88211137619240c885a70b4a02e2150c01b042a1c9a0c8c4f1063e053c10889bb0c8e19242c2814d12ea0b9c40d80d109f60ca44dc8639227226dc31f865f05760ae4150898b132216bc2868191130a14a46684191864a0ca40b381cb0322077232fc14f02a6233c10c8451051219ac2c884e902860c5c19687c30ed118fe0a78211137613c418f86218c42191a31cc14f09e20c7c32386490b0a206c31785d189d20c5c0298662842305340a7897505ce054c46780d109f60afc2e889b90512114432f86390a4a0844318862b08a20a2433484e902860c5c19687c30c7d18e6318828908a2197c3158669029e054c46784e9028613ec1948317227226dc10c832d061e1f0c3d886390c7f1d742fd46398fa618c431580970c7218fc2f98d0f0f2f16243164639829e0ca427d9139136e1f0c0a988cf07b211441448669029a25d40a1863909be1e2609380d48c73114427483170c721da613c875d8b7e198a32fc14f029a025c27484fb06520c5c689875d0cbe19e43c4852522721da23c4c14d029e25d425f866902a6233c0a18775136e08641ec832d07921f0c31c85fc8eeb13ec194857e8ebb19a40a78153119e050c27d85bf0eba14942fd87c3065a0846108821913162ccc4db475d812e344c0a784fb06521dd22e8c631029e034404b84fb065217443158d130eba1dd689c8d090ed315cc4db475d812e053c0a988cf17b6007400d89ad0a8626122e8c63109ee13a419283170ba2197c30585850c591746318814d029e25d406880970ba2175c4cc80bf0c5a316204bc4e9062e184433080968e5705340a789e901ca269a052c14d029e0292349c14d029e054448c80e5125114fe071849b141503460a6814f02a224cc0718920815313ec194853f2271025e278831f0c22191c0a6814f0cf202a43ae89a31626126c16589e7097e0bcc0a8895102a623ec33384e9028613ec194857f161e08641ec856116020f141e580610ed21cac34583c90d261a2404b80d102711da6223844f16120d3457946e5817e09f43728138815305340a786190c2a02a23aec14d029e184c052c0a513d51d6e18282070a3e198a3a9c21b03e904ce1ee81328ea3130421c474f8946047a112c22501451d1e22f84168e7700bc001472982ae000a1eec36307ba450a392c3bd20bd1c8620180bc8e3b080c0fe80f48e33138c27291430f760d7a388c165120208d2387c29f03b51c0e81b8a7f226904de17382a9149604da380c1bf0a911b8e0f181608da31b44014802f17c91b465ee802b18251b3e8158ac30d5b07dc059452d82a6053c0ef852c8d1f10842118c548c8b15fc2a7462589ee13c420b8609864a053c18f815104a202e2303c367034e152a2f1c18718c1172614f80fa8b8f06b442c4565a1b205822b1c36d035a2b42295cc6906da2efa13bc153029e09da293c7b30469096e12d8153029e00b40188bdd09f309dc21ec4fb09e20ea213bc00d00ad096e12d84e902a605340a784fb04ee0f1404680891186001402b814d029e00b40198be5087a03ea13bc25b02a605340a78015010e15340fb802d006613e45f68be517c203ec14f827689f30c940a9814d029e0ca40a886db00b6077c0ea80fb177e07246308c5d18ea06b41cf88e112720074568425b84b6054c0a68089076a0e5c232800089432eec0d68c3684b70e5c2328013002a096c1928153029e0ca4016803318662f946308bbf18d2) (ReplayFast.packedGroup 6 0x185c323895881cb006c5df40d9887a02940a6814f01fe01e463a809701022e940a98143063e13c40a880d90c9231e43168c810c66157c57d89b3120e25643c9879505ce0af48b186f30676058422782a081b301e40a6814f01fe029406c862d190210f463a809701ca03ac2af80ed8eca184c30a8af681d7029406c862d09d20c5c33040e98a1e17fc2a240e78a1e17fc2a340e58f261e548b186f315ca0cec0b28403047216ec5df850f06e231c206cc14d029e03fc03c8c75012e0544318855f0f261e548b186f315ca11c40b240d792ba15aa068c675072502a615482870e4502960a6814f01fe01e404b84f509d20c940a9831f09f613c419483170afe029463e86630c9e191c640864d015231e42c38b4908da26f458a8b55172a2e5c48582bd075e126c01a90550062043a054c14d029e03fc03c8c7d0c9a025c0408c75174a13d427b832502a61644319819b0c1627045ce8b9712262c6415d8039173e15d42fa876a814b13ec194857f18ea13d42748325063e13c418b85890b06162c3238c810cc231e45a4863308da2e4c5cb8561150d02662108a8c810305340a780ff00f2025c45c8080812f0e7c63a4081829a053c07f8079010231d431884f51545020604c809709d20c5c04040998152025e03c814d029e03fc27483171902025c33080990c2e185450640999176279a04bc14d029e03fc03c8c8109e20c7c32384e9062e282c4f586190cc2284a036c1f702a605341da808d00d902063cb866280db01b46094079829a053c03c808101da03ac3ba89771022054448a84e9062e029406880970cc6177c02985e112e625a40618c4d0ae6312204bc0d10b22029404c814f00f202040768153029a03ac462877512ee0f6410c866d02a2245404b84f502860c7c27886790c9e0ba43238d1312f615cc24682bf0c8234243e887d30a3614643b9832d198633c4223844f050a09f420440d1814a141c04c814f00f202040768153029a03ac462877512ee0f6410c866d02a2245404b84f7064a0c7c278864901a225ec3168679091a0afc68982e90ae6035c68484510a2e182c4bc40a58132053c03c808101da054c0a680eb118a1dd44bb83d9043219b44088151122a025c27b8325063e13c4052864912f6123415f80d10cf218ac1748d130ae6342406b8447089e11444b9896d12f2182c29c85d30a19035e0a68151029e245427b81430d160f243ea827d0512195c4b489790b7e2b6a068c4f1063e19240e540a58132053c03c808101da054c0a680eb118a1dd44bb83d9043219b40a88915012e050c2c880a512f6123415f86410fa21dcc225844708a225c44b989790b5608c44b3867905020e6a052c14f00f20204076814d01d6204418f84f10c8e161405285af0a19029603c808101da03ac0a7814d102205442d080b8813301e404080ed029e0534075881102a213a418f84f1062e12cc25a89730cf2198c33085db0bbe143431686490b5a16bc05c408180f205340a7808112d603a427a8a3c81030264278831f0c42054c0a7807901ca23243ba89a507b208640a680990cf2199c04084b70d26025c0a180a50c56123468985731a120344395828908a20f243b9863b0f8217f2068c153029e23245ed801d003626742a1898081530c7c278864e8133053c03c80e509f60ca404c857f1349026603c80e5029e035c4c6808102a6232425b869309d20c7c27883170cc6198405485bf0b121cac22880d1091a26a43248591013209e42ef85e10f7226844c98689018a0b4a06bc08100f212dc072869309d2053c18f84f106520c5c33186610b7e1624054872b08a2034424689a90c92164404c82790bbe1d6c2f087b9134201844c98689018a04e2068c0790d2611441448153029e039446483d90cda12dc0a1831f09e21dcc3e085f90b22192431640a989d20c5c3318153029e039446483d9043219b425b8693064a050c18f84f10652090c1188993134202fc13e8c4d088e15cc5bc85ff0c92314459580a48133053c40b831f09e2123424489a9133e1684324408182a6053c03c80e51192205c349814d06160bcc094812505de0bb433c898d13261dd412189a50e560f6406b801b031a260203cc0d109f60ca406c815101a225440408b1108a20a240738879029e268c0a988fb029a279c1928143063e13c4194821907b201e424986470c921614054809905860b1c0838aa914ba1a442d7801b145a059c373910303a502a643c815112a2054c47d814d13ce053c1798129024a0bbc176867901ae29ec55c85d100360b44516409981320f6410c83c9061e04242d887b10dc2048c06a40998432026203cc21908a20a241658079013304b4093810a80f30b2c24d83d90432114414483c9024a01e2040c0e701a205444a8814f1346054c47d814d13ce025c27b832502860c7c278821501320a1413e8281145a2ae455480a904862c3c33c83d9097e0444324860b070a124c2df8af30936113c040411182a225440a789a3029a279c0a185910b56169c5838493092a112c2e040e781a213ec194866d01b315fc587409981a20b9410a80d902a225440a789a302a623ec0a689e7012e13dc1928143063e13c4194830f226e060c2d887b1022245a41e78af3032228b400d86c7160e039c324860f0926149429e849b0c8606e4587815b07b2154c04c8a5d006a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1521ecc36b09cd0f5e1ec83d707470e8c73743d7847212cc1848d4506da0ee41eb44b38096155a16bc4fb029e169202ec2d705aa017418e82d705aa028402a43f98c66167c39782e78096279215ec2e70966055411c83f91d420af42d743f985ce12cc0aa85b7080e392421185ab1a8d0b9e1ec823905ce0fe2204c1c101e90b9e0b782e687f30fe4734427d823a102413e84030992399c74c8e9702aa140c1ff8465073e174c5c786cb1ca9174e0aa82391d3618cc2d081df03b60a7c55644c98ba613222eac3e70751174e281840307fa10640ab84368993100c2648e628b4305942af853d8e821bb213ec27d07b30f64733427d823a0bbc11c83a3088e09f41848d4488b3097424a4409823a0bce17984b3081239e475084590b5d125681387bd0e1a077c8178ac103b111660aa908920d60cbc72144098472101c73f85af042a097472442f385de05bc20442e79d3e0c2475042bb98a60cfa08ec2f3023a14f2108c7490691047620185050a062cdc10883fd07fe17dc648811d08b2130423284190a2a140c2808487087e43d430182690096179c31181db03be0aec17384951d32397401983b913a5125611e81650dd61bc481c84950066435a24ad02d1ca90b9e0258e5305ce426215dce4f0066399c7368d39073e0e4c1b6904912b5084628a84b30baa16bc24a8403166e084400b81550ba608f42d082ba8bab1254259815508062cdc2db85d3080e395c6a08033073e0db454a45d39d4239742e8c39f073516de74c84071d2516be74384071d1916b618a83230382312a2d5c70511e516961d482128b4314040ef85a50b421ef22d3c3050bcd169628081df03e207ac3de80f504a607fc0d2405d80ba0f9c02a45a184a62ed229ec2f30a0a324429e459986220c7418d827103a6068a2b0c5030a0215822bac5f303cd15ae37981f710e2058a2b0c42b044e0ff229ec04b0aae0f641868d4506da14f41eb45579cce39b469c836d148d154e1dc8e548a7f14fc4ec80bf128914fe06280c3124914f61dc83d882830c0c0a0411d801a103c08e80bc8a7705440a780b4843f087c050453988560ddc084452b95ca3ab2294c1630caa1bba27ac3050cc1139e1b68d4289b708f418444d58de61c5422644b5802e141456c4493a08e03aa246c6f10e2611362268162889f140c28085eb0bce11642658438889b069c5b8902687f338ec21183f10eb2411c24642f38a06124c20184b505e605542278e7f211213fc3c187b521b641641fc8e9907fa10642198eb31c92099422586ff1cba2e3c75a43f988060ee4816834708320cd422683f8889f13540aa84030a06422483583fd0866113c59b84d71c7229ac72944d782aa12da26ac15508061e0c59b84c908963952264c15509fe436c28183fd083240b2179c4b50a06398c0ab800d05e639b225ac4030966055425a8b371cba12de0198a3c896b055420184070f062cdc72b8155089512ce73784071cd1125e6a3848f82aa1e0c379848e892b3a7c2038eac89270bbc22381550f061bcc1868d45091f06b452b83c90e9512365728e6c8913398c71d8e65058f055c1634471882e117c05a4451873e0e32227c4031d663a042038ea3001a0ff42fb80bd0832033c0898e4b1cbe00cc4ff825d1d1d1136232838c889700cc0014447861a39f2204c30d1d3d0f661868e9687af2f4419e43cf835a295c0c383c983be2e421d6c49d01f105be0aa80ad02de42ba1d1c30d1d590e6e2379098870b077c387902886e70e241f9432f847a14ea190c1630b2e14d2187c1af047a058a186c39f01590c2e0198e52861305548448783015a1d54379859f0aae0592179c39f08060ffc05e8465022641540198e4e85df398c0ab8e6d073e13fc8b1833e85d30dac61542e7873e3a2a172c46d05a70e7c25642d188da42ba163c78304ba0b0e3468a29057f1ab481542bd8f061bcc0b281df0577076c154c29f03990a8683c906b0e210a2612985ea850f106412985f10bd50a160ed828186420ad213ec36d035a014213cc1f10cc909be10f805484cf02d487b80bc84870524372421582b21ea20f3c159092d073e0ac914e839b055483e41cb802a139a0dcc00d03cd06460aa9088831b055486b414383fe16da09fc225089904e61eb90f8826b07ec2cc40e98a2e03a2073c51701cd01a624d8068825b004c57e4129839e0c8c0e64127801a1e6a092c4c10745044628b813e821f1444313410d8a420eb2085c30704cd0426290826e820f0a7419740ff895e1ad2076c46508321002075c371067903960d181a5037a06ec35440d985ba129c32340a9862a0c8c13640a5898a1982040c573189901e62c584330801019627b84fb0a560dec032406d917210f4052814d029e03fc03c8c75012e02040a980d918ba1b6c5f2802d01ca03ac640862d0c62157c3c78793205e41641c9839100da233447c848f05ce02a2036c3b5029a01ac0368c131186178a075c14d029e03fc03c809718ea13d45518611087a05340a780ff00f2025c27483170cc203b2072c079029a053c07f8153087a025c04084e9063e13c407580e5119a23e4482848f057a043417384b70dae04d438f80bf01820aa447789030c22186430b83730c8e244a075c43d029a053c07f8079012e02040a8894f12ae2474173848f01d602a615e80a881d70c7c27881510c22) (ReplayFast.packedGroup 6 0x2ea038c51100e11dae00b876a840b004c28d82048fc7004c56c47e185461f7e01983cc8793410c52b4185835a1c34385902f20f206141e48a568d5b29543568b628e57077c2d046d7a1ea13ac08f459d82b21caa26ac017080e08f426a86d6850f101c11e859d07e20a1c813428988320a223eec12d040205141e947db8662014a3ecc01515b11f5e00b90928883160c22047cb87720d1a2b6c56d0f95013612f815921060854517902f00991f2e81c902f068e1f2c0c342058a9a080413f812d03b20ac40e1863482af13fc1b98a3c8293055c51e404d847208bc026414584d608140d240c7828a0524063452388da148a30ec6670cd218723eac54b045615fa291c52315c901c628d80708eb7160c2ff85b28c3f41ac3b082350eb6187a3e9c7a5025a19444f945578d1a155a0c5c3b903151f46326861a8dff109437f47cf88de2a3a265c4cb0cb51a4e2c185ff0d251bfe13286fe8f9b077c370c6e103b51f2e0d38b8a857f0afc8464307860e198a3c3c25f02b2420c3c387828f93098421287c88adb15c42b641b7865606da3e1c25f21391bfe23686ff0dbe0fd23e0c3a11c150f360ac83cc8f7b00c472e45ab847216ac2dc46cf880e1b3a349c51d0d251c9601887248f770e846ec47b997be0582184c30902c11ece0ef81f70ac9155e0d785568f63132c330475d84c21d723d7c25d04c23f4a3d4c23d04291e8e0d7815513ca420c83c829f11720582078c02f024603c405346a98d5217922dbc2390b6d1e862ff80e90a9608ac548479d8be224ba3cdd0890f6a1bfa249c49313c91e5e018802d1b711e462c185ff0b71107620e81dc8f1707bc11f47898bfe17923c3c68d057d1e1623983928eeb17fc0bf85b901b303642da477381ea1c743b2c2af03ad01c658b81bf02fa01c40bd404d809a0622349c5eb0bca1a4c8a145bd82b2428c3b244c98b7a07bc264476b8a9a080409c4769877a454a3b2c25d042a2cc40c440dd82ae03723aecec904ba3cfa3adc631047216ea3acc25d14bd1ce67cc85112009168e2378033073e09f2182c3050b451cce14f8ac28e5f055c861472b84ba27f2393c1ef0dc203221e6c25d07991c8e1b88a948e233a942878eac8e1f0e7c37647058866450a377d00f0a1e40421e0c3c3078203e2376d16320b21e4419d45f58bea2b0a1b9d16321660dcc19f427d84fa0cfa25ac155147906d60da84b48dd31bf40c446e7874e00a486146e585ba18a2369c631142d03c636980f08dc3076414f8a4e8dbf42cc3db46d78ec61cf436746d5a2c642cc367cb0306791b2e21287868d93097484e46c78c620ce235ac50f1f851ace0d7825d09ce1bd437d907920d605844808ac28d5317ac349c3010b451a4613086fe8d1700cc237905682570e7c09546898522183a1c5c423147a13fc86d90b3057a0e2c1fa46798562077233ac50315bd176e0ac85da8cdb11bc1dc90508ccb199428885131e21199676a850f1db1197e33285110cbd1996794850f1e59197e2898f6884df0dac13746559dae144c78b464f8caa193a32bcfd70a1e3f7a32ac5110a264072327cfad0a1e3e9a31cc639202d1916787850f1e2d04ae019846f0f0a101c0954643847a0a860ac82a08c83056451e463f9ff6143c800463d89a204f22edd0d70bb518e6287901a8c570e9c0f180428b5f435c2d746278052393a2b2c1af0aca320a310c40702e1186601580028c2b1bf438986ce8c27144c6fd4603874e159a1bcc40706f117e61d381e3173517de84890268beb03c436a87128bc707440bb45e1819e031a2efc57303621e2c29942c382ae0b0c3c145db847a16ba24ac23d0929116611e84588bb3456c2b345d784ba06b42e9cbdf02c50f5e1b683d68b6f18c42d045af8de21c4c38845ab8be214d22aec1af0de21bf42abc1610792320a29ec74b0e2a069c4af823489cf06bc273452b834a0a340d044e784ba062225ec269034912d60d78a788967153428082010f4a04b425e827e888f101c26d43d797a20ada1d1c1a1034a0a340e9437f9f1e06c47bd432183660c82150d089054227921aac20103b10d2e1b881b315a10c2629e855c85e70db41a342bd88460d2a14bd0b901d509f6585873684df108c1a4405984fa12d402c411d89862f22058c419021902861b384190211016613e8059023901760d781ad1a85016617980b10a06100c1fe8419086609bc0aa842b085e145411c8505001a06e456c82bd00ba03e41aa825106460a4c14b854f01420f9402c81df144d0bbe08980b684df398c7368e711c76055c1cf826513ca42243c190470d7e1a3419d81890196008469c40b184720bbc22383a3061235140d681630dd640bc0c480b104ca391a058c2f30a0608e417783d7096610cc1fe8515001a02c41bf81eb04de07621bfc239025e077c37381650de20dfc8b185f1067e028487444b39a923abc1cf81ad0c790f5e1778155047239fc73e8ae50e7a1ce4379875502ca167c0ef86331d0603cc2258e5086ff1bc437791630eaa167429540a186fe02841ba854e85af13b42528212857b13c416b412f825e015213ec11d057a09f2164c2950aed0af628a82bd0a060f5c20183fd07fe130411c85050a02003456c82c900ba12cc0aa82510646070c14a8297051602dc08984870dd205940ef81db0c46179c21f84f308aa1912264c14f02a6)) (q (ReplayFast.packedGroup 6 0x9b405f401b82a6054447f8953003628da061c0e309ee13a4192814d029e0c5c20c8439046609b4192832903a2054c0a7838108ae209c36d80c304ba06c466840c398c22fb401580c28463038c09b80bf03970c9401b84e909ee10e4199868700a60ca40a9814d0b2a072428b86b70832038c06284fb09e215fc1a4854f0e9208c433a825b000504de0a9814d0b2a0c9418b826c81c713dc27d837a806f0f140628153029a165427b84e9087e00dc37e87130f6e072c0718865194e098465f40e3839618440a9814d0b2a0c9418b827500c2053c193829f03ba07dc8158ca7197e109c2e7902713be265c32982b901c604da193c325062e09d41938ac319b50c9e0a98151084e2d8c4788949194e006c0c441cb82a605342ca8c551872072c81581f703ba2b3c61e41cb82a605342ca8482806f054c0a68595078a436c0e585f50692120c1928153029a053c1948151064e0f4400e801f126224ec0e4882b0db6096c01b80e110da2f922fac483084e217465f448398aa30e412f8c3c8397436c0a9814d0b2a0c9418b82750396054c0a888f1129200741a441cba1b6054c0a68595064a0c5c13a84e9029e19ec11985f509060d1c1da808903961a3e12d882a8cf71a3c4338c448beb30cc2138c7c890705340a781510906245c49380e11055120e0a9814d029e007441588c701c2234a062c153029a165466480c500da0a7c1598c6918821f7c6554185905630ea062c3c504b619ec2fa825b1882054c0a685951956332412e8ab719c6061467680c50d590616620825d0d0e120c0c28c8e8beb0ccc42b887a890731043438053191e0cbc67443c5977605340a7848304662efc0a98595178613a427d8bc504ba17d4232870d178e1dfc1e2808c8eff054c0a68595178607dc81586fd07721dfa3bbc4e902a6053427d83c501111c360a9814d002a022404383b503ee40ac8768a8e8beb2eec0a9814d0b2a2f0c5e2825d090601b414f8ac30e1a40e481785f5178e005452780868beb054c0a6902b03ee02341da8af51531120e5dd8153029a16545e18325062e05445e5848300da0a7c159826d178a2efc12e8ac30e2642cc019846f0eee17d4060894a8907215c27484f1090521ee27484f10666120a43cc67b030d21d61de87ce8cf740bc33d482790ea209c6594875835a06c464b4873a07220c2438c76307e90e0627b832509f60ca41c081d108c521be41589fa8a770c9418f850d14ea144429d486d829a053c07e4733818a15ea0e7c1cf10561194389873300d91896288862490d7054c0a8894311ce006c294476380061d8a108c4f709e2105c0a78151016e004431240c590561c4a061c003042102fe0a68151017e251c49580c512a502fe05f8abf0182277205fc0c3017e27ba433c423084e33ea432c25d04ca336a431c35710bf1ed441a485d84ba336a42dc34700061d2242bc4e9029a053c27880fd01f60acc24046e9864a0ca4574404b80961ba203fc04b00fd21560258be290a7012c5234437809610da428c04b187d055e02581568c33012c30c479b80961e6a168c04b05a112de02584b68e47012c39145d180961742249c04b09251b2e02586ca909f012c85d484d809627da373c04b0dcd17e602585f88717012c1c545d980961762425c04b20811cee025873a852f012c14b439b80960e6a225c04b089521260258ab48337012c0cd484780962a8a422c04b14791b6602586d88e4b012c3924843809642ba381c04b0e052106025905e888b012c222415f8096057a2eec04b0bb920f60258b9a8d03012c340483b80962b8a41cc04b129920de0258a488cf7012c33d4677809619da33fc04b0cfd029e02580a68f07012c3c1483580964222419c04b206d13fe02584fe9063012c51740038096000a417c04b13a520b602590549057012c86b43c980960f22414c04b04b628f2078c04b01e114ee128853a904f06cc0d88c848f8b012c3e248258022093c29d482380962a52410c04b2185207e0258a86903b0a6c306c22303a1117623285368837183420d845d07f909ee11480a282d7059c0b585ba848309ec11782409037206480684731ea12066237846d1eb512be2578648902f09b425e8270902b19842f2481383de075a408c2af03b91ba603f86e88cfb1034401415582aa19f23f9c69d22c6009c3f9833c901f02d405d84a9023d203628c850c9017127426280f890132024798846d1e4d20262399122900f201c7ea84731e6d201e236846f1e81115679586331e590b86170843b08aa0d8231ec0870c7a022a0cec01303390fae1f59138900b12bc08f48038b0e0ffa03dc05707c201ec10942e982aa0ba2400c9bf0b711ffe01683a107251ff6236861a8ff70dd459085448ff3086c3fc4193849e064a3d0c113025d0bb628b87a084870bb412145ad8a3616b20e5c58d039511062878440828b147c0a2475b8a1e1d6a195c01106551ade19986b68ff3040c18182068fef0a5412847f58242040a3f2c0cb0fca409a3f9c0cf032d1fc6009800b0fdf14243ee45af845e16ba3f6c33120a51f763d2812d04fe12f417a89f28eb30974370415982b21d622a6c159096d12f628f80130402153425e87dc8fd707bc6e347e9835e1ee2264c00f09911f9e1f48b328b5f05642d744098a3604b4009854d028a070c20444b3802612ca3f2c239019e) (ReplayFast.packedGroup 6 0x3c6004877281df00241e040e580120392071c0090d550346004871c818300241e94097801218d2049c00906310226004813880930024024406d801203e2032c00901e9016e018800280830024280914309860f741fe8561075900fe23680d0807b0cfc01dd04705cd00e61dd9152806b21cc15e4021877228c200fc46d072500761b588228037146441d4009887a016c00f801b003a2f940048c130112025c018800500ca008441d401d80b605340a7801c8037016c0a6814f0036007611988568037007c02d8009074200b400e80e300b6002460980030e7a0e8401c803501821b64634833b06ce006a01cc03d007500d60a78151123a054c0a8893f007222fa00fc05b00da00ac01a83a1003e20842018608803f01b401583a1029e05440088093016d007633b86a1029e05440ef80411042100c05c82391046212c01f87c5003a007c60b8167127100fe2c98bc0807b054c0a6814f007a25bc01c88d6807b054c0a6814f007e00f44624035801200d418f832901de20940fa40ef8742161430c873d0eae00ac0a78151047e20844118403017208e40778c9b0d162dd464940ef8056038c0a9814d02a2212c0f18c2902462f4c496801d11ad01b603680e301be016c0a9814f001203bc36d8bdd0da2112c07887570e7a11bc5fa858d030903be02d800900da038c06f8325063e0ca418b80ef17ba445c36880f110561194237871317ea2fbc2bd8537180901b6036805a830b2dd45ff406d853e01b412d80030eae11940778a8f00120ef45ee413788da20b2049c403104101ae239882c80c711cc078403b82a605340a789cd12ca00ec468405b829a053c09b85c9026e05340a7805b04b603f202dc1370396024c1cf805b04ee06145f7405b826e01ac071825317fe016c66a825d196d016e0a9814f00b6018c02b81d5000a1ba20e5c1370742024e049882c826f0c5c18f82b5105201b2092c40304f903be006808982a6053c04440e382a6053c07084f917c103860168844818b1bcc3c1409388ca21b2044c43d00ad01ae0a6814f01f5018e0a9814f0db500de2c485ea8043006c28c84f709f60e0a00dc01b0a3200841b18005066200dc2c6853a806f006c198851914ea0842010c3310036146453a8021001200dc0358624806f006c198851914ea00842888037024a182201bc4e900360cc428c8a75004213c418b86630ce9006e00d84cd001213a427d83ca804313dc274910b01c5006e004832502a6053418b801b004209b401b8bc517762f0c5db8bcf178209740d789c311ba018c2334037864a0c5c010801b063e0ca4044803718722de461b855d1056096c017806d056630ca035c51d09d213ec21983cb06b900de00d8827064a0c5c136803708ae01ac1b88cd080d70c9418b826d104e01ac1b88cb2806f054c0a8803680d7054c0a6825d018a270c46e806b144102264138009064a054c18b81511836303c1368c1f04ba00de23188dd003a24d2010c01b0012054c0a784fb09e21b6c04380890766008401b8bed183632dc1b88029074e208a010c15302a22fe46128d0101260e9c47e802111c100de01b8325062e06c41b8845704da118a044c153029e1b6c5d98009176e2f4c002814f02a203bc37340878662424a01bc153064a0c7c1948317177630e45bc8be1181e00dc0d8809311bd00de192831f06520c5c5dd837116f1006e192832903a100260a9814d0b2a0f140048331002a021c0fb801b006e0224418874b205e128481586870905022601b80e10111038e35b843a81c30974812902b053e1bf4347806c81130cc404488651485030e817883081131a1c50c8c88806f00dc6534061873e20ea01bcc39066214640a9814f006e321436d86870a222fb465f86b7005a09846578425039d00de192831704da0cc428c8a75197630e40a6831f02a2056c11e825110d614fc1308cbf0866084200dc153029a165400d884504b600cc03682b318c1006e0a9814d0b2a0f140048015010e02241da8037104e0c9419481d103ee006c06180c502a6053c6688c890aca077c02d8061072e00cc39140c5864a054c0a6831702a20974136893513862374060801d14460d3423140c3864a0c7c194831716f230dc296856480370c9418f8329062e006c5bc8be1186e02fe01680819056157200dc82703ee020400d8bf8810307dc192814d029e0c5c0408be90aca077c1368bef01e609742338be5138603844bf408183ee006a030c0f318c900de27d8329064a07440fb8153029e13c436d8037075e02fc030808106e23402040c15302a20dc45fc802d074a020400f8021804222fa05fccb317da00b465b8573074a1b12030c153029e1b6c0fb806117f200b441586fd20560974668408188ce3342030c1b1030e1bf437c869d14fe44d40a9814f0db613dc27d84f107060eac4c18a3317fe00ec0124037864a0c7c194831718722de45f081b1003700b443c4009878a054c0a68595064a0c7c27d8329062e031407180bf187200240e88b7906de06c489c8081147100260a9814d0b2a02fc61c8ba3001200dc07180c5078a0184192831f09f613c41948151026e1a1c02984a103923144324836d189a237c49b89c5143a28ec31d81cb0afe006c51c84bb0432090a05fc0c5078a0db405f400980121dda05fc0e3018a0f140a9814d0b2a0c9418b82310186))) (q (q (ReplayFast.packedGroup 6 0x2e471a90b3002e144c28785010e1a16643a9882b07122e0471480410a6e09f407b81da8eef106414e475d9c321c4612e8dd8841f16441e6820f0c251bbe1fe8e288caf2b941cf87ac8c9f0ccc0294645802a2d8231fc433008118e671685111bf517d670584b31b850fbe1b6883e879b1dfc31f8711079a1bbc01883bb06da216a1e6c3cd002e1e121e6c505079a2b643bb43cd87420fbc2fa863f0e2200c400b877f0cae191403f86f107990fbe1f786ee8beb0e841f785f50ddd0fbe31f871100620eec36c88210006193c3ab8639071f0fbc1c7464f8062140c36c8b6b104117d628083a10c7e17d4388463f8eba1dfa1e6c64f14ae077c0ed829f079a18fa3aec75d0f051e2637886fd079d1dfe3bf8dac8f0b195c31f82c70c891dfe2878da88eef38cc2878e2c8ee700343d0475d8d1a1bcc32784b3079e195a19bc39f09fe458c19b474f8a061d1633f80030d0a1ce639e8b748e3b0a54024452f862a1c721c0c52f053e3e6439c900709fe458c1c083a701923872297c7391f320dfc2899009200e366c2b982e7092620d4396906b0a5e165c11a44d98a261362390c07b15b112161b884848e3f17cc42f85ca86b70ee41ad461584be185215fc25f057d1c0e0d181a5034e07dc381471d845218f238bc0331ca1016e02d87828e071c0c3e384448e1b069429583a3062a09c22fdd1270bf512be16f84ae8aaf1bcc2ab47058faa151205bc0b701790c061cf8ae50676100c1b380e8814b17fc27d85eb06020292380c23d0db9089e0ee827901a1053624e822702991be62ff850f0a2e039c2a583e906f51ba601683a10e4503e61b580f90dcf2dac1a446dd8366058a35fc413100111fe3ae86be88870db422140af88fe02ba035c03300d50d1e01883468a7707b429d4069859601a22d9c0330f09053600b814c8a83146c38040f5802203d202ac00d00a913ee2c184fa894f143c25344d38a1e1e4222dc58b0a810c1e269830681eb04d407a42d98bfe160c28785b305b21e42004c45b0b1610cc1ba84fb00121002368c423109110b60f18a5687d70e941a8c02d026d0b8e216806c845b08b41f542a78742370a128c25104cd090615c82e3048208bc38b871f054d01a6034849b06a1054e0a986d11f92108c7e946d1884a109c7e046cf9dee097c78d46c59e16097c77846bf9d76097c76446b184ca400a298c72d0a6103a63ad879f01d11aae28e843306b91a3e23d806c8cf711dc20783fa8ceb11bc392426984d609a403240b7816e0ff2333c0150a3a1c12331d16321661b3a32ec2e70ae6437a329c58b080119261b683b910b518ee1278c0a8887110c15b4637805a0e8441c4635863607c41e04627802e14840d04055822601520cbc69920f2411c01380cf032d02be19980af05661e6400581030106122a082c6a1208e010c19f81050e4118960f18619874a2552245c3030915072e0d981ca830b0cc40c242f18cce0bc40c14609805a20b22fec1f90e0516e6127823f032620742dc40418a0601022fac03110750bee2f585e705f61ec21a2c113068903de1fb80f701710e4e1cf8a5b0725172622587568b8b140c1b583c51565021626880850281168625484168b27101c1684145802605122c0c107089d159617a82ff01f505461b581508ac30cc43eb4347873e0d1a2aac0310db91506002853f8a3a10cc261c40107fa450c1ee84c3093a089c03640a3a1ea003427980a28a7707a432e806488c3118430540c1843a0c8c18a80c0869b1afc83587e485db17fc28785830a2e1aa41a682ec894f17fc2c18791094e16d2296c3311019025e17a817f02fa0a3404b44fb8a2e1e221f8c76307e113e61d382b689ef17cc550883089e30ef41d0915289d30044195817d02fe088c03244bb8a42221a0c9c011032512c628281db03b205fc2aa821d04e9128612f8ab684871ac41958242890703cc3d9879888e304541334463834e058a22bc45706d62c9a22bca111ea510fe1d381e30b4110f61cf87ba887303f42e2810087a7003408983530fda171407e43d1801a044c05b8b36878b10645b4833c824b0ff42328124815f2e3c23f82b3015e04021e0c1db03b20abc155832884a30c741918250841f06cc10743b3873e17621d7c3b902a10eb61dc8836875706bc0b1437f86d60dfa1c0c56706760dfe1b88d9a80f7001403d4347877620e2194c1fb00c90b2623b8ab08083010420040b7859202da03dc11300f50c9e1ad84270e8a1ed43484325874a066a0e4c29903910c7e26183ca8633140c1ff43178666001c23880bc860b1d4c3cc42cf859e0bde1588064853b161c3d54293845615042c04283850617f213ec74f023e14dc27084eb087509de14e863684eb0b3417b806484b7078c1d285730611065e0028163067a08e40cb4243826a019415780e284670f8413d42318056189a10ccc35106908466bf8d89047a35d20e7c37f035a06cc7db41cb835e0dac6c041b7857209020c2c1851b1a0dac6c8418586e212c20b3c1af1b21054e7708eeb08423b8a0a8c873068d053e2618718829b148408683dd098601b201bc51d021a042400b81a5110e05340998543006e0c142f4414d89c6118401b84f50bd104e60f581fb03ad035e2b980d7106104761fe811d0801048e18d8293101d03e61b583368013002440540f5801206da038c00900e1) (ReplayFast.packedGroup 6 0xda48158189084e0cbc5b181ab0352173c0f380c7042a0ae417891270505202e56c8de8900b06b45b78f431e9220061b688528efb13fc10482e70f1a411c3c18715106240bc3eb87a71002140c2c387df073e0d94815833b034e07dc1b381d90a92077c3be48019a6e005419980ad15b23482107cf2705ce411c3f284ff041e0824727420f8666005456c820e8fd300543af8aea8fcb3c94795839f056e35823efcf6f1d8a0cbc7a447d784be099475e40ad874218245b980ac8fab1c3c378401d874200b400e47cd879e35ba3e4c7c71edd05be203816e8f8f101c0ab420f81c2377a077c01501de0d8a061c0c3041e3d6479f87c71ed60ecc7b847c78f8e0e2c76447c79e9a3d8c79787830e2a1eec7ba87c5865e3b223ddc50f0d6d083e061820f1e6a3cec3dcc39f05ce411c15b8d628f47108421b455d87663d7a10bc36b042e15723b8cf531eae0c3c7a146cb842e1bc2107c83105ce40bc823820f0167097c059420f9e863d241cf82b71ac906461b281ad1ad102ce81581f70166420a061c1910d96030c7b58f7105ce411c3dd40c38f72083c3b887a301851dc67a3825f0f8a1614418883521061a0c855829f0ee2109476147c59e8e3da4203823d0f923b0a107c3311e52083c796865f8cbe4422107c20f1d711b2e0c886cb1e5e3cfc3e1cf6b0f7f3d3476484e70dfa458c7b887bb961a35c2365c1910d9603dc3dccf390f6f3cec1739047161a358a07bc0c304be03dc1b281ad1ad5030e7a38ebd035e030a3dac1af06c91b2e79384598d6e197c28a41918e5a064422c8f2f1eea101c1868f7088b3064439686cb080e116479e46cb85ce411c3658ae51d891166418902f09fe0cc47a58f6f0f86397400a870f15b200b46f541918e5a06447978f751e9a11fc3d441918e5a11643da819120d61edc7998f3d08fe286a3dbc2e709fe20c41869079208e416481784030f6e3d846b48f45047a107a3dbc39f06760d9c2c683ff16ea11940188451079e34dc1da801515d51ed67908835106241ac8178eb90d5a3c8a22ccf3b1e563dbc76284591e911cb61988a748b4f147c13480650b4e43e22d5c78305ce31ac379872d080616ac0b140b18c4e12ec0fb825302be1e6c1da80b08f6713fc86d842111e51ec611e85d68f5b02cc11a420f884a099410746e38de21b8a303c5f10c0d1e9e0d683648f430e9c01e479f8f9a1ee2061c0c316d91e461b6833c8c0f40e481783490c0e062224ac25f09291abe28785870d5d136619984d88f0b0dc40d9844481df03bc1b0477f88660a72038c017002201c22b5c15f0ad61e0a140c58b05011d76287852c8bbf0dc42ef473983422eac073471180620ef441b46f5802e00c4280883a8cbf3cac2c8865f1ac21bbe1b888528dbf18fc00a8e4f1e5600c4368c39f02491ae644988708d130dac075465b877218da31cc3a11a5903be21580ee899f133c32d461384720412092c58b024917de12f85f7205517d62f286890bdd170683c868d079d0b7e16f88048b6f360c6d081af1af115f61518234870713941c144df893e12941fd421f87ce087a21ac58714e50a4e32684de845708ac1498a9115d615f2171c43505c516be00687ec8af71d4c0ee45578a3229d223ac58d08ea2ac229ac7570e710496219812500f10ca63cc83950651053629083fd029a1002140c51f00f210cc0a683fc8237046c140434d88060d3227bc51109910e0e27184c107060d7226fc26514aa2cbc2e7449b80760cea248cd7f0a9a358a20fc1ad02c506ee0dd81bd00c9028627b80a110c5104e26985b70eb50f561cf855e878b3c742038f0c86fb3c0c2038efc828f051c24d85c084eb0e7c52d8450809307f4101804904ea076a1abc033006236d2190c64d01ad053600b814c852f1cb483c837103660c841be427d88321e6a10bc50321b6458c1e28348804f009c70c420f8f4e1b7c1ab4209806220aa07bc7cd0fd103ae01883bb10b5009e69680f71c16009c0758638804f34b407b8e0b004e08f40d687110a5103de6ec8027041203dc14b823d10dd03de28280f71bf609f484940f7841216bc07b4209830203dc14f80270a0614042fa84b303ba076c10b802f03be056c6f487bf0ea60e5412982610216122c2f78e3481ef0f5438590790e2620ac10480f70c72083c0b181ad1a590f56013857b052f18e407b82170be909f631c80f71c16004c10b8dc2804f009c71942179bb218e407b8e0b1bf6085c71486d10ac2388210bc0310c7237ec07b8e0b1a5a140c0018749052e100c1fe856108322acc710420f8c7208f41e64209806217d207bcd2d01d7009c719850303620dc407b86fd0dea436c8b1872d01d620fc29a84031c5217cc1fe85c51c6a10cc71040f78eba2ada013c0271c1616441e68613006f155c3c140279bb216441e68d2d06e2143c2808027080603ac39a903908261044714826f1c42005c0998419042d009e2c88d2d041e08e41e683710c2606cc01b8e2101ee1cfc34c90790e5a009c45a8535019e077c2f880b906720b7c07f80f3100903de2c88d2d079a140c50a826f08321bba01bc5911a5a083c11c83cd06e2184c0d98c0117fa141400b800b09fe1a748b190b3004a009c075855107aa033c0698491017203dc22d8e191c5215344158de9071204541fa8419083e00dc26f82690d720824018809481ef)) (q (ReplayFast.packedGroup 6 0x30c795839f08aa14e400b8f2f05ce20d40588853208e1d840e1822b06ce0cfc3e8860b0a8a100c2328318824b106409242898d5e3c9a0dbc87306b50496129879a81df01b41ba80ee823b030c1f482051c9e1adc795839f0de9030e00487b7001206dc061811d1e42049479a8f41100e3cea092cf4108da3ce419882d11e7a12b409283a100620a22168c3311e8211b479d84130e4a078c144ce510fb23782092c407065d047600481b701863cdc79d811d0f723cd202fcae500be167a08ec39f0b1610cc08e81250cce00c472842218b16195a0dbc0090f6e002479c80c31e423ccc11081b71e760b9c82382878f1a0c02110cf370f76190c79e41b79e7a085c79d40c5818a1c02054c4c50be900260548009051206dc1688221050e0b9c3c18441208e1ca40a883870acd08862698430836f030c00480a905120a0c243846d09a60b9c41a90792156139c0d783ab044205846118419058206bc27f90590ffe20c481785830b22320c1b2820b04a607942f787070c9644340db821889cf3d4c4038f6689a70cc4236883109fe40bc82c87ff09a6082427d84e71bc61f6472944fb9b9616bc71c44d39bce003410487ed1cb1121e7a78f6d035e3b2c12e836485a30fb4404884f1e590a26054800901860a2421882d108da213c26942d1866211b427f90590ffe2114018884f1cba1f646f54289851213fc41990b321ca0b44611840308321d6c27d86310c961ff2144c7db0bfe160c7a782891eb510c67b982171eed0cbe3b1871a801300241978f5d1ebe13fc8b18b0d1ad10cbe00480a901860cbc2188383090e16a61cf84ff0766458c15b8d6a890f16a47a944319ece188c7a4432f9e520e0c0dcc57f1e490026061800903723c9a15ccf511ebe0e7c27f9163057106e67af8f450372197c7b041b998421d2427f40098152030c36580090bae0e7c19784ff22c60adc18684030b1602b41fe83ff086206e4243432f9e8613fc173883522c61e3483583011eae0cbc75f45d79eaa20d483587df0b3b13fc86d8777205906e60dc8d208013162c21985d70866162c08e83fd0cce1aac20180090b39175e7a48ec51ada175c11e87ab1edd1b2e79583e90b161b442198031023a199c727465f906a41ac1978ec0870710cc2c58079023a0ff41c18bc88caf10cc05280788c7f15b44184187830e08861d988311e8640bc2738ebe830f15fc7aa40a9830e02a40618221006e1792311c831205e139c76245e590620b9c8179079079e35aa2bfc36b075d0a1e3e38f68830f030c0548221050e061c3e4821709a73d5c1c58ec6830f29d428785ff030e17fc2c48f551e920a260ab840309a608e421b82890429116602c8356850f0cc4061858914ea13fc4188783106a42cc81786f30e2a1d543e68217050e3d22110c2211e523cac1cf82171e5a11642ec8f2488b30cc432f42219e5620cc27f874122c6085c11043098cbe085c796422186023cb210bc40702ab00ec57240a9844202a47938f5d1ebe0e7c0d785730612077c0ec857f1ad102a6110845901521adc1eb8155042e16a61cf81af0ae60c240ef8d6703b215fe0fb85de82ab05547aa43d79ece3d4c1cf83b907ae35aa0aac3b902a9110606287708153030c11086b70c7e00542c4843307fa01e428a85a90bd6179432c86230152429a110c22108823c9c7b086431e8911061108525018611042bf86b70cae1b2c1cf87350c8635941dc83d68e6b0ee41eb8d6e8d973d5c7a1823d0f061bcc20f8d668caf0f347aa8f49047a35b41b686cb083d15fe06182210882162421986b70c7e0ff400a84030afe16761cf8ae5024a1cf401887bd0e2a394c1978e388aff18fc00a8525079a3b1472d80311e9208f42ce44418d6e1b7c1f4c2e7208e1f92110c0c30bfe143c39f8f271ebe442c0c3c41303be07640fb8221088240bc0c381a701ce152c1f4857e88831cd43c7830088270e7c20984030cae0aec318823908811cfe39f80c28e931d048b183008e7f143c19986728adb25742b645c189fe436c1ad8eba81ef1cfc2e087488187030c07b87c30f8a3d647bc8f71100f13fc82c883521560b9c823846d073e114419d834318451f167bc846d09fe41643ff8ded001a08243f68e5e8f87030c07b83ed0f863d04403818b1e6a13fc82c87ff1bc200343f68e510062215479d47c3818603dc3e187c5106a42ac0c58c23084a3afa3e2c7a31eb51f0e3e180c30f8a03da3ebc7d706c520161d0802d0dd91f163e2846d09fe41643ff848f1a4235b400688550fda1fa60188d368faf106461147c5906240bc6b981ad16de3d3a3e1c0c301ee0fb479888090f86062c79247c39e5606461cf88550c1200c46ef85af1c9d03de07b8f2f1ec6064423fcf59070b3dc41cf82e7208e0adc6b841919e7e1f0c79f83851ee20e7c17384ff061a411c82c840316ea0ffc01884650322397a1c2c5870f063dd47a687150f8903de07b8f3701863c8479d8f4108fe3ccc1cf8783061a1c5420187d70b0e3cf411e838503351f5e13e83fc88ff11fc799477d80d20f520c8cbeb0fd103de0c880f705051ab60d787d706c90da62c380ac85e33b0c3568f4685073ca4107c2e7208e3cac5868d608323083c141819085730adc6b441919d8209940c84283841e1df42928831205e20143eb87830e2a20c4341902f0d7640e46b38d651a9a) (ReplayFast.packedGroup 6 0xcd41c744878cee1a840018795074a078c2af884b008608f4034447d81e6077c1e4414185661e641a9809f08fa05021c2c149036a0604159879901e60e1410d82070606027a242c2b30f321fe407940af815e2d9a23fc3b90f9d118e20c8b690f21116638a8782850700cc1dc828288af3bcc5b68ffe88ab1a3438a82be889b17242aa444588de110e1dc8840888319e403240678a2e019a0a4c033029110d63458fec886306040d685b688130e941cd43e98662155a1ebc4f121da30b21e7c4f1075f1a1461043a380061d5c3b44319863219da1c2c1dd03b6086c10383110af50e0e0d88484805700ac0178db686df0b1c6ab434f858e37521a3cd9700a63652197d01f085a36aa18cc61310950a1e1b8844484e3123c6ce4269835a1e7a115c02f1089083e4158614836b00040da820f05d215fc7a182711acd06d605980010a4206d41348f331e7214841158d6284d306d4000851d063206d405985e4836b0004290851d01663ca47908f23050e3cba0c8c507215629420c3c0010322147428f82e9030e15fc79a41878002064428e82e9030e083a0c8c00105d2083c0da826903223d62134c1b505d2083c00082e70a0e14040c88d6706e206cc14b8268836b0cbc10782e90002148479f82e70a42141c2808d6306e206cc14b81b4865f0ba410783198d5a1efa107c20f05d10bc61b783ae83730ba400080b3006e06e2174c00101660f5c28e85211e723dac41a883120d640bc17841b99e523c8c0dc851d0a423cbc7908f29050f20c481784a11ac109c617390790a0e14043808371036609a62d58f5684570b9c83c85070a021c041b881b3036b16ac79e419186d6141c27f82e921b61b9a08ec371036a2c32059c0010a32145c28d80b31e6a170479f40b3800202cc28c851708fd02ce000811d05ce20c483c902f079e02cc6b2411d8a2e14647928f2f09fe436c1ad8eb8818721cc17940a38a5644541384091884a308a000c0910146000408e80c3097a064442280311ca6396c27f844705ce458c14387bc83230ee4422803102a23962048c0a30682047406184bd0121028e000811d0186028c1158f55103212f472a803110a9042620182d88147028c000811d0186042425e81251ca9042625e801706320cc426a819114ea04220c8c191002e12f4018802d0112396c72c835703f61c0c13c826886333d2418c8e52823b000408e87a307090c260188840823b0004061822b1eb204747ad88191eaa1a04388829f06110bfe1d08608823b030c17f811c861309fc72a42ff840a39543888f5485d711b442642d1874220ea15cc46d0e4908ae061876b002e0cc40c88031005a0ae20c8c017066213fc376870f05a104267b787bd00c1028e00083ed1e4a0cc4795819106122022000c1090002030c0518f26828b08f40d140a3897a049472b40018456030c0848001014605142c58341066620c41eb80ad0b5240e417583a2828b0e0c08ecf531eaa0b9c8238b0d1acd028e79481b90b160ccc36f850c81233cac79283471c9d000608480c30502162c199811d05fe0cbc25a8031005a0e8c1cf8091073e00c42a9800116e60c32048c013028a10243f88201025a1e94088831d0c7a069c1298091014614a42218239069e34821d1ce5b0fc637a2197cf491002359217fc3331eaa1d14018802d1caa1f8c6f2428988ca194a115c22b02110a0e4178aaf108108ae14180c30b160ccc0ba84b3050208aa141c0c3023a0ccc2c58175040a143c144411d85020fa2084c0c3021204747ae82830aba3d42141c0171ebe1dac19741a3906a1e0c83586f30899047608480c30506047427f916307ae0bfc009845712b6068a17fc4ff22c60ccc17f8b0d0766359a17fcf550bb20b461d0880a823b030c0848283023a13fc8b180c3002e0b440d1870f161a1fa2168c20105a21e9429582ff04e104767b384ff002e1c3c0188e5904020472168c595040204b411483a285732b646da42b7847a15aa115c22b0b521152115cf671eaa1a2472d41a39cb6049601884b4823b189c00b852f0745042608482b90212047423f812509fe436c8b181a3073e0adc1ad8d4c83470ee41798d6c824b1e0c38a8f4306663afc53584351ead042616880c3002e068c7b18f651ebe0e7c27f91630dda0cec01883671cae042409287a48347030c00b833105a204740d18f791ee23d3421887450b0e3dd4319823d087e08aa218c017066200b4115cad91bd9068e06182d1023a110427f88350f06458c83586f30346094c115839f06760d9c08484190f3610c47a7422b9ee63dbc7a480b1047a118a0d1c441106a41ac27f91630a72005c0d181c30c1611641158503073e1fec3af870488b3005c1988459029a02b420c879b15b237ba22cc8310d0613fc00b82530f4a1164387814d006210647298e610d2238e222ccf4904c23b12220c5870eb910c67bb8a6b1d950eae2e6883085a3030c16883ab023a10c422044559caa00c43a244418b1a030c10286b7051302b427f916320b211041448b748883082472d443185a2030c3dd83ab9ea23d7c1dc82051cae00c441b42d1823a030c00b872d05a23d7c102832f9cae0c66018806085a30b447b882050d6e397c018874e85a3163400b82050d6e13fc41a80ad20d608ac387828980621162115cf6f1d8a29ac7a4411d9e4e0a241f4811d1e62)))) (q (q (q (ReplayFast.packedGroup 6 0x214c72340ab8b0e0dc400b85210156214c75740ab86e209843c184ff10621b0c22591630d06031c19d8399073a130c20c80cb019a079c2e780d3097e02ac3358696852f0afc7258e3b1c920a5c17342bf857e39cc75b8eb5052e1c2c53542bf83ee0dc442284ff0f06458c379833b070e057c73887011d65022615b856101110ade02d80631cf613fc8b18e7d161a34ea038c0110a22161c127824708221afc60c406380c601c415b884500621c5a15bc0630a22211401680311b7207bc16281c50ee503fe02d8e7c80c714940318525015e03fa0a3c2cb028d029628b80a48387160c0e141238532048a154c5190ff5053e260814e8507162c29f4271805a0d5a003c007096108862888540806f056c01b41c38a221dd20b7c5130b71045e04481171dda3e240b784d705d105be322845b1fce098410a823d1fca0a740b780ee822f022408b82e908e6088433383b50385088611085870a1e0a8c23980330a3200540e183b5228603bc206861f014d0886151847304421a047c34221854611cc0e686811fc5070e0198840822f146400a81170b0e05bc26180ef885603ba08bc64508b6146400a81171d9a08847c34117822e190c774411784e2070c21580ef08ee045c15481008387146400a81c284e3191422d8519002a3f8c110c2610f3610640e1d14306c60f741e183770cf601b2044c0630112070c02d8e88838704cc21982830832005c29083330442005c29081c31c8a3c4c1e483bd114e057a0e1c271077a070a110c22105073eac0928eaa8443088414182bf1e220adc78942bf84e200c4104867f091a1a1411e839115b20e84717428385060ef47224283877a09c61978ea884433b541978fa88267005c290810d07ba0f2c27181328113018c02d8e7a80f70dd41bb827080c7022428c807b05d200cc0318e751d06398c15184730d023a0411087331cfd018e0198063096a3e22031c2830546018c15f407b861210cc2c586530a7e0ff4232847b081609c41ba86ab076a0f6c03d879710810c2602d8e751c7a3a0c7318e8104c21e6c10a8419047a0a7473f42838e223ee2044c08901ff12dc17440898a72005c14085ad07be053420c842f05060dd404484cd0be20d1c1da853708ca03fc1848e730bba39c207fc3df081203fa1efc2810a72005c28c842081ff0a0400b85ad0a7214640a68419085e0a0c1ba8089099a17c41a38277076a0f7c28785490a6e069c23283f701fe1bc482c84511d5e17747584409850214e400b8519081210862818587068e1fec199800b050610bc23d871909a245241fd44098502005c2d68539029a10bc1418375011213341a383b5038714dc232830881ff058c11c85bb01fe02e2044c375099a0f7c044854f03fe122c0e1839500c90f263cd8f12870b11cc226428380da11dc14143478c162b6c0e184ba865f09843cd42bf9c7a1c447734283822e10e2138c06d08ee0fec254843882df11dc33e414989ca169207bc44b036902060ef883c80cf0ef42fe403781ee02bc07b8081006e019c079879903be07dc27e8da081ef03dc141814881ef019c01b80f7010206d40198f070862119a0a4c08101ee019c1c2814902de063605781b482df05bc019882b0e261bf437882bf0b5e163400a853f065e38c20b7c0330b1a1d148074149810200dc0338385200a0cc400a8149036a03cc56c8da103be389c01683c882934014198803310561bc456c8da1202e10b471340f7829203dc03380810b1a118c6c8414980ce00dc0408ff481ef02040338feb00ce0e142d78e17005a005401b8ff50666002c6c8845b035a063437e8456806f0204033803702920e2c0da879901e607dc0ef84fd1ab100de1c2806701ee16bc01b848f1a5500de01b80670c2200b42a681b5090e11f46d440f780ce09c2040c081090600cc0da4037806e05bc03383471fd6108c07b8d90868f019c1c283470b5e385a1a3c611005a0e8441586770e5e1e4c35084071ff6078c204877d0c5505be01b8ef300cf019c27d816f01e6077c3cc81f7015e0d1c27e8da5047a1db21a3c16f00ce13ec07981df0f3207dc27e8831205e40ac12e8d5d088e356a168c02d05a1019e27d816f01e6077c3cc81f7056602bc1a3806709fa368c2098da70323097c52140678a1e077c0fb84fd0e96064441a81a72156019c1c7852f1a6200b41d643478b0a1d742c8879903ee0d1c50c84a0868f03cc0ef80df0c2220cc41a848f0d461d048558d9f07aa1084034802d0c5505be27d80f303be1e640fb80af068e13f46c7816f1b290d1e27d80f303be1e640fb80af0b0a13f46c7875d0a3e143c2c884fd068e142400383b90f4615b46cb86eb02c205940d3823909cd14be6d7809987720262073c3b90c7d019e03387e701cd0d1e27e87a3068d147e27e8d8c81df146421780ee8a0f00b428342bb880e0aea18cc02d07420c62141c2830369118e3c480f722c6118a286c3a11c31141e001875707421ffc5b9882089f712dc0da44e78d7e1be2269c5af1a6113161b3878d01d112b60f183a7063103de07b88f2844f09e417b8226894302bc6cd44219a4e0acc3cc838f01e50646210825f210620c441a83ab053e064430343f383f20efc31f43bb8806055a1c7c00d06a6027c1c7846506060fcc38e840305dd0e3e59b8b0506a503ae1dd803102ae000c07586d90eae) (ReplayFast.packedGroup 6 0x21ba051c52109a9022e3d786c51dc5011e1cf876880370e7c3e04009801200541418009002a0cc484980470036028c70d8009002a022c7ff80ab8a320b42045c04700363e540518e1b011602fc7de408b8336002200dc0a30036011c0048015011614640558ecf1dea354c6e8842d005a1f52055c009008e006c051808b0a32005413280ab1f2237cc06bc39f018902ae0c08273008e002400a8037032e02aa045c195030209cc0458ecf1dea3bcc08e8d5281170604094826501163e3c7c88d7703620e7c50f40c5805a20ea055c7a71b2636641cf864d0155022e13283650f4e059a00dc0470012028c0cd8e031afe011c7dc8f7b03c600b41d280471ef6002400a834b00363eda023c009002a0cc4849808b008e002400a833101ae14640628f1900c200b407740d78012022c02380150662035c76d8f191e2606bc12d80ef95b2377206bc04701160316004801506622b6412e8845005a37fc3d38d308117002400a83312126022c023800903363f6c7c38009002a0cc40628fe30b0e2b640568e0e818b03146c540a38b5e0022023c78704fa011a047c00f2181011e023808b81de022c29281168117146400480150402028c3d240478f0e00240cd80d703720024776864d1dca00541988ee70ae60c840fb883314fe15a41da808f01160c1c116804721263b32023c0090ae6193400a83310bf2002c6e7839f008e2d6a0f3c261042a1e740f341b98012005419890930012066c130821509fe458c3c186f314520a7c0ed81dd03be08dc0ef8239001200541988ad90ea60c6c16e81b904220a047c0823d1fb10a062a888b5074e37c213ec3310012005484942379fae3e0c45a8d868373161c208841b0671066e29087d281af1e1c004876b015e035c25b8eba81af0984004876b015e163427f819b01ae06e20cdc19b1e7106e679d819b806620aa06bc2e714521e3414f81db03ba077c0fb857301ae1b4c2ad40ab959a1e6c20c80aa81df146400480150b1a03ba0cbc4cb099e450a077c0ef0985057e21e833e81df11d4077414d8742296c3ff414583660dc40cb40a188c2151a020c587082205ba004c0090866162c02d80a107fa100c0aa8e468013211401680a100b600240208e4b1b6638fc0f7825f0dc10286050805b00120514422802d006636ec72981ef086614740558126828b0b1c02040a18082016c00481451d1e0994173884506ca411c01681a7014236ec28882c4828b016c0208009108a00b40a2878281433a2c0508e88828b097422a87eb0dc1031e0be860d02fd01ee01d833c80f3091424c40098082002405784b70371019e1cf806a8013019c3bf800900b63a3c73280411c7e09943d38d3c8013019c020805b0012140428c80791ce201ec7394089805a36da03dc64d04be161c61088310f36439434184190b9617c410a82390b6a18c420084650fa101e602080790d661e1c754400980b6019c2c38041001239c4739825f1cda13fc3cd916308322da457240799c9a392c14e825f04f9002602080090112392a004c7830082060412e884508961e9c10a802d001208e468f8411166d019e02080670a3a146403d87830d1a016c7478e8900f2399203dc0670a3a1464020805b00f61e0c0a28e711cde39cc12f80c6828b1a343798041035e058c11e8b6f1d6501ee7548e6b092a3a9a03cc2371c7d019e020807b00f205147798ef500ce38fa0a2c04105ce41e402d8e451c920c3c71d407980f6051403c805b1c7d01e6020805b00f21b44723414580f601040a28e3f1df63be41de81f902bd0516020807b00b6392c71d808984be1e9c69a407b80820224219858b00f605140a682530bd617c402d8e891d16399417381af0ae614c20a6c04100b63a243da8e64828b01ec020825d01a601043c183650d1a017469c8ab71cd5034e12e8a9c80f702242c58433008201ec12e805b1d1639945b4830c80f70224020807b01a634f43d38e6481a72a74020407b80822a744228079830200b401980090866162c198807907fa02ac201847b00f61aac3908dc31b8a136c6db40898082022412e82651f2a3a3c2e38d96811301040698a9d0111034e069804081ef0a943bc40ab89be02aa069c0d3108a00c47488eb50f5239ca069c78310661a3438a8741205607dc0ee81d9053e077c5b180d30f4e3e447c9863307a9034e6ca8d93073e066a055c3a907c60f6c1ae40899d1e3acc6a487b11ce1018e00b852100c1010615b8281056e010403180ab00b6022474481451d15022629083310f02016c044814500b60224290858d002e3aa47228ea704c208541739047098610640f3859715c9022629083310f023a947238eaf04c23ab42f9808908320eaa055c0410f0602bc07b40898b1a0532020c2b705020adc031805b0112010474584ff22c602865868d3c8083148405584d901a63ad475b80171c9a09842ba80a1042a10640d38239008211aa069c0d31d663abc319839f0cb9034e06981458dde005c290833100c200b4005800f1a3d034e7238ead04c2031e326871e815702ac0698d4b1a9214842c380171a6a20c434180c70985034e00b852101a639cc0a28eb481a7005c29082bf002e148414b80170a42034c05181a4857f39c40a28eb2852f38ec0a28e4881a707dc418815f0d060ed408680c788321a42055c0170a421c341b882970156)) (q (ReplayFast.packedGroup 6 0x121a015c3a1073e37ea000c0010056013c7f48e85031a00bc2c6873b0a6a3fb2027ce85009e00c400187570869013e03a8f4280570004015804f1d120fa474680091d0e085c745404f9a7a00247438e651d160e7c586834b0e6e077c34280f30d1606d2015c02b00121c447fb402b8056005c0278589022219d40da879901e60acc0ff81fb0652019408586e4809f19d40da82b30f32005c290804f021a0f74042831f0cdd00ae00b8331005604cc11581b50f3203cc15981a1025a002a015c331005614540ba402b845600ac0da404f8012122c081814f05c210ec279831e805704cc3cc80f303f60acc00b8331001614842cc848b03ea013c07d4001800200ac0cd8f990b1a068a0cdc02b0336399a0d1ce6700621d147cd419b8cea01d40da402b8662005c0158ad91b6e066c0d080091cd20184737419b801239a40da85d11cd900ae198801715b200ac03ac799056607dc018867f21d61c941de846500e900060ce819b00c60cc400b8ad9014615342908001034204946e241a181e61e641f483050266122c1ca419b8a9a06d40a0819a833b00b425a419b824a36f207cc36b1e2903ae06a8d9281cf00ec2a840458026080407381d9054a1fbc3b780450f3209fc158863c81cf03ac00982010fde2b6407381a50342194410080130c7a08cc13d80f9118502460488f988297148408b40eb8fe2003407540bd817a127418b413d827a230a073c2010026146c13f82a501cd050e1dc82f2814302842a441299fea3fdc3018e1481f3139409e40f78772024441884ff20724164179902d1af6353c20c842708a20a246be40eb840203ac07b408980620222075c27f055e08040ec83230446205c0ce402b80562112073c2b506260c540e98142812302440738e69077e13fc86d82f31af1039e04880e7077203ac7328031106e3e42075c0eb1c76108c2a68129028206d2073c09101d639cc23680a51cd9026620387a0805700ac1188dde8123026407c80e71f1a052c25e8f7f04ba066c0da80330121066e3cc814583ee290a07cc0991f1a3e941dc80e7028a05447cf85170fba3dfc3ac81df1f420e7c05288470c2e301a073ced3013302641dc80e71d9e108c15e88510cda1d0c7c981b50d0a29fc2c282b30f3207dc2b7864b0c5e11942288f9081cf3e5c2368f91014b0ee427f905908a102661c58099014a12f476683b9096e05440da8ed50f32145c0fb8ed701ce085c33240a581323b741dc846d02a2213c8288ed51db2106428b85830bfe0294354889900a5026607c819b096e02640da419b84021e6427d4197836a06562328484831703cc3cc821b040e0c44182416789d6138c240414b836e3e8a0a2cfa51f460ee419340999db61e640fb80991d9904a609486d9011104a61dc882e81f33b4c76d818b1db903561b6883120720d245b5807a80eb1fd403a40b38806119440140b18772030a048c6491af20e2c6a7406980aa01dc04f405d8c1e01cc27184f4804b13fc86d916301f1008e0318341004a02c4002801500ba02440d6803700463adc78f803108cd0176031825f02ae100c134825f006e01a48418845042a0d941518031005a08e402e80b3166e347a034cd5f00d2352a058c025006e018c19883410f0e02440118ad901c238da011c157080a06b423682e70f4e13fc41a874b0d3241e412c825d04aa42cc3b0841f14ae308c11d822f0416086430e84b908521d9c366832d01aa052c0114091806e36c423684ff20b208243ff84d31a9101862038128804b0184012851900c60cc40588005002a055c0a2850f221213fc85982091d063a040488e3c828b101c7f18e7f00d23ba2058c061004a02c428c8063066213fc56c88051c2211b4707884d1b9d02c6030802507d21464031833109fe198c56c80e11c1901a60188068812b00c435c884080c3009404a80630146005c28c84ff03461b5411c840304122a4c0cd88350ec213fc85980170a3201840168dc71b8a372432680b108da1f5c30d85430d8d025603180a307d2081400b833109fe082456c8061005a3712012c14d00c6059c04a8015004a39ec0188144812b0cc40128ad901c23822012c37110a606cc27f878310621a748b182090de61cc42a884dd116a1b742998399058215e40f287090b6202540124167829a361427f8167002a082469d416792c2348c2fc8d86829b018c3b5814d002e0cc427f916321660824099841907ea2b64030802d071215446e0406189fe005c2908061054e1bb20a6c0170ed60cc456c814d006200b468f414d89fe005c29080610c721bb20a2c677000a05147ed80691dc9018e031800900b639a400a8331108a00b456c8df680c7018c24781250012350425a8009005a16bc69440638012018c0928e79001212d401685af1c0d018e03184fa825b013c24580fa80c7016c004814d1526059c00b852100c600b405f812d04021e940d3852b04a6194414385291c4e08f40e08e2b00ca0aac0eb81df0826066a0a6c01700120cc40ca8ad91a5200b40a6419580120ef454986371a51059e004876b1d3d053629080091a8234a409683a1034e368c37686e2814f00c40168dba80d3098421280a7069a0fc2021c069008504a61d0803c823b03440ee40ef81de02ea08bc02d007d03be2d080b4807f11b41d0814d15fe00fa05fc031005a36fa025c04b1662) (ReplayFast.packedGroup 6 0x240578f430066052c1068838809b012c0c0805b019e012c0048011029601342de8e40809b012c1998687019e13240048011079e013471240cf8096060402d804b015e13242c6814b04e2025205ec4110c75016e23a80af09920cac08f858d0022034c0858093029207a4067817c8097016c02580bd0a223fdc7fa839f09fe458c2a88d8e817b016c02584c901c2385202dc0bd0096041400887ed0a26016a082c0bd00221fb402580bd020a132419880110302062c02d40cd819a3a2a082c3e90296016e082805b1d15041627f8209019902f60258011017a04142898511034209e40f781d903ee034412288f502ed041600884c90296068411f824f03be0414709802d07420622082c1a5073e0ecc1738e17005a04120d0c1a11fda085c7f741a18342069670c801d1ff506861d98ffd0132385a05ec04b0342144402d80bd1d09068602581a08347083405388371d160f5c70c41a18992029c422418d841a029c41b850d1071033610b8e8c817b3a2c1d98e8881170334784404b809602f40c0808b0585033627f86a50b7a024c7218dd51aae077c30c40bd817a0cc434380110fda012c05f81ef03b21d640fb8f091e0e177c6ab404b817a00440ad87ed009613240f7878b02821444066404b817a068400887ed0662060402581a503460632025c1a100221fb41988181034a012c0d1c5130317064c1278781018e048c34a87988097068c0c5804a834b1fb428883e90346012e0ab8407204238cc756825f005a012a0d1c217108a1e1c0188eb2834300443f6833102b614743438671221606440f78141019b1d640668d5b0ba23532066c157080e033432a4027873e0e84013419b806200b46e04191831606360ab840701c234ba0c5c157080e033401386e907990336429884506e200c475340cb83620dc43f940bd817a032c77e825d0e4e038470e40cb817a032c0f780c903b203cc14f81f7019a451c2e88ebe819b15347aa40cb81c20b1c6e940bd819602f40f787591e1220046ab40bd819602f400e834e817b032c05e80e11c4d032e05e8011019a16143c5823f0326093c0ef81a7019610f40c58dd7076637620c5c02d03110476167811c8313041433b40cf82460742066c0bd0afe0e2c7878f11080e13fc428833706e60d0c41b40cb84ba062437e86fb0d8242cc8358423019a032c0b883f515860484067840308ca0a7c05c862d02060b7a039c2fd00e502f602280bd047e07a4167841d0325053e2f6874a817b144419584c9008a04e403282b1017a053c0ee81f7032205d680a8e2520260264805414f808a1444195813900ca02f40a584c9002200e602688330b7a1a1421e80391c9502f615880110b121a1c32c862f15ba18a425780bc829b0384709414b8656011409c80d108810526122814902f603040e8414983d214ec1678adc828f16cc3bd857c82873fb41638f00827307a40e28b84809301240ec40bf817e2112099c3eb1bb504b616281ef038a03c2035c3a500d5046e0ee81e9055e0192088c669028d008e0ad802281a70ccc8494079801a0bba01fc15b007d01160e3807880530114000400380021224014800301ee00047bf8f8d01a602da06ec4e10291000e000800301ba046c1158f2081bb000400182b91f11000e00180f702223e2a001c003023603740da411b828204e2001c1f9025a04cc00180010662014c4188859023640bc364814a826704cc16387871db504ce7678f95084a0a4a096c12d1f2d000e0998031029a000c3ab8142829b04cc0a086750369052e0e78d76828704e443a81b4827300040c5413385721f1c7d7412d858e3b7208dced51dae07e42ef8d4e8223034c768402981ee002401440b79da600247684001800200fc07b408981123bdc1bc8ef2811309bc3108ffc807f000401f805b1a7a0d0410680c2807f016c04480010b3a02c401f8d40812b10dc07684428113016c000864300a101d60068113016d014641890390286351a01fc38b1a6900be1dc8838800300bc0008e67005300c433f86850ed20e7c7cd4001805e00240148f8d00023e5c2368e65002e148404a4029952600a401780170a42018c044846d012a00fc6db4029805e00047398e010052000c3ab84f0809f003408d402f80a200bc0278e85006201d4001873d0222384c0068fed0e8a2b942c384030c6a046e17787f7166d04460188d8d0cee1a843128fec80eb00bc0278e8500023fcc1c28f4280a300bc0278fe91d0a000415c8ff2809f00bc02d805100ea013c2c38411053a0f442838dbc809f00bc02d80011d36014403a8111000a3a6411e811b1b7a044c74b804f073e18cc3958772823700b42ed411186662b646de864306d23a6203ac4d7030d0146017805b1d260434017800100b63a6c0708dbd1d2e148c2018b37047201d48598050821b135c0da410b8b0e104405b4109890213b424f82128147046c09740758e261bc42be8165046a06d40ef829f02721dca028c05103b207ec3b9405183be149c14f838f03b9013e1918250805f00bc00b8331024a013c017812500023a440048e87002e052a027cad91b7500be000805b029a00bc03180170a42013c28780230222160c2ff869305da0aa417184cd0e72129c1b381a7038208e402881090b4d013e05180170a420cc408b8ad91b8900be00b833115b23724758802d0a9a))) (q (q (ReplayFast.packedGroup 6 0x3fbc7f98fed012613240ef83251c25012e00c8039106240e40588d931aa610dc1ad80a508320a246cb40458a06035441884ff1b2240e48b185c4807300d401c8011058e13fc0268511003200240228eff01963552022c4ff22c620c481c85030032171406a80ce808301c40204039899200d400885bd09fe458c01c824502fa0a6405d840302bd00e600887830e2a0cac0688045007208e43d640458656047a01ac01903020044013c009066643c200ec411047e064c29b80bd0b0e05ac16d8168803300640f78035004a060402284c90033006401380110a221fb400e40198022009c3f68025003200d40258011003213fc2de91631e123bf46ea84f91aad012e7fc8ff71c2a01ac7a24035802200d40f7878b01de044c093809b009a302c05a845f222500d60088019006a1fb402585110f061a7c0398d8f1c2a3a1c1c18ff480e713fc1638e4300fe3752025c011006a1fb4198800b0032004404981df0f061a9c0258ff71b1e385430c8e86809716f40454035806a144400ec01909fe458c025851102b60b1c1c08dd5003a3c1a026c173048a012201ac0190022009c064818109fe458c01a817d018e0a6405d840300f60cfc1bf839f202d00d61958245023d009e05f8019803200443f680250302009c0f780ef006a011628880d8806b1324013c0190022009c28987ed09fe033401384ff0032004428987ed004a0b1c0398035080e04cc1e24027803200443f68149003200443f68027008a09140be82990176100c026407385ce411c0af40278656046c0fb802711ea064a01acdd900fe391a013c01906620044005809303d20cac032811b06060754081846503ee00d4012858f0a5a009a026c01105ce13fc823815f0b7a0824075403583020094008801901a61fb43e384ff004a004401a85bd04123a3201acf1d05723922013c0110e96009c2de884f1ffa06c46ca4027909e3c440d88d5c803300640128181004e00d42888139011100d6264802701e20cac0088019004a00e41278035103602a442681748073013440740358656009c012803901e203440ee82b505f2004400c8073027e02341da8097006901ce27684f300e503c60088245024605f2013c0390022009c0f780550136141484081d8813707bc008811301360cac27780f0804f006401280270113144c28880f9106213fc81c91632166022404bc783058e115409485931e3d009e00880390302032401380f90326093c04b80c681f302a4163814c804f009401c80c9002200640c080270326093c06382990176100c27f90b301f205c421e8373026d009e0128039019200441958019023e09140be81a7053202ec20184ff06ca03e42c9802681930cac0228106807300940c080390a220414064813983de036606c8284820b0324077c1ef00aa049c10f81d8819300e42888513032102a61be8f010f42374a02ecd8d1fd6032c27f40398286004401c817d00ba025e14c83bb0175017602e80398656006411c824f048a00e4264811b02ea07dc2fb8fef1c2602647f64039802200642648039031900660128011030200640698139012e144405480ef040603240fe814b01a103be0088511033207640ee81ef056a0bd42c0880e815300640088181004a04e404b850500161444281850101a604140a7808301de040c07d84a30902138c26080a8829f006409c8181004a025c00881050a22034c0ee80ef8626140c280814f05220a3c05d80ef09c6114c40a414f8a0614042c082fb0c0a03ba082c01108e2047a04bc01101a6023c0be817f06560414407812301a214ec0ee809706b243d2082c32b002205f4082811e827300640c0802501a604e40a74035806a030c6a9414f908a053c40d884f00663d5a0a7c4ff20b20e2c3e38ec700423c7209cc2450496047e068811b82360762083c0d10272204403240198032141408f40c986360ad4064880f020e0a3c227414b83da178a08fc011030243c200cc019011e05240c0802500220064069817d00ba0416189829b05320a3405d80ef09c6114c33085e880bb00440be81a709d20abc0a74019804a093c12280190a02140c2888173106240bc0ec81db03ee2d9402e4073882e047c0b640198496091412782390302041400c8073028713240a440738022060400587830a12142c38a814300ca0744157817b03ba14ec039414984e221120a1c01103d205ec0d38229043a01540eb829f046a068a082c24b048a093c0128011030204e403280190286041440d884f1fde15347ab40cd841203320a1c517055e002c28581db03ba14ec18182fd0bce17bc08186010ea1041628b84c909fe458c1f9810504e2190202ec05d05f504a66ae87b31e3503e686d90b302e203e45928f1e81a7093c0c9823f0a2600442c181c301a503e607c8f04820b34f474683ef1d0903ae74484931a790366008831d0636092c0f985e281a7031c0b7829b01b1016e1d08350809b1b5c133404b82523fa2013c6cf04ba1ac2012c04b001201342888025015e009c7f58fed1e860e7c01987231b19009e02680250096144400484ff22c60b1c0a18eff161a3552012c04d0a22012c2c68027004a0e7c075402581aa00946c8402780961634008805b004e035401280cf8a220b1c6ac405b83de03240ec829f03ee14f43c1404d809600240c084c9019e013470983a100b6) (ReplayFast.packedGroup 6 0x340898b61006a103c2058001009a015c1cb84030079009e093804f075100060068027001a000401a840b081e044c06e806d03de013e02a83e7024d00d60068035009e0224089810a806b044c0f786db006a049c16485d480d32cdc3a3834480bb120421c404f966e01e414a833315b201740279105059a01a2044c04f02262cdc18882cd0111022e089856504da0a3c1458344810f021c01f83bd006220dc7ef4087810e3f1c7ef88011b11021e00a8021010e3e12044c101098e03ea040c02100e703dc7be4071828a0762037c39f1f8901661cf8fce80a3016404080010a26014428884ff22c6101c41f83d900dd016600085111d3e35043778e9c809713cc305810e809306f41e38178807f39f401f80710992012a01fc071007e143c2888058807f01242898d3b007e000a038c0e11b71012e0108002809301440388e79042e39f200ec01d0092211401688011a3d012600c8071001234fc6de839f10a6055401680e70c120d9c20180491d2a1194087807307f60ec4512401d803a014401a82e70f1a411c00c80710012012c31980451a7e0e7c4298b0d0ab20d9c74a8571044101161cf80448097012c0048e9b1002352a042c0330e890076025801c80a3014473f8019092e000a028c0511d3202062b0800080f706ac12b85d280e3002473b8d3b100239f2037cd3f09263a52025c04b00123a5c004804b0f0605542018b8f08963952025c58d086e025420c803316ce012a030c4b30485017e07b8f9c808f07bc0374043826a038c15682f6807700ec01b801901ed00ee00c80370086018c01d81b50032000c2d7802b073500ee00c803700061e640fb8015066200ec56c8dfb005a056476b403b806e006401d839f00061e640fe80f3002a0cc419d833f06ce100c56c81f5063604541ca82d5010a02e42bb835e808700dc00c8f9b0c220e7c02381b5015e0acc3cc80f31f32077c423878309fe1a9c859838f1bea00b404c8042808f00dc00c8f9b0ba213fc048858d0066458c82c868b16ea024201fc7851cf500860388021097a00fa010c02100e2011c6bf805f1c063ee41d080091f6a078c1a58fb70826085c7dd405f8042011c7dc839f0b5e01fc73a404780423ecc03880471f6a3ee41dc8807042e0e7c7df8fbb0bb23edc20981df01e63ccc237847f0b4609d4045874c808f01c40108fb300f63ee2010c02100e2011c292815b00c6147419880810b12442c1f4806100be39f43928675032d017e0ad806300be049473f406182b6018c00a85af01120f340308e0a8113056c031839f00be0314706405f82b608f4169812b080e017c23281b50c62170a040c15b00c60224059808902b6018c1cf808d01021e5c00284ad1c220ae46dc408d81520e6c0da408982b6018c28e80150b5e025c040c15b00c6147400d808105da1a4c20983610832078c1b38e11067642dc611408185a238441728e0c808f0084038851d0112023404080ff09fe1e1482c80471a75020673d8081032a1c92046c0150b5e02341688e0a811b035c046408982b6008403180710a3a022404d80a9012602ce7f082b91cf9024e046809303c6001418c40a98012003408980dd02120f4a04dc0150b5e024c04bcfe1022e382a049c08d0bf2045c7ee408d9c121bbc691408982b615340da40818a9a3ce2010c071004202247e2815b073e024c7e0854d011a06d47e1808101e5024e7e2839f02b602bc0da803301263f0c3918d808127056c05781b500660ccc3a78672811b0e7c0ad808d036a03cc0ef84131f8e08f415d408d873e00cc345812b08de168c3a68fc70726022e20184c4811302241dc883109fe0b9c81c91630f1a030c150823d011a0ecc0458ee5057a3f32046cee7057a3f3a045c3011b1102262c4815b015e061c019809480eb05441c385d8804301c40ad80211f8a3f2c03a846d0a460b4c2a684031f8e06d40448fc50eb60b64209864703be078c25581271c0901d67e2807501133f0c3c28d8080eb3f042c58fc5073e3f2c0ad864f1f8e08f431983f9028e10fc20181b500ea381203fc031074500860108eed1fc20e2c7ea807b861a0294201846500e50086010880707163b9a010c15b09fe416401081b505ce1e341dc80c30cb6361c1cf830d014a126c201846506ce01cc703807b076603a47e6407b9fa229dc0e640738b160ffa038c15b005201c47de807300123ed476f82eb1f7e3ee46bf80091f6a085c3c28fbb07d23eda039c15b005201c47d98edf02b600a40db8fbc80e3008c0ad802900e23f240ad80290772030c6c5407180e2056c01480731f823b843c187150de62af4535829f1f8e076c14e85870822077c20c8d81116a1ad40f3407382b600a427f905921b60a8411e835b07723b8c7738ee908ba1142038c15b005213fc82c91630f061a9c0388fc515ca0e7c2e88447080a100c0da82a104722cdc702802d0ffe18dc0f183510c5611a41db8111108d01c61c587a31dc101ae0d6836d14ae158c37583970d3604c202ec113001a042a026c077013a1a3c07e404b965a214c72d4049905a02cc01e40458772207c0768436808301040f480c102f5010602081ed02390106024817e807300c418540358a061322012c09f068a04842f040198032004401a803900120094288804d008a0172012c18100320ccc00880410072002400580250096)) (q (ReplayFast.packedGroup 6 0xe8424d836706e23e7c57583b5075e0e42006c00d001e001c6c6400f800a00647c5400d800a0064163800d1da1002e00c8d77006e3662004c009001e004400580071ab900262ce800880230044007800b000e354a008c643001d00260088005001e0b9c83c8009047a107c00b40098012004c0058f028027002c00280190012161c42285070066004c0da4017801600246aa40138002374a008c0570017001400d800f0f6a00643c1844b036a004c008800900161ea4422802d0002388c3278e1e8017003c00b800500360d940ae87b500321e0c22581b50026004401b800900163fca00dc00500321e0c22581b505ce41e40098011001e00dc004825d1fe6006c0b081af00173fac3278fed1fde0c94005401b800a005c00781df02ba2e443a54017800a0b9c83c88350eaa004c00885bf001e00dc004807b02c605940d781a9002e09741318ff31996331c7f5864f1fda3fbc0f0863307f2060c2cd84490bf5005e1739079001e05940ef80710009004e00980110b16001400780190f06112c0da80d5015a00046924013858e0012008c011002606dc1dc80c31b2d004e00881b7000a097400c8845006606d4016800f106208543d38c070d7608e414f80251a6100460028019108a00cc0da802d0012004400980011c49004e002825d003200cc0da802d001e002441882150f4e420c35d8239053e00946934011801e0014004804c801f001400c80f7000a006400483ed1f1600ec7ce800f000206d43f080b6801f0024002801901c237d2006c007000a0b1c6aa400b8002384a003c48f000b21140068029001a04d40028017000e12cc008805d04e207bc00780a2800f0014006801303de003c162808f000e08e43b7800b031e204c14f80270071004e006800504e2004c3f79092802f00140068043062606f400882c504e2004c1aa82010c7a089427283e10279004600681bd000a12cc0238270800b003409a80050a3606fc00881ed002e01940ff819f04d6064c00b8511037e146c05087e700962cca00bc511009e0ec43f3810e802300340028511003e03d2002c00d026a00441aa801b000a005c0978119003e01940dd84ef02ee08e40ed829f0f0600c438a8051046a0074745401f83fe1d9200bc01b001a00441aa8017005a00c40cd8d1f05e236f200dc00d00220d5400d850109920f040ed80a7037a0a7c01a401b801a00441aa801b06360124072850504a6076c56c829f1452029a00dc00d07820046006806103de077c01680310336370c1cf883c801b00f4008800d0c920eb46c34011802200b4018803f0036144c010802f001a01141238041003e11b402a80a51c150156289805f011d0116016801b001a1e2c03a8e0880430084017403d801a0d04031402f808a2114016803300d9006e022801b007a3cdc0068059005e00b4035403d8066006c022800d00b200ba00dc01b004300f40068445004100f6006803300430e2c75d401b8042021c01e801b01e6164c00f402182b60082006c00d00d2019a006c00d00aa019a006c067008a056c006805900221fb403f803e80cf01bc03b8f35008a0e6c7e04045808a00247e28073003e019c79a8077800203847024073808a00242c680af010a3cd200dc39f003607bc7c1405f849a017a022c0450b160ee40618d8b086e109c6a84045808a03546c3404f837a146c027402180420034039406d9e6e01ae0008e06803f007c0708e1080d3008400640638052020202fc511025901760718028803f3efc000854d1e81003600f87ed0022007c3f68d75001a37c400a83a10156039c7c0401f8006007c0f7803f003601fa00fc003007e007c018823f010e101c00d8820803f007c0008490803f01747dc839f0736007a02ec54d003e0e7c0008f3a803f00fc018867f0d0a000c391801f09ee3ce40798fdc80af002477740558012018c7da403d880e00f201ac03502f1013e1d88546809b36347f882650f4d00d611c802788b208d2000c0010226003401a8079068a009c0a0879904f20acc0688353013e092423c807d082e015c27983a8804f00d41a2823900f2100c000804d0b5e009c252804f024d009e013803500f201342d783450472100c000804f83be07bc3c188350de642ac0b2805e809b00d403c80010226003416b80dd00b900d60008113001a00d40a080dd021210e201ac5af00aa00d402781eb04ee022c00080df009a18443cc82b3044e0d4c04f829501b6119423c8083166e1d440348ad9080616442c285090bd601ac0a9803710860242035c87710c20904434404d809e07c40f58001022600340268403166e05b414a816700ca0abc1a9404d8b5e015401a804f03d607240ef800102260034026846502ce05b424e848109ca0ea402b80890f0620d437990ab00be31ac0b081cb10863f346d0806b200901362d78055006a013c0f581c903e2077c13b8001022600341a980fd055e04ec032829501b62cdc026808d00ae027403b806d15b210543c188350de642ac02f816518d605840c281cb047a055c80c405f81221c6c02f408d872e00f2026c5af001a023402b804d0dee01b41f2854e811b16bc04e807706f62b6428485050a95022613b800102ce0dec35e854e809f044c006804e80ab044c00681ef009f049c02783a9009b13ac252816c806b044c00680290fe204d40f7812e8003) (q (ReplayFast.packedGroup 3 0x3592003c003000e001400c82c71a9d001e0038001000a00640864007800e00241b78004800f001427f8037000e00340ce815720b2436c69983b90f9611b419a838c800f001427f82092166416401b80230a3a001c00a88051a6611b46118d2d11261142003cd1f00b6352a001c007016200340028019000616bc007802b01c2039c6fc400f801e001400887c70076006400b80b1001a0cc40298012802f37f402d8fae8027001401d800f0032004c7008dff0dfe3732009c0050076003c00c802d05fe083c2368fb0802302c400680050032000c2d780e11be5003e0038009016200340028019000600542d78df7005a) (ReplayFast.packedGroup 0 0x900060014003800b1b1e016c6928001096e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31915 : (runProg 6 (evenMask 217) (s31915,get4 s31915 0) p31915).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [63] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h34 h37 h50 h51 h53 h55 h57 h68 h69 h73 h74 h75 h85 h89 h98 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s31915 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4081,(R (R Z7724 u89 89) u118 118),(R u1 Z13 1)⟩,⟨(R u85 Z1186 85),Z5293,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2135 u73 73),(R Z6083 u118 118),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3086,Z6958,Z3086,Z3086⟩⟩,⟨⟨Z336,Z4581,Z336,Z336⟩,⟨(R u32 Z1425 32),Z5548,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2342 u101 101),Z6346,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3322,Z7105,Z3322,Z3322⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4865,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1605 96),Z5727,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2506 113),(R Z6654 u118 118),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3510,(R (R Z7365 u75 75) u118 118),Z3510,Z3510⟩⟩,⟨⟨Z936,Z5077,Z936,Z936⟩,⟨(R Z1869 u68 68),Z5852,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R Z2892 u118 118),(R Z6809 u68 68),(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z3773,Z7495,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z161,Z4205,(R Z7846 u118 118),Z161⟩,⟨(R u96 Z1236 96),Z5355,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2203,(R Z6128 u89 89),Z2203,Z2203⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7004 u118 118),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z404 u68 68),Z4657,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1472,Z5585,Z1472,Z1472⟩,⟨(R u112 Z2377 112),Z6396,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3372,Z7155,Z3372,Z3372⟩⟩,⟨⟨Z724,Z4916,Z724,Z724⟩,⟨(R u96 Z1651 96),Z5760,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2617 113),(R Z6716 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3591,Z7398,Z3591,Z3591⟩⟩,⟨⟨(R Z985 u81 81),Z5142,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u37 (R u34 Z1931 34) 37),Z5879,(R u37 (R u34 Z1931 34) 37),(R u37 (R u34 Z1931 34) 37)⟩,⟨Z2978,(R Z6863 u68 68),Z2978,Z2978⟩,⟨Z3824,(R Z7547 u118 118),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4289,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R Z1330 u10 10),Z5388,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2241 u75 75),(R Z6258 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3181,(R Z7059 u75 75),Z3181,Z3181⟩⟩,⟨⟨Z519,Z4745,Z519,Z519⟩,⟨(R u32 Z1530 32),Z5668,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2428 112),Z6444,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3428,(R Z7300 u75 75),Z3428,Z3428⟩⟩,⟨⟨(R Z775 u75 75),Z4969,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1765,Z5796,Z1765,Z1765⟩,⟨Z2673,(R Z6741 u68 68),Z2673,Z2673⟩,⟨Z3644,Z7422,Z3644,Z3644⟩⟩,⟨⟨Z1022,Z5192,Z1022,Z1022⟩,⟨Z2010,(R Z5974 u68 68),Z2010,Z2010⟩,⟨Z3005,Z6895,Z3005,Z3005⟩,⟨Z3863,Z7598,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z300,Z4448,Z300,Z300⟩,⟨Z1376,Z5474,Z1376,Z1376⟩,⟨(R u112 Z2285 112),Z6298,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3261 u119 119),Z7081,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z620,Z4790,Z620,Z620⟩,⟨Z1572,Z5696,Z1572,Z1572⟩,⟨(R u112 Z2472 112),Z6576,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3460,(R Z7323 u75 75),Z3460,Z3460⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5055,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1814,Z5816,Z1814,Z1814⟩,⟨(R u55 Z2795 55),(R Z6779 u68 68),(R u55 Z2795 55),(R u55 Z2795 55)⟩,⟨Z3704,Z7471,Z3704,Z3704⟩⟩,⟨⟨Z1113,Z5253,Z1113,Z1113⟩,⟨(R u112 Z2065 112),(R Z6038 u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3043,Z6933,Z3043,Z3043⟩,⟨Z3973,(R Z7626 u118 118),Z3973,Z3973⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4105,Z7779,(R u65 Z27 65)⟩,⟨Z1201,Z5304,Z1201,Z1201⟩,⟨(R Z2159 u10 10),Z6094,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3100,Z6965,Z3100,Z3100⟩⟩,⟨⟨(R Z348 u69 69),Z4601,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u32 Z1432 32),Z5556,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2349 48),(R Z6358 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3326,(R Z7122 u89 89),Z3326,Z3326⟩⟩,⟨⟨Z680,Z4875,Z680,Z680⟩,⟨(R u32 Z1628 32),Z5738,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2513 113),Z6670,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3533,(R (R Z7378 u75 75) u118 118),Z3533,Z3533⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5093,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u37 Z1880 37),Z5858,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u113 Z2930 113),(R Z6815 u68 68),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3799,Z7500,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4229,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1244 96),Z5362,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2214,(R Z6150 u118 118),Z2214,Z2214⟩,⟨(R Z3153 u117 117),(R Z7017 u118 118),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u74 Z500 74),Z4689,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R Z1490 u21 21),Z5603,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2387 112),(R Z6408 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3382,Z7161,Z3382,Z3382⟩⟩,⟨⟨Z738,Z4926,Z738,Z738⟩,⟨(R u96 Z1655 96),Z5767,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2646,(R Z6724 u68 68),Z2646,Z2646⟩,⟨Z3616,Z7405,Z3616,Z3616⟩⟩,⟨⟨Z990,Z5146,Z990,Z990⟩,⟨(R (R (R Z1971 u98 98) u101 101) u118 118),Z5930,(R (R (R Z1971 u98 98) u101 101) u118 118),(R (R (R Z1971 u98 98) u101 101) u118 118)⟩,⟨Z2986,(R (R Z6869 u68 68) u118 118),Z2986,Z2986⟩,⟨Z3830,Z7555,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z287,Z4337,Z287,Z287⟩,⟨(R u74 Z1349 74),Z5394,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u48 Z2254 48),(R Z6270 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3210 u118 118),(R Z7065 u75 75),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4757,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1534 32),Z5674,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2432 112),(R Z6498 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3436,(R Z7305 u75 75),Z3436,Z3436⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4996,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5801,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2677,(R Z6746 u68 68),Z2677,Z2677⟩,⟨Z3651,(R (R Z7439 u89 89) u118 118),Z3651,Z3651⟩⟩,⟨⟨(R Z1036 u68 68),Z5203,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R (R Z2026 u101 101) u119 119),(R Z5996 u68 68),(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6900,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z3869,Z7603,Z3869,Z3869⟩⟩⟩,⟨⟨⟨Z308,Z4492,Z308,Z308⟩,⟨Z1395,Z5480,Z1395,Z1395⟩,⟨(R u37 Z2306 37),Z6314,(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7088,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z627,Z4828,Z627,Z627⟩,⟨(R u32 Z1576 32),Z5703,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2476 112),Z6590,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3488,(R Z7329 u75 75),Z3488,Z3488⟩⟩,⟨⟨Z921,Z5061,Z921,Z921⟩,⟨(R u34 Z1820 34),Z5826,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),(R Z6786 u68 68),(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩,⟨Z3756,Z7476,Z3756,Z3756⟩⟩,⟨⟨(R u85 Z1122 85),Z5265,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u112 Z2073 112),Z6046,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3048,(R Z6941 u118 118),Z3048,Z3048⟩,⟨Z3989,(R Z7698 u89 89),Z3989,Z3989⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4124,(R Z7788 u118 118),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u32 Z1215 32),Z5309,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u74 Z2172 74),(R Z6108 u75 75),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3105,Z6970,Z3105,Z3105⟩⟩,⟨⟨Z353,Z4617,Z353,Z353⟩,⟨(R u96 Z1446 96),Z5563,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2359 48),Z6368,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3333,(R Z7127 u89 89),Z3333,Z3333⟩⟩,⟨⟨(R Z697 u10 10),Z4901,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1643 96),Z5744,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2552 113),(R Z6684 u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3559,(R Z7385 u75 75),Z3559,Z3559⟩⟩,⟨⟨Z969,Z5122,Z969,Z969⟩,⟨(R (R u37 (R Z1894 u33 33) 37) u53 53),Z5863,(R (R u37 (R Z1894 u33 33) 37) u53 53),(R (R u37 (R Z1894 u33 33) 37) u53 53)⟩,⟨Z2946,(R (R Z6833 u68 68) u89 89),Z2946,Z2946⟩,⟨Z3813,(R (R Z7517 u89 89) u118 118),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4241,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1275 u9 9),Z5370,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨Z2227,Z6168,Z2227,Z2227⟩,⟨Z3158,Z7025,Z3158,Z3158⟩⟩,⟨⟨(R u74 Z504 74),Z4713,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u85 Z1507 85),Z5648,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2401,Z6424,Z2401,Z2401⟩,⟨Z3393,(R Z7166 u118 118),Z3393,Z3393⟩⟩,⟨⟨Z742,Z4931,Z742,Z742⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5784,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6729 u68 68),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3620,Z7410,Z3620,Z3620⟩⟩,⟨⟨Z999,Z5161,Z999,Z999⟩,⟨(R (R (R Z1975 u98 98) u101 101) u118 118),Z5950,(R (R (R Z1975 u98 98) u101 101) u118 118),(R (R (R Z1975 u98 98) u101 101) u118 118)⟩,⟨Z2992,(R Z6883 u68 68),Z2992,Z2992⟩,⟨Z3852,Z7566,Z3852,Z3852⟩⟩⟩,⟨⟨⟨Z292,Z4385,Z292,Z292⟩,⟨(R Z1355 u89 89),Z5413,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2261 48),(R Z6282 u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u55 Z3226 55),Z7069,(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨Z573,Z4769,Z573,Z573⟩,⟨(R u96 Z1548 96),Z5682,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2436 112),(R Z6510 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3445,(R Z7311 u75 75),Z3445,Z3445⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5007,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1798,Z5807,Z1798,Z1798⟩,⟨Z2748,(R (R Z6766 u68 68) u75 75),Z2748,Z2748⟩,⟨Z3665,Z7454,Z3665,Z3665⟩⟩,⟨⟨(R Z1040 u68 68),Z5225,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u48 Z2035 48),(R Z6008 u68 68),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3026,(R (R Z6921 u75 75) u89 89),Z3026,Z3026⟩,⟨Z3878,Z7615,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4512,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5501,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2314,Z6326,Z2314,Z2314⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7093,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z644 u9 9),Z4843,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1581 32),Z5707,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2480 112),Z6598,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3495,(R (R Z7346 u75 75) u89 89),Z3495,Z3495⟩⟩,⟨⟨Z925,Z5066,Z925,Z925⟩,⟨(R u34 Z1834 34),Z5832,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2840,(R Z6791 u68 68),Z2840,Z2840⟩,⟨Z3761,(R Z7481 u118 118),Z3761,Z3761⟩⟩,⟨⟨(R u85 Z1129 85),Z5272,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6060 u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3052,Z6946,Z3052,Z3052⟩,⟨Z4013,(R Z7703 u89 89),Z4013,Z4013⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z139 u68 68) u75 75),Z4153,Z7820,(R (R Z139 u68 68) u75 75)⟩,⟨(R u32 Z1221 32),Z5336,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2189,Z6116,Z2189,Z2189⟩,⟨Z3121,(R (R Z6987 u89 89) u118 118),Z3121,Z3121⟩⟩,⟨⟨Z379,Z4632,Z379,Z379⟩,⟨(R u96 Z1456 96),Z5574,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2363 48),Z6380,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3351,Z7142,Z3351,Z3351⟩⟩,⟨⟨Z705,Z4910,Z705,Z705⟩,⟨(R u96 Z1647 96),Z5752,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2604 113),Z6708,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3564,(R (R Z7390 u75 75) u118 118),Z3564,Z3564⟩⟩,⟨⟨Z979,Z5133,Z979,Z979⟩,⟨(R u37 (R u34 Z1925 34) 37),Z5869,(R u37 (R u34 Z1925 34) 37),(R u37 (R u34 Z1925 34) 37)⟩,⟨Z2965,(R (R Z6838 u68 68) u89 89),Z2965,Z2965⟩,⟨Z3820,Z7532,Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z261,Z4269,Z261,Z261⟩,⟨Z1307,Z5378,Z1307,Z1307⟩,⟨(R Z2237 u75 75),(R Z6242 u75 75),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3175,(R Z7053 u75 75),Z3175,Z3175⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4729,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1520 32),Z5658,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2407 48),(R Z6432 u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3399,(R Z7293 u75 75),Z3399,Z3399⟩⟩,⟨⟨Z749,Z4943,Z749,Z749⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z5789,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨Z2668,(R Z6734 u68 68),Z2668,Z2668⟩,⟨Z3637,Z7417,Z3637,Z3637⟩⟩,⟨⟨Z1015,Z5184,Z1015,Z1015⟩,⟨(R u55 (R u37 Z1989 37) 55),(R Z5960 u68 68),(R u55 (R u37 Z1989 37) 55),(R u55 (R u37 Z1989 37) 55)⟩,⟨Z2996,Z6888,Z2996,Z2996⟩,⟨Z3858,(R (R Z7583 u89 89) u118 118),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4409,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1371,Z5434,Z1371,Z1371⟩,⟨(R u112 Z2275 112),(R Z6290 u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3250,Z7076,Z3250,Z3250⟩⟩,⟨⟨(R Z591 u10 10),Z4778,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1558 96),Z5686,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2462 48),(R Z6524 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3452,(R Z7317 u75 75),Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5027,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1809,Z5812,Z1809,Z1809⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R Z6773 u68 68) u75 75),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3697,Z7459,Z3697,Z3697⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5241,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u48 Z2050 48),(R Z6024 u68 68),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3035,(R (R Z6927 u75 75) u118 118),Z3035,Z3035⟩,⟨Z3885,Z7620,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z332,Z4536,Z332,Z332⟩,⟨Z1413,Z5529,Z1413,Z1413⟩,⟨Z2331,Z6338,Z2331,Z2331⟩,⟨Z3318,Z7100,Z3318,Z3318⟩⟩,⟨⟨Z660,Z4850,Z660,Z660⟩,⟨(R u96 Z1601 96),Z5721,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2484 112),Z6644,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3501,(R (R Z7351 u75 75) u89 89),Z3501,Z3501⟩⟩,⟨⟨(R Z931 u81 81),Z5070,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1865 u98 98),Z5837,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u55 Z2847 55),(R Z6799 u68 68),(R u55 Z2847 55),(R u55 Z2847 55)⟩,⟨Z3765,Z7488,Z3765,Z3765⟩⟩,⟨⟨(R u55 Z1167 55),Z5283,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z2130,Z6078,Z2130,Z2130⟩,⟨Z3075,Z6953,Z3075,Z3075⟩,⟨Z4037,(R Z7717 u89 89),Z4037,Z4037⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z4085,(R Z7730 u89 89),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R u85 Z1188 85),Z5298,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2136,(R Z6084 u118 118),Z2136,Z2136⟩,⟨Z3087,(R Z6960 u89 89),Z3087,Z3087⟩⟩,⟨⟨Z343,Z4585,Z343,Z343⟩,⟨(R u32 Z1426 32),Z5551,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2343 u101 101),Z6348,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3323,Z7106,Z3323,Z3323⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4870,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1606 96),Z5730,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2508 113),(R Z6656 u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3512,(R Z7367 u75 75),Z3512,Z3512⟩⟩,⟨⟨(R Z957 u3 3),Z5078,(R Z957 u3 3),(R Z957 u3 3)⟩,⟨(R (R Z1870 u68 68) u98 98),Z5855,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨(R u113 Z2921 113),(R Z6811 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3774,(R Z7496 u118 118),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4209,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1238 96),Z5357,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2204,Z6136,Z2204,Z2204⟩,⟨Z3147,Z7006,Z3147,Z3147⟩⟩,⟨⟨(R Z405 u68 68),Z4677,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1485,Z5586,Z1485,Z1485⟩,⟨(R u112 Z2378 112),Z6398,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3375,Z7156,Z3375,Z3375⟩⟩,⟨⟨Z735,Z4921,Z735,Z735⟩,⟨(R u96 Z1652 96),Z5762,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2626 u119 119),(R Z6718 u68 68),(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3595,(R Z7400 u89 89),Z3595,Z3595⟩⟩,⟨⟨(R Z986 u81 81),Z5143,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u37 Z1932 37),(R Z5891 u75 75),(R u37 Z1932 37),(R u37 Z1932 37)⟩,⟨Z2982,(R (R Z6864 u68 68) u118 118),Z2982,Z2982⟩,⟨Z3827,Z7550,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4297,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R Z1333 u10 10),Z5389,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2247 48),(R Z6260 u75 75),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3182,(R Z7061 u75 75),Z3182,Z3182⟩⟩,⟨⟨Z522,Z4750,Z522,Z522⟩,⟨(R u32 Z1531 32),Z5669,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2429 112),Z6446,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3430,(R Z7301 u75 75),Z3430,Z3430⟩⟩,⟨⟨Z777,Z4979,Z777,Z777⟩,⟨Z1770,Z5797,Z1770,Z1770⟩,⟨Z2674,(R Z6742 u68 68),Z2674,Z2674⟩,⟨Z3645,(R Z7435 u89 89),Z3645,Z3645⟩⟩,⟨⟨Z1024,Z5196,Z1024,Z1024⟩,⟨Z2021,(R Z5978 u68 68),Z2021,Z2021⟩,⟨Z3006,(R Z6896 u118 118),Z3006,Z3006⟩,⟨Z3864,Z7599,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z302,Z4477,Z302,Z302⟩,⟨Z1377,Z5476,Z1377,Z1377⟩,⟨(R u112 Z2287 112),Z6300,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3262 u119 119),Z7082,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z621,Z4793,Z621,Z621⟩,⟨(R u32 Z1573 32),Z5697,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2473 112),Z6578,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3462,(R Z7325 u75 75),Z3462,Z3462⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5056,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1815,Z5823,Z1815,Z1815⟩,⟨(R u55 Z2796 55),(R Z6780 u68 68),(R u55 Z2796 55),(R u55 Z2796 55)⟩,⟨Z3706,Z7472,Z3706,Z3706⟩⟩,⟨⟨Z1114,Z5255,Z1114,Z1114⟩,⟨(R u112 Z2067 112),(R Z6040 u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3044,(R Z6935 u89 89),Z3044,Z3044⟩,⟨Z3977,Z7630,Z3977,Z3977⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z4109,Z7780,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R u32 Z1203 32),Z5305,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u74 Z2166 74),Z6096,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3101,(R Z6966 u118 118),Z3101,Z3101⟩⟩,⟨⟨(R Z349 u69 69),Z4605,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u96 Z1440 96),Z5557,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2350 48),(R Z6359 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3327,(R (R Z7123 u89 89) u118 118),Z3327,Z3327⟩⟩,⟨⟨(R Z692 u10 10),Z4897,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1629 32),Z5741,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2518 113),Z6672,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3553,(R Z7381 u75 75),Z3553,Z3553⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5097,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u37 Z1886 37),Z5859,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R u113 Z2933 113),(R Z6816 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3800,(R Z7513 u89 89),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4233,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1245 96),Z5363,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2217,(R Z6152 u118 118),Z2217,Z2217⟩,⟨(R Z3155 u117 117),Z7019,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u74 Z501 74),Z4693,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u85 Z1500 85),Z5621,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2388 112),Z6414,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3384,Z7162,Z3384,Z3384⟩⟩,⟨⟨Z739,Z4927,Z739,Z739⟩,⟨(R u96 Z1656 96),Z5775,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2647,(R Z6725 u68 68),Z2647,Z2647⟩,⟨Z3617,(R Z7406 u118 118),Z3617,Z3617⟩⟩,⟨⟨Z991,Z5147,Z991,Z991⟩,⟨(R (R Z1972 u98 98) u101 101),(R Z5934 u118 118),(R (R Z1972 u98 98) u101 101),(R (R Z1972 u98 98) u101 101)⟩,⟨Z2988,(R Z6872 u68 68),Z2988,Z2988⟩,⟨Z3842,Z7556,Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z288,Z4345,Z288,Z288⟩,⟨(R u74 Z1350 74),Z5396,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2255 48),(R Z6272 u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3211,(R Z7066 u75 75),Z3211,Z3211⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4758,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1535 32),Z5677,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2433 112),(R Z6499 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3437,(R Z7306 u75 75),Z3437,Z3437⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4997,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5803,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2678,(R Z6747 u68 68),Z2678,Z2678⟩,⟨Z3656,(R Z7441 u89 89),Z3656,Z3656⟩⟩,⟨⟨Z1037,Z5211,Z1037,Z1037⟩,⟨(R (R Z2027 u101 101) u119 119),(R Z6002 u68 68),(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6917 u75 75),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z3870,Z7604,Z3870,Z3870⟩⟩⟩,⟨⟨⟨Z309,Z4497,Z309,Z309⟩,⟨Z1404,Z5482,Z1404,Z1404⟩,⟨Z2307,Z6316,Z2307,Z2307⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7089,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z628,Z4829,Z628,Z628⟩,⟨(R u32 Z1577 32),Z5704,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2477 112),Z6592,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3489,(R Z7330 u75 75),Z3489,Z3489⟩⟩,⟨⟨Z922,Z5062,Z922,Z922⟩,⟨(R u34 Z1821 34),Z5827,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),(R Z6787 u68 68),(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩,⟨Z3758,Z7477,Z3758,Z3758⟩⟩,⟨⟨(R u85 Z1124 85),Z5266,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u112 Z2076 112),Z6048,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3049,Z6943,Z3049,Z3049⟩,⟨Z3993,(R Z7699 u89 89),Z3993,Z3993⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4129,(R Z7789 u118 118),(R u65 Z126 65)⟩,⟨(R u32 Z1216 32),Z5312,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u74 Z2178 74),Z6110,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3108,(R Z6983 u89 89),Z3108,Z3108⟩⟩,⟨⟨Z354,Z4620,Z354,Z354⟩,⟨(R u96 Z1450 96),Z5564,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2360 48),Z6374,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3335,Z7138,Z3335,Z3335⟩⟩,⟨⟨(R u74 Z702 74),Z4903,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1644 96),Z5745,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2557 113),(R Z6686 u118 118),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3560,(R Z7386 u75 75),Z3560,Z3560⟩⟩,⟨⟨Z970,Z5127,Z970,Z970⟩,⟨(R (R u37 (R Z1896 u33 33) 37) u53 53),Z5864,(R (R u37 (R Z1896 u33 33) 37) u53 53),(R (R u37 (R Z1896 u33 33) 37) u53 53)⟩,⟨Z2958,(R (R (R Z6834 u68 68) u89 89) u118 118),Z2958,Z2958⟩,⟨Z3816,(R Z7519 u89 89),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4245,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5373,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2229,(R Z6234 u75 75),Z2229,Z2229⟩,⟨Z3163,(R Z7028 u118 118),Z3163,Z3163⟩⟩,⟨⟨(R u74 Z505 74),Z4717,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u85 Z1512 85),Z5649,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2402 48),Z6426,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3394,Z7170,Z3394,Z3394⟩⟩,⟨⟨Z743,Z4932,Z743,Z743⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5785,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6730 u68 68),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3632,(R Z7412 u89 89),Z3632,Z3632⟩⟩,⟨⟨Z1005,Z5163,Z1005,Z1005⟩,⟨(R (R Z1976 u98 98) u118 118),(R Z5954 u68 68),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨Z2993,(R Z6885 u75 75),Z2993,Z2993⟩,⟨Z3854,(R Z7579 u89 89),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z293,Z4389,Z293,Z293⟩,⟨Z1360,Z5414,Z1360,Z1360⟩,⟨(R u112 Z2269 112),(R Z6284 u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u55 Z3228 55),(R Z7071 u89 89),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z574,Z4772,Z574,Z574⟩,⟨(R u96 Z1549 96),Z5683,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2437 112),(R Z6512 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3446,(R Z7313 u75 75),Z3446,Z3446⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5015,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1799,Z5809,Z1799,Z1799⟩,⟨Z2749,(R (R (R Z6768 u68 68) u75 75) u89 89),Z2749,Z2749⟩,⟨Z3666,Z7455,Z3666,Z3666⟩⟩,⟨⟨(R Z1041 u68 68),Z5227,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u48 Z2044 48),(R (R Z6010 u68 68) u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3028,(R Z6923 u75 75),Z3028,Z3028⟩,⟨Z3879,Z7616,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4521,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R (R Z1410 u75 75) u89 89),Z5505,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u37 Z2315 37),Z6328,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7094,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z647,Z4846,Z647,Z647⟩,⟨(R u32 Z1582 32),Z5712,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2481 112),Z6600,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3496,(R (R Z7347 u75 75) u89 89),Z3496,Z3496⟩⟩,⟨⟨Z927,Z5067,Z927,Z927⟩,⟨Z1843,Z5833,Z1843,Z1843⟩,⟨(R u55 Z2841 55),(R Z6792 u68 68),(R u55 Z2841 55),(R u55 Z2841 55)⟩,⟨Z3762,(R Z7482 u118 118),Z3762,Z3762⟩⟩,⟨⟨Z1138,Z5274,Z1138,Z1138⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6066,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3054,(R Z6948 u89 89),Z3054,Z3054⟩,⟨Z4017,(R Z7704 u89 89),Z4017,Z4017⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4172,(R Z7824 u118 118),Z158⟩,⟨(R u96 Z1229 96),Z5337,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2193,Z6118,Z2193,Z2193⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z6990 u89 89),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z382,Z4633,Z382,Z382⟩,⟨(R u96 Z1457 96),Z5576,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2364 48),(R Z6382 u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3352,Z7144,Z3352,Z3352⟩⟩,⟨⟨(R u74 Z714 74),Z4911,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1648 96),Z5757,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2605 113),Z6710,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3566,(R Z7395 u75 75),Z3566,Z3566⟩⟩,⟨⟨Z980,Z5137,Z980,Z980⟩,⟨(R u37 Z1927 37),Z5870,(R u37 Z1927 37),(R u37 Z1927 37)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6849 u68 68),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3821,(R Z7534 u118 118),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z262,Z4277,Z262,Z262⟩,⟨Z1312,Z5380,Z1312,Z1312⟩,⟨(R Z2238 u75 75),(R Z6244 u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3176,(R Z7054 u75 75),Z3176,Z3176⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4732,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u32 Z1521 32),Z5659,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2408 48),Z6438,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3424,(R Z7294 u75 75),Z3424,Z3424⟩⟩,⟨⟨Z765,Z4946,Z765,Z765⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z5792,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨Z2670,(R Z6735 u68 68),Z2670,Z2670⟩,⟨Z3639,(R Z7418 u118 118),Z3639,Z3639⟩⟩,⟨⟨Z1016,Z5185,Z1016,Z1016⟩,⟨(R u37 Z1990 37),(R (R Z5966 u68 68) u75 75),(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨Z2997,(R Z6890 u89 89),Z2997,Z2997⟩,⟨Z3859,(R Z7585 u89 89),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4413,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1372,Z5453,Z1372,Z1372⟩,⟨(R u112 Z2279 112),(R Z6292 u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3258 u119 119),(R Z7077 u118 118),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u74 Z607 74),Z4779,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u96 Z1559 96),Z5692,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2466 48),(R Z6526 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3454,(R Z7318 u75 75),Z3454,Z3454⟩⟩,⟨⟨Z883,Z5028,Z883,Z883⟩,⟨Z1810,Z5813,Z1810,Z1810⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R (R Z6774 u68 68) u75 75) u118 118),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3699,Z7460,Z3699,Z3699⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5242,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2058 112),(R Z6026 u68 68),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3037,(R Z6929 u75 75),Z3037,Z3037⟩,⟨Z3886,Z7621,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z333,Z4557,Z333,Z333⟩,⟨(R u32 Z1414 32),Z5537,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2334,Z6340,Z2334,Z2334⟩,⟨Z3319,Z7101,Z3319,Z3319⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4854,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1602 96),Z5723,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2485 112),Z6646,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3503,(R (R Z7352 u75 75) u89 89),Z3503,Z3503⟩⟩,⟨⟨(R Z932 u81 81),Z5071,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1866 u68 68) u98 98),Z5843,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨Z2866,(R (R Z6801 u68 68) u118 118),Z2866,Z2866⟩,⟨Z3767,(R Z7490 u89 89),Z3767,Z3767⟩⟩,⟨⟨(R u85 Z1175 85),Z5284,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2131 u73 73),Z6080,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3077,(R Z6954 u118 118),Z3077,Z3077⟩,⟨Z4041,(R (R Z7718 u89 89) u118 118),Z4041,Z4041⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4089,Z7776,(R u65 Z19 65)⟩,⟨Z1191,Z5302,Z1191,Z1191⟩,⟨(R u34 Z2138 34),Z6090,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z3088,Z6962,Z3088,Z3088⟩⟩,⟨⟨Z346,Z4589,Z346,Z346⟩,⟨(R u32 Z1430 32),Z5554,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2344,Z6350,Z2344,Z2344⟩,⟨Z3324,(R Z7119 u89 89),Z3324,Z3324⟩⟩,⟨⟨Z671,Z4871,Z671,Z671⟩,⟨(R u96 Z1607 96),Z5731,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2509 113),Z6664,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3528,(R Z7369 u75 75),Z3528,Z3528⟩⟩,⟨⟨(R Z958 u51 51),Z5083,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u37 Z1873 37),Z5856,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u113 Z2924 113),(R Z6812 u68 68),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3793,Z7498,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4217,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1241 96),Z5359,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2205,Z6146,Z2205,Z2205⟩,⟨Z3150,Z7007,Z3150,Z3150⟩⟩,⟨⟨(R u74 Z497 74),Z4681,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1487 u21 21),Z5595,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u112 Z2385 112),Z6400,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3378,(R Z7158 u118 118),Z3378,Z3378⟩⟩,⟨⟨Z736,Z4924,Z736,Z736⟩,⟨(R u96 Z1653 96),Z5764,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2628,(R (R Z6720 u68 68) u89 89),Z2628,Z2628⟩,⟨Z3613,Z7402,Z3613,Z3613⟩⟩,⟨⟨(R Z988 u81 81),Z5144,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u37 Z1934 37),Z5895,(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨Z2984,(R Z6866 u68 68),Z2984,Z2984⟩,⟨Z3828,Z7551,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z285,Z4301,Z285,Z285⟩,⟨(R u74 Z1347 74),Z5391,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2248 48),(R Z6266 u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3184,(R Z7062 u75 75),Z3184,Z3184⟩⟩,⟨⟨Z531,Z4751,Z531,Z531⟩,⟨(R u32 Z1532 32),Z5671,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2430 112),Z6448,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3433,(R (R Z7302 u75 75) u118 118),Z3433,Z3433⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4985,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5798,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2675,(R (R Z6743 u68 68) u118 118),Z2675,Z2675⟩,⟨Z3647,(R Z7437 u89 89),Z3647,Z3647⟩⟩,⟨⟨Z1028,Z5198,Z1028,Z1028⟩,⟨(R (R Z2024 u101 101) u119 119),(R (R Z5986 u68 68) u89 89),(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨Z3009,Z6898,Z3009,Z3009⟩,⟨Z3866,(R Z7600 u118 118),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z303,Z4481,Z303,Z303⟩,⟨Z1380,Z5478,Z1380,Z1380⟩,⟨Z2295,(R Z6306 u89 89),Z2295,Z2295⟩,⟨Z3264,(R Z7084 u89 89),Z3264,Z3264⟩⟩,⟨⟨Z622,Z4803,Z622,Z622⟩,⟨(R u32 Z1574 32),Z5700,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2474 112),Z6580,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3465,(R Z7326 u75 75),Z3465,Z3465⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5058,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1817,Z5824,Z1817,Z1817⟩,⟨(R u55 Z2797 55),(R (R Z6782 u68 68) u89 89),(R u55 Z2797 55),(R u55 Z2797 55)⟩,⟨Z3708,Z7473,Z3708,Z3708⟩⟩,⟨⟨(R Z1119 u21 21),Z5257,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u112 Z2070 112),Z6042,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3046,Z6937,Z3046,Z3046⟩,⟨Z3981,Z7631,Z3981,Z3981⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4117,Z7781,(R u74 (R u65 Z66 65) 74)⟩,⟨(R u32 Z1210 32),Z5306,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2168,Z6100,Z2168,Z2168⟩,⟨Z3103,Z6968,Z3103,Z3103⟩⟩,⟨⟨(R Z350 u69 69),Z4609,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1444 96),Z5560,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2351 48),(R Z6360 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3328,(R Z7125 u89 89),Z3328,Z3328⟩⟩,⟨⟨(R Z694 u10 10),Z4898,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1633 32),Z5742,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),(R Z6680 u118 118),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,⟨Z3555,(R Z7382 u75 75),Z3555,Z3555⟩⟩,⟨⟨Z967,Z5104,Z967,Z967⟩,⟨(R (R u37 (R Z1892 u33 33) 37) u53 53),Z5860,(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R u37 (R Z1892 u33 33) 37) u53 53)⟩,⟨(R u113 Z2936 113),(R (R Z6830 u68 68) u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3810,(R Z7515 u89 89),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4236,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u96 Z1247 96),Z5368,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2223,Z6160,Z2223,Z2223⟩,⟨(R Z3156 u117 117),(R Z7022 u118 118),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u74 Z502 74),Z4705,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u85 Z1501 85),Z5624,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2389 112),Z6416,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3385,(R Z7164 u118 118),Z3385,Z3385⟩⟩,⟨⟨Z740,Z4928,Z740,Z740⟩,⟨(R u96 Z1657 96),Z5776,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2648,(R (R Z6726 u68 68) u118 118),Z2648,Z2648⟩,⟨Z3618,Z7408,Z3618,Z3618⟩⟩,⟨⟨Z992,Z5152,Z992,Z992⟩,⟨(R (R (R Z1973 u98 98) u101 101) u118 118),Z5942,(R (R (R Z1973 u98 98) u101 101) u118 118),(R (R (R Z1973 u98 98) u101 101) u118 118)⟩,⟨Z2989,(R (R Z6875 u68 68) u118 118),Z2989,Z2989⟩,⟨Z3847,(R Z7558 u118 118),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z289,Z4353,Z289,Z289⟩,⟨Z1351,Z5404,Z1351,Z1351⟩,⟨(R u48 Z2259 48),(R (R Z6274 u75 75) u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u55 Z3222 55),(R Z7067 u75 75),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4759,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1546 96),Z5679,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2434 112),(R Z6500 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3439,(R Z7307 u75 75),Z3439,Z3439⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5001,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1796,Z5805,Z1796,Z1796⟩,⟨Z2679,(R (R Z6764 u68 68) u75 75),Z2679,Z2679⟩,⟨Z3661,(R Z7442 u89 89),Z3661,Z3661⟩⟩,⟨⟨(R Z1038 u68 68),Z5213,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R Z2028 u119 119),(R Z6004 u68 68),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6918 u75 75),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z3874,Z7612,Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z310,Z4501,Z310,Z310⟩,⟨(R (R Z1407 u75 75) u89 89),Z5489,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u37 Z2312 37),Z6322,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7090 u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z634,Z4839,Z634,Z634⟩,⟨(R u32 Z1578 32),Z5705,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2478 112),Z6594,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3491,(R Z7331 u75 75),Z3491,Z3491⟩⟩,⟨⟨Z923,Z5063,Z923,Z923⟩,⟨(R u34 Z1822 34),Z5830,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),(R (R Z6788 u68 68) u118 118),(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩,⟨Z3759,Z7478,Z3759,Z3759⟩⟩,⟨⟨(R u85 Z1126 85),Z5267,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2083,Z6050,Z2083,Z2083⟩,⟨Z3050,Z6944,Z3050,Z3050⟩,⟨Z4001,(R (R Z7700 u89 89) u118 118),Z4001,Z4001⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4133,Z7794,(R u65 Z127 65)⟩,⟨(R u32 Z1218 32),Z5330,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u74 Z2181 74),Z6112,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3109,(R Z6985 u89 89),Z3109,Z3109⟩⟩,⟨⟨Z377,Z4625,Z377,Z377⟩,⟨(R u96 Z1451 96),Z5565,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2361 48),Z6376,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3337,Z7139,Z3337,Z3337⟩⟩,⟨⟨(R u74 Z703 74),Z4904,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1645 96),Z5746,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2574 u98 98) u118 118),(R Z6688 u118 118),(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,⟨Z3561,(R Z7387 u75 75),Z3561,Z3561⟩⟩,⟨⟨Z971,Z5128,Z971,Z971⟩,⟨(R (R u37 (R Z1897 u33 33) 37) u53 53),Z5865,(R (R u37 (R Z1897 u33 33) 37) u53 53),(R (R u37 (R Z1897 u33 33) 37) u53 53)⟩,⟨Z2959,(R (R Z6836 u68 68) u89 89),Z2959,Z2959⟩,⟨Z3817,(R Z7520 u89 89),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z247,Z4249,Z247,Z247⟩,⟨(R (R Z1279 u9 9) u57 57),Z5374,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2232,(R Z6236 u75 75),Z2232,Z2232⟩,⟨Z3166,(R Z7029 u118 118),Z3166,Z3166⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4720,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R Z1515 u89 89),Z5652,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2404 48),Z6428,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3395,Z7171,Z3395,Z3395⟩⟩,⟨⟨Z747,Z4940,Z747,Z747⟩,⟨(R u34 Z1723 34),Z5787,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6732 u68 68) u75 75),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3633,Z7414,Z3633,Z3633⟩⟩,⟨⟨Z1010,Z5164,Z1010,Z1010⟩,⟨Z1977,(R Z5956 u68 68),Z1977,Z1977⟩,⟨Z2994,Z6886,Z2994,Z2994⟩,⟨Z3855,(R Z7581 u89 89),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4397,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1362,Z5416,Z1362,Z1362⟩,⟨(R u112 Z2273 112),(R Z6286 u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u55 Z3229 55),Z7073,(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨(R Z588 u10 10),Z4774,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1556 96),Z5684,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2457 48),(R (R Z6514 u89 89) u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3447,(R Z7314 u75 75),Z3447,Z3447⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5020,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1800,Z5810,Z1800,Z1800⟩,⟨Z2750,(R (R Z6770 u68 68) u75 75),Z2750,Z2750⟩,⟨Z3668,(R Z7456 u118 118),Z3668,Z3668⟩⟩,⟨⟨(R u85 Z1070 85),Z5230,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u48 Z2045 48),(R (R Z6012 u68 68) u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3031,(R Z6925 u75 75),Z3031,Z3031⟩,⟨Z3880,Z7617,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4529,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R Z1411 u75 75),Z5508,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2327,(R Z6330 u118 118),Z2327,Z2327⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7096 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z648,Z4848,Z648,Z648⟩,⟨(R u96 Z1599 96),Z5713,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2482 112),Z6632,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3498,(R (R (R Z7348 u75 75) u89 89) u118 118),Z3498,Z3498⟩⟩,⟨⟨Z928,Z5068,Z928,Z928⟩,⟨Z1850,Z5834,Z1850,Z1850⟩,⟨(R u55 Z2843 55),(R Z6793 u68 68),(R u55 Z2843 55),(R u55 Z2843 55)⟩,⟨Z3763,Z7486,Z3763,Z3763⟩⟩,⟨⟨(R Z1147 u118 118),Z5278,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6074,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3055,Z6950,Z3055,Z3055⟩,⟨Z4025,(R Z7712 u89 89),Z4025,Z4025⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z4189,(R Z7834 u118 118),Z159⟩,⟨(R u96 Z1232 96),Z5353,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2197,Z6120,Z2197,Z2197⟩,⟨(R (R Z3127 u53 53) u57 57),Z7002,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z383,Z4637,Z383,Z383⟩,⟨(R u96 Z1458 96),Z5581,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2375 112),(R Z6384 u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3357,Z7152,Z3357,Z3357⟩⟩,⟨⟨(R u74 Z715 74),Z4912,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1649 96),Z5758,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2615 113),Z6712,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3577,(R Z7396 u75 75),Z3577,Z3577⟩⟩,⟨⟨(R Z983 u81 81),Z5138,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u37 (R u34 Z1929 34) 37),Z5871,(R u37 (R u34 Z1929 34) 37),(R u37 (R u34 Z1929 34) 37)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6850 u68 68),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3822,Z7538,Z3822,Z3822⟩⟩⟩,⟨⟨⟨Z263,Z4281,Z263,Z263⟩,⟨Z1316,Z5381,Z1316,Z1316⟩,⟨(R Z2239 u75 75),(R (R Z6250 u75 75) u89 89),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3177,(R Z7055 u75 75),Z3177,Z3177⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4741,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1522 32),Z5661,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2409 48),Z6440,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3425,(R (R Z7296 u75 75) u89 89),Z3425,Z3425⟩⟩,⟨⟨(R Z773 u75 75),Z4951,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z5793,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨Z2671,(R (R Z6737 u68 68) u89 89),Z2671,Z2671⟩,⟨Z3641,Z7420,Z3641,Z3641⟩⟩,⟨⟨Z1017,Z5186,Z1017,Z1017⟩,⟨(R u55 (R u37 Z1993 37) 55),(R (R Z5968 u68 68) u75 75),(R u55 (R u37 Z1993 37) 55),(R u55 (R u37 Z1993 37) 55)⟩,⟨Z2998,Z6892,Z2998,Z2998⟩,⟨Z3860,(R Z7586 u89 89),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4429,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1374,Z5459,Z1374,Z1374⟩,⟨(R u112 Z2280 112),Z6294,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3259 u119 119),Z7079,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z4787,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R u96 Z1560 96),Z5694,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2467 48),(R Z6528 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3455,(R Z7319 u75 75),Z3455,Z3455⟩⟩,⟨⟨Z894,Z5046,Z894,Z894⟩,⟨Z1812,Z5814,Z1812,Z1812⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z6776 u68 68) u75 75),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3701,Z7468,Z3701,Z3701⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5248,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2061 112),Z6030,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3041,(R Z6930 u75 75),Z3041,Z3041⟩,⟨Z3906,Z7622,Z3906,Z3906⟩⟩⟩,⟨⟨⟨Z334,Z4573,Z334,Z334⟩,⟨(R u32 Z1419 32),Z5543,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2337,Z6342,Z2337,Z2337⟩,⟨Z3320,(R Z7102 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4859,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1603 96),Z5724,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2487 112),Z6648,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3505,(R Z7363 u75 75),Z3505,Z3505⟩⟩,⟨⟨(R Z933 u81 81),Z5072,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1867 u68 68) u98 98),Z5845,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨(R (R Z2888 u118 118) u119 119),(R Z6804 u68 68),(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,⟨Z3769,Z7492,Z3769,Z3769⟩⟩,⟨⟨(R u85 Z1177 85),Z5288,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2133 u73 73),(R Z6081 u118 118),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3078,Z6956,Z3078,Z3078⟩,⟨Z4045,(R Z7720 u89 89),Z4045,Z4045⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4093,(R Z7777 u118 118),(R u65 Z23 65)⟩,⟨(R Z1199 u119 119),Z5303,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u34 Z2144 34),Z6092,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z3099,Z6964,Z3099,Z3099⟩⟩,⟨⟨(R Z347 u69 69),Z4593,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u32 Z1431 32),Z5555,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2345 u101 101),(R Z6357 u89 89),(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3325,(R Z7121 u89 89),Z3325,Z3325⟩⟩,⟨⟨Z679,Z4874,Z679,Z679⟩,⟨(R u96 Z1608 96),Z5733,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2512 113),Z6668,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3530,(R Z7377 u75 75),Z3530,Z3530⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5087,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u37 Z1875 37),Z5857,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u113 Z2927 113),(R (R Z6813 u68 68) u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3794,Z7499,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4221,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1242 96),Z5360,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2209,Z6148,Z2209,Z2209⟩,⟨(R Z3152 u117 117),Z7016,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u74 Z498 74),Z4685,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1489,Z5597,Z1489,Z1489⟩,⟨(R u112 Z2386 112),(R Z6406 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3380,Z7160,Z3380,Z3380⟩⟩,⟨⟨Z737,Z4925,Z737,Z737⟩,⟨(R u96 Z1654 96),Z5765,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2645,(R Z6722 u68 68),Z2645,Z2645⟩,⟨Z3615,Z7404,Z3615,Z3615⟩⟩,⟨⟨Z989,Z5145,Z989,Z989⟩,⟨(R u34 Z1943 34),Z5918,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z2985,(R Z6867 u68 68),Z2985,Z2985⟩,⟨Z3829,(R Z7552 u118 118),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z286,Z4333,Z286,Z286⟩,⟨Z1348,Z5393,Z1348,Z1348⟩,⟨(R u48 Z2249 48),(R Z6268 u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3208 u118 118),(R (R Z7063 u75 75) u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4756,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1533 32),Z5673,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2431 112),(R Z6497 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3434,(R Z7304 u75 75),Z3434,Z3434⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4992,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5800,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2676,(R Z6745 u68 68),Z2676,Z2676⟩,⟨Z3649,(R Z7438 u89 89),Z3649,Z3649⟩⟩,⟨⟨Z1030,Z5202,Z1030,Z1030⟩,⟨(R Z2025 u101 101),(R Z5994 u68 68),(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z3018,Z6899,Z3018,Z3018⟩,⟨Z3868,Z7602,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z304,Z4489,Z304,Z304⟩,⟨Z1382,Z5479,Z1382,Z1382⟩,⟨(R u37 Z2303 37),(R Z6308 u89 89),(R u37 Z2303 37),(R u37 Z2303 37)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7086,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z626,Z4826,Z626,Z626⟩,⟨(R u32 Z1575 32),Z5702,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2475 112),(R Z6584 u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3467,(R (R Z7327 u75 75) u118 118),Z3467,Z3467⟩⟩,⟨⟨Z920,Z5060,Z920,Z920⟩,⟨Z1818,Z5825,Z1818,Z1818⟩,⟨(R u55 Z2807 55),(R Z6784 u68 68),(R u55 Z2807 55),(R u55 Z2807 55)⟩,⟨Z3724,(R Z7474 u118 118),Z3724,Z3724⟩⟩,⟨⟨Z1121,Z5263,Z1121,Z1121⟩,⟨(R u112 Z2071 112),Z6044,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3047,Z6940,Z3047,Z3047⟩,⟨Z3985,Z7632,Z3985,Z3985⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4121,(R Z7782 u118 118),(R u65 Z67 65)⟩,⟨(R u32 Z1212 32),Z5307,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u74 Z2169 74),(R Z6106 u75 75),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3104,Z6969,Z3104,Z3104⟩⟩,⟨⟨(R Z352 u69 69),Z4613,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u96 Z1445 96),Z5562,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2352 48),Z6366,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3331,(R Z7126 u89 89),Z3331,Z3331⟩⟩,⟨⟨Z695,Z4900,Z695,Z695⟩,⟨(R u32 Z1642 32),Z5743,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2550 113),(R Z6682 u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3557,(R (R Z7383 u75 75) u118 118),Z3557,Z3557⟩⟩,⟨⟨Z968,Z5105,Z968,Z968⟩,⟨(R u37 (R Z1893 u33 33) 37),Z5862,(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨(R Z2942 u89 89),(R (R Z6832 u68 68) u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩,⟨Z3811,(R Z7516 u89 89),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4237,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1255,Z5369,Z1255,Z1255⟩,⟨Z2226,Z6164,Z2226,Z2226⟩,⟨(R Z3157 u117 117),Z7024,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R u74 Z503 74),Z4709,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u85 Z1506 85),Z5630,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2390 112),Z6422,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3388,(R Z7165 u118 118),Z3388,Z3388⟩⟩,⟨⟨Z741,Z4929,Z741,Z741⟩,⟨(R u96 Z1658 96),Z5778,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6728 u68 68),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3619,Z7409,Z3619,Z3619⟩⟩,⟨⟨Z993,Z5156,Z993,Z993⟩,⟨(R (R Z1974 u101 101) u118 118),Z5946,(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨Z2990,(R (R Z6876 u68 68) u118 118),Z2990,Z2990⟩,⟨Z3848,Z7565,Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z290,Z4361,Z290,Z290⟩,⟨(R u74 Z1353 74),Z5405,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2260 48),(R (R Z6276 u75 75) u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u55 Z3225 55),Z7068,(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨Z565,Z4763,Z565,Z565⟩,⟨(R u96 Z1547 96),Z5681,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2435 112),(R Z6508 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3443,(R (R Z7309 u75 75) u89 89),Z3443,Z3443⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5003,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1797,Z5806,Z1797,Z1797⟩,⟨Z2680,(R (R Z6765 u68 68) u75 75),Z2680,Z2680⟩,⟨Z3663,(R Z7443 u89 89),Z3663,Z3663⟩⟩,⟨⟨(R Z1039 u68 68),Z5217,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R (R Z2029 u101 101) u119 119),(R Z6006 u68 68),(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6919 u75 75),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3875,(R Z7613 u118 118),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z320,Z4509,Z320,Z320⟩,⟨(R Z1408 u89 89),Z5499,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u37 Z2313 37),Z6324,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7092,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z639 u9 9),Z4840,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1580 32),Z5706,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2479 112),Z6596,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3493,(R (R Z7344 u75 75) u89 89),Z3493,Z3493⟩⟩,⟨⟨Z924,Z5064,Z924,Z924⟩,⟨Z1828,Z5831,Z1828,Z1828⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),(R Z6790 u68 68),(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩,⟨Z3760,(R Z7480 u118 118),Z3760,Z3760⟩⟩,⟨⟨(R u85 Z1127 85),Z5271,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2084,(R Z6058 u89 89),Z2084,Z2084⟩,⟨Z3051,Z6945,Z3051,Z3051⟩,⟨Z4009,(R Z7702 u89 89),Z4009,Z4009⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4148,(R Z7818 u118 118),(R u65 Z130 65)⟩,⟨(R u32 Z1219 32),Z5332,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2183 u98 98),Z6114,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3115,(R Z6986 u89 89),Z3115,Z3115⟩⟩,⟨⟨Z378,Z4629,Z378,Z378⟩,⟨(R u96 Z1452 96),Z5573,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2362 48),Z6378,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3339,(R Z7140 u118 118),Z3339,Z3339⟩⟩,⟨⟨(R u74 Z704 74),Z4909,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1646 96),Z5747,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2603 113),Z6704,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3563,(R (R Z7389 u75 75) u118 118),Z3563,Z3563⟩⟩,⟨⟨Z972,Z5132,Z972,Z972⟩,⟨Z1924,Z5868,Z1924,Z1924⟩,⟨Z2962,(R (R Z6837 u68 68) u89 89),Z2962,Z2962⟩,⟨Z3818,(R Z7521 u89 89),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z249,Z4257,Z249,Z249⟩,⟨(R (R Z1280 u9 9) u57 57),Z5376,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2236,(R Z6238 u75 75),Z2236,Z2236⟩,⟨Z3167,Z7036,Z3167,Z3167⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4725,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨Z1519,Z5657,Z1519,Z1519⟩,⟨(R u48 Z2405 48),(R Z6430 u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3397,Z7172,Z3397,Z3397⟩⟩,⟨⟨Z748,Z4942,Z748,Z748⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),Z5788,(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨Z2664,(R Z6733 u68 68),Z2664,Z2664⟩,⟨Z3635,Z7416,Z3635,Z3635⟩⟩,⟨⟨Z1011,Z5183,Z1011,Z1011⟩,⟨(R u55 (R u37 Z1980 37) 55),(R Z5958 u68 68),(R u55 (R u37 Z1980 37) 55),(R u55 (R u37 Z1980 37) 55)⟩,⟨Z2995,Z6887,Z2995,Z2995⟩,⟨Z3856,(R Z7582 u89 89),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4405,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1368,Z5417,Z1368,Z1368⟩,⟨(R u112 Z2274 112),(R Z6288 u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3234,Z7075,Z3234,Z3234⟩⟩,⟨⟨Z590,Z4775,Z590,Z590⟩,⟨(R u96 Z1557 96),Z5685,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2461 48),(R (R Z6516 u89 89) u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3451,(R (R Z7315 u75 75) u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5024,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1808,Z5811,Z1808,Z1808⟩,⟨Z2754,(R (R Z6772 u68 68) u75 75),Z2754,Z2754⟩,⟨Z3670,Z7458,Z3670,Z3670⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5239,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u48 Z2047 48),(R Z6020 u68 68),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3032,(R Z6926 u75 75),Z3032,Z3032⟩,⟨Z3881,(R Z7618 u118 118),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z331,Z4532,Z331,Z331⟩,⟨(R (R Z1412 u75 75) u89 89),Z5526,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2328,(R Z6332 u118 118),Z2328,Z2328⟩,⟨Z3317,Z7098,Z3317,Z3317⟩⟩,⟨⟨Z654,Z4849,Z654,Z654⟩,⟨(R u96 Z1600 96),Z5720,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2483 112),(R Z6636 u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3500,(R (R Z7350 u75 75) u89 89),Z3500,Z3500⟩⟩,⟨⟨(R Z930 u81 81),Z5069,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1852,Z5836,Z1852,Z1852⟩,⟨(R u55 Z2844 55),(R (R Z6795 u68 68) u89 89),(R u55 Z2844 55),(R u55 Z2844 55)⟩,⟨Z3764,Z7487,Z3764,Z3764⟩⟩,⟨⟨Z1148,Z5281,Z1148,Z1148⟩,⟨Z2110,Z6076,Z2110,Z2110⟩,⟨Z3056,Z6952,Z3056,Z3056⟩,⟨Z4033,(R (R Z7713 u89 89) u118 118),Z4033,Z4033⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z4197,(R Z7835 u118 118),Z160⟩,⟨(R u96 Z1235 96),Z5354,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2202,(R Z6126 u89 89),Z2202,Z2202⟩,⟨(R (R Z3130 u53 53) u57 57),Z7003,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z400 u68 68),Z4645,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨Z1466,Z5584,Z1466,Z1466⟩,⟨(R u112 Z2376 112),Z6392,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3359,(R Z7153 u118 118),Z3359,Z3359⟩⟩,⟨⟨Z721,Z4915,Z721,Z721⟩,⟨(R u96 Z1650 96),Z5759,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2616 113),(R Z6713 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3589,(R Z7397 u75 75),Z3589,Z3589⟩⟩,⟨⟨(R Z984 u81 81),Z5141,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u37 (R u34 Z1930 34) 37),Z5872,(R u37 (R u34 Z1930 34) 37),(R u37 (R u34 Z1930 34) 37)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6851 u68 68) u118 118),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3823,Z7546,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z267,Z4285,Z267,Z267⟩,⟨Z1329,Z5386,Z1329,Z1329⟩,⟨(R Z2240 u75 75),(R (R Z6252 u75 75) u89 89),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3180,(R (R Z7057 u75 75) u89 89),Z3180,Z3180⟩⟩,⟨⟨Z518,Z4742,Z518,Z518⟩,⟨(R u32 Z1523 32),Z5666,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2411 48),Z6442,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3427,(R Z7298 u75 75),Z3427,Z3427⟩⟩,⟨⟨Z774,Z4957,Z774,Z774⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z5794,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨Z2672,(R Z6739 u68 68),Z2672,Z2672⟩,⟨Z3642,Z7421,Z3642,Z3642⟩⟩,⟨⟨Z1019,Z5189,Z1019,Z1019⟩,⟨(R u55 Z1996 55),(R Z5970 u68 68),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2999,Z6894,Z2999,Z2999⟩,⟨Z3861,(R Z7587 u89 89),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z299,Z4445,Z299,Z299⟩,⟨Z1375,Z5473,Z1375,Z1375⟩,⟨(R u112 Z2281 112),Z6296,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3260,Z7080,Z3260,Z3260⟩⟩,⟨⟨Z618,Z4789,Z618,Z618⟩,⟨(R u96 Z1561 96),Z5695,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2471 48),(R Z6532 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3456,(R (R Z7321 u75 75) u89 89),Z3456,Z3456⟩⟩,⟨⟨(R Z905 u50 50),Z5053,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1813,Z5815,Z1813,Z1813⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z6778 u68 68) u75 75),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3703,(R Z7469 u118 118),Z3703,Z3703⟩⟩,⟨⟨Z1095,Z5252,Z1095,Z1095⟩,⟨(R u112 Z2064 112),Z6032,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3042,Z6932,Z3042,Z3042⟩,⟨Z3942,(R Z7624 u118 118),Z3942,Z3942⟩⟩⟩,⟨⟨⟨Z335,Z4577,Z335,Z335⟩,⟨(R u32 Z1420 32),Z5547,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2340,Z6344,Z2340,Z2340⟩,⟨Z3321,Z7104,Z3321,Z3321⟩⟩,⟨⟨(R Z668 u69 69),Z4862,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1604 96),Z5726,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),Z6652,(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3506,(R Z7364 u75 75),Z3506,Z3506⟩⟩,⟨⟨(R Z934 u81 81),Z5076,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1868 u68 68) u98 98),Z5849,(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨(R (R Z2890 u118 118) u119 119),(R (R Z6807 u68 68) u89 89),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,⟨Z3771,Z7494,Z3771,Z3771⟩⟩,⟨⟨(R u85 Z1185 85),Z5291,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R Z2134 u73 73),(R Z6082 u118 118),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3080,Z6957,Z3080,Z3080⟩,⟨Z4065,(R Z7721 u89 89),Z4065,Z4065⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31915 ok31915)
