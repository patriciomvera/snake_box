import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s36191 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 7379409277394614468624) (lf 111055640870932) (lf 1138823)) (node (lf 3154436111) (lf 6862972514117985091624) (lf 3154436111) (lf 3154436111)) (node (lf 5302181903) (lf 134151224172660) (lf 5302181903) (lf 5302181903)) (node (lf 7584194641) (lf 891789696731021320) (lf 7584194641) (lf 7584194641))) (node (node (lf 87420906365063) (lf 7822176175558769311768) (lf 8707773012386257649686) (lf 87420906365063)) (node (lf 3825655833) (lf 1116987273910353964) (lf 3825655833) (lf 3825655833)) (node (lf 48934106587159) (lf 88520215904270) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643749955257345633878072) (lf 1125991174495322120) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 84628054252200188107210760) (lf 9150548914451132366872) (lf 7305793449980110340134) (lf 84628054252200188107210760)) (node (lf 12819325087) (lf 918833288486420532) (lf 12819325087) (lf 12819325087)) (node (lf 122610245066955) (lf 91270269943834) (lf 122610245066955) (lf 122610245066955)) (node (lf 3408153) (lf 8707538819708075819020) (lf 3408153) (lf 3408153))) (node (node (lf 12081004712) (lf 954848891231698972) (lf 9076843028238220197958) (lf 12081004712)) (node (lf 57729259970569) (lf 1116994970625966138) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990891) (lf 1157536168062566468) (lf 1990891) (lf 1990891)) (node (lf 3473785) (lf 9076545759876487626766) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13355835527) (lf 837748703984304144) (lf 1126008766681628692) (lf 13355835527)) (node (lf 7583703081) (lf 7600959370658021179432) (lf 7583703081) (lf 7583703081)) (node (lf 7583965261) (lf 17247387656) (lf 7583965261) (lf 7583965261)) (node (lf 2007157) (lf 1044913185854963720) (lf 2007157) (lf 2007157))) (node (node (lf 7600842271574581174410) (lf 7822203197156533583896) (lf 1044926379994693658) (lf 7600842271574581174410)) (node (lf 16711622809) (lf 7600896323561772761134) (lf 16711622809) (lf 16711622809)) (node (lf 135804116164807) (lf 1107974028549603342) (lf 135804116164807) (lf 135804116164807)) (node (lf 69277555056698) (lf 1107993268392067080) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 33537051025429) (lf 7822131141761518780444) (lf 909834881834975282) (lf 33537051025429)) (node (lf 2105535) (lf 900819989488533558) (lf 2105535) (lf 2105535)) (node (lf 8389369933) (lf 127554154201114) (lf 8389369933) (lf 8389369933)) (node (lf 3457321) (lf 9224119711366920847372) (lf 3457321) (lf 3457321))) (node (node (lf 127004935774343) (lf 774706005782396958) (lf 127004935774343) (lf 127004935774343)) (node (lf 49483258363979) (lf 109959619510344) (lf 49483258363979) (lf 49483258363979)) (node (lf 65978214719560) (lf 1157540566243360838) (lf 65978214719560) (lf 65978214719560)) (node (lf 963877532305375248) (lf 9224254820455253835790) (lf 963877532305375248) (lf 963877532305375248)))) (node (node (node (lf 13624270987) (lf 6198808653873847435288) (lf 882787994900316182) (lf 13624270987)) (node (lf 1482805) (lf 1116985074887098408) (lf 1482805) (lf 1482805)) (node (lf 133604958691475) (lf 141303753916424) (lf 133604958691475) (lf 133604958691475)) (node (lf 136355885252788) (lf 137447140917256) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 96767761850508) (lf 7822239225953552613400) (lf 1126007667169984538) (lf 96767761850508)) (node (lf 16778756283) (lf 918829989817319470) (lf 16778756283) (lf 16778756283)) (node (lf 8120901719) (lf 111061479538708) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672658419804) (lf 1126029657402867720) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 34636696870935) (lf 7600842270470639566876) (lf 1126010965704917042) (lf 34636696870935)) (node (lf 1613893) (lf 9150666024534118629430) (lf 1613893) (lf 1613893)) (node (lf 8523604047) (lf 1157533967026012198) (lf 8523604047) (lf 8523604047)) (node (lf 3473729) (lf 9076707888363561631756) (lf 3473729) (lf 3473729))) (node (node (lf 11879653543) (lf 8043600158137004769310) (lf 11879653543) (lf 11879653543)) (node (lf 8634058124478159274122) (lf 112158642765900) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846266603) (lf 1107996569813041226) (lf 16846266603) (lf 16846266603)) (node (lf 107214061666350) (lf 82466727706644) (lf 107214061666350) (lf 107214061666350)))) (node (node (node (lf 112711552868493) (lf 7526983234382605828120) (lf 9224119716864478986262) (lf 112711552868493)) (node (lf 93696104730989123407757334) (lf 837764097147093036) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762089264516544363790356) (lf 1157540562351046668) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1117028513516142806) (lf 111055640674312) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 47281013456919) (lf 7896107267041817853976) (lf 1108013059601661978) (lf 47281013456919)) (node (lf 12685058221) (lf 963865986225324078) (lf 12685058221) (lf 12685058221)) (node (lf 14564270233) (lf 747686058896179222) (lf 14564270233) (lf 14564270233)) (node (lf 2105593) (lf 882782497342128140) (lf 2105593) (lf 2105593))) (node (node (lf 855771900802154638) (lf 8043618171436002656284) (lf 8707755023276515573828) (lf 855771900802154638)) (node (lf 127007486189767) (lf 8043708259921224646714) (lf 127007486189767) (lf 127007486189767)) (node (lf 729121) (lf 141300800766002) (lf 729121) (lf 729121)) (node (lf 3408225) (lf 675618012786769934) (lf 3408225) (lf 3408225))) (node (node (lf 7315234829) (lf 8855355976573503766558) (lf 7315234829) (lf 7315234829)) (node (lf 121509793849485) (lf 1080981566769725526) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507057627309) (lf 1157560360003092588) (lf 132507057627309) (lf 132507057627309)) (node (lf 131954482577520) (lf 129749620047892) (lf 131954482577520) (lf 131954482577520))))) (node (node (node (node (lf 1597579) (lf 6862972500923845558288) (lf 134148203626516) (lf 1597579)) (node (lf 855780697969049742) (lf 8855220874082240544808) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122609439694991) (lf 141296639508488) (lf 122609439694991) (lf 122609439694991)) (node (lf 111225898279994892218925104) (lf 1098955282677071880) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 113810124972175) (lf 9150341748868272947224) (lf 8560235088593331830806) (lf 113810124972175)) (node (lf 3825541145) (lf 810743598894448686) (lf 3825541145) (lf 3825541145)) (node (lf 65426781003799) (lf 891801246435426318) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775456473) (lf 115454224252936) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 972878685320454294) (lf 1080947481909264408) (lf 9224254833649393369126) (lf 972878685320454294)) (node (lf 860289795624386718) (lf 9150539922645040398388) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9224371956933029675210) (lf 107756703195162) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522841) (lf 76969169600524) (lf 3522841) (lf 3522841))) (node (node (lf 1368103) (lf 981870489130188828) (lf 9076843030437243453514) (lf 1368103)) (node (lf 99135754527527676485861384) (lf 918844283468480584) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577798375) (lf 1157540566109143108) (lf 16577798375) (lf 16577798375)) (node (lf 3391869) (lf 909805195020877838) (lf 3391869) (lf 3391869)))) (node (node (node (lf 891803995751956615) (lf 918813497277120528) (lf 1126010965704917012) (lf 891803995751956615)) (node (lf 11879702673) (lf 9150485872852442087464) (lf 11879702673) (lf 11879702673)) (node (lf 7583965201) (lf 141300532297736) (lf 7583965201) (lf 7583965201)) (node (lf 68727329169461) (lf 82464848642056) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9346855575561) (lf 9150368770466037219352) (lf 1125991174495322138) (lf 9346855575561)) (node (lf 4228341811) (lf 9150422825756193669166) (lf 4228341811) (lf 4228341811)) (node (lf 122609976533143) (lf 10804740116) (lf 122609976533143) (lf 122609976533143)) (node (lf 138004951548122) (lf 1062958370958917640) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 51129237020685) (lf 9150296715071022415900) (lf 1107993268392067122) (lf 51129237020685)) (node (lf 2105533) (lf 918834387998048310) (lf 2105533) (lf 2105533)) (node (lf 14832853197) (lf 134151224066074) (lf 14832853197) (lf 14832853197)) (node (lf 3440941) (lf 1044912086343630860) (lf 3440941) (lf 3440941))) (node (node (lf 819750800968704134) (lf 7822203200455068467230) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 120410416455883) (lf 954875279510765644) (lf 120410416455883) (lf 120410416455883)) (node (lf 132506789404873) (lf 1157554859894734918) (lf 132506789404873) (lf 132506789404873)) (node (lf 963877532842246168) (lf 9076707889463073259534) (lf 963877532842246168) (lf 963877532842246168)))) (node (node (node (lf 3020038157) (lf 7379400274593406222360) (lf 1062931982679490582) (lf 3020038157)) (node (lf 11363716799950764785684) (lf 7527055302971760164908) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 133605361344659) (lf 1157503178955145228) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528440148023) (lf 882787994900283400) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 29139004497941) (lf 9150404799263056248856) (lf 1062958370958917658) (lf 29139004497941)) (node (lf 4094124077) (lf 8043708253324154880046) (lf 4094124077) (lf 4094124077)) (node (lf 5973385241) (lf 141301337702420) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792886373586534460) (lf 6124958620587021942796) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 52231030431771) (lf 6862999529118679597084) (lf 1126015363751493682) (lf 52231030431771)) (node (lf 954875284611965122) (lf 100064014860342) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967070927) (lf 1044926383820439590) (lf 14967070927) (lf 14967070927)) (node (lf 3424585) (lf 747675606019375118) (lf 3424585) (lf 3424585))) (node (node (lf 128105521160359) (lf 7379535385880762466334) (lf 128105521160359) (lf 128105521160359)) (node (lf 42336231399437) (lf 963883578411368526) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 1157552661676752978) (lf 1941613) (lf 1941613)) (node (lf 107214598553654) (lf 1044917583901540372) (lf 107214598553654) (lf 107214598553654)))) (node (node (node (lf 918828891648401546) (lf 8043492068447412797464) (lf 945838390623223830) (lf 918828891648401546)) (node (lf 135802505322663) (lf 8043699245025388494892) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704738771155) (lf 1157559254048997388) (lf 134704738771155) (lf 134704738771155)) (node (lf 1117028512710705334) (lf 134148203429896) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 118209782145171) (lf 900803496814116888) (lf 1126029657402867738) (lf 118209782145171)) (node (lf 4228341815) (lf 9150666020136072118318) (lf 4228341815) (lf 4228341815)) (node (lf 67626206978123) (lf 1157532866440626198) (lf 67626206978123) (lf 67626206978123)) (node (lf 3449251) (lf 1044912086343385100) (lf 3449251) (lf 3449251))) (node (node (lf 8191210140627843072142) (lf 837755301054070812) (lf 9224281871739832057924) (lf 8191210140627843072142)) (node (lf 127008023109831) (lf 8043735281518988918842) (lf 127008023109831) (lf 127008023109831)) (node (lf 1827033) (lf 127554154201138) (lf 1827033) (lf 1827033)) (node (lf 3514795) (lf 8559964868217642598414) (lf 3514795) (lf 3514795))) (node (node (lf 130304007577741) (lf 7896134291938117009438) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 1080983765792981082) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307833036972) (lf 1157560360539963508) (lf 130307833036972) (lf 130307833036972)) (node (lf 5756068777307456864272) (lf 91262820859924) (lf 5756068777307456864272) (lf 5756068777307456864272))))) (node (node (node (node (lf 172041) (lf 8855220860888101011472) (lf 909834881834975252) (lf 172041)) (node (lf 855780697969049742) (lf 7379517376979811090472) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 113813011087502) (lf 17247141896) (lf 113813011087502) (lf 113813011087502)) (node (lf 1153054011597586608) (lf 675618010907656200) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 113811198697611) (lf 7527046284777389129752) (lf 9076861016248450646038) (lf 113811198697611)) (node (lf 12416639145) (lf 7896026214343152943150) (lf 12416639145) (lf 12416639145)) (node (lf 135804250415315) (lf 945844441963970574) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302812229816) (lf 135247849472008) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 50029859676187) (lf 6198817663272125448220) (lf 9002902911963730853926) (lf 50029859676187)) (node (lf 499761) (lf 98964503232564) (lf 499761) (lf 499761)) (node (lf 1126020867820241098) (lf 108862456250394) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3473693) (lf 1107962482066145292) (lf 3473693) (lf 3473693))) (node (node (lf 3087335463) (lf 6715371534432717832222) (lf 9076897078030818508882) (lf 3087335463)) (node (lf 128107668906181) (lf 8855401035659521736776) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 1157554859760517188) (lf 16577781927) (lf 16577781927)) (node (lf 3506557) (lf 1107963581577969678) (lf 3506557) (lf 3506557)))) (node (node (node (lf 4899151881) (lf 981863891926204432) (lf 1108000964973576212) (lf 4899151881)) (node (lf 16174686381) (lf 9150512894450206359592) (lf 16174686381) (lf 16174686381)) (node (lf 5772050515) (lf 141301337702408) (lf 5772050515) (lf 5772050515)) (node (lf 68177573347380) (lf 107756703088648) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 82208726765350394861289480) (lf 7379508360984463310872) (lf 115454224252954) (lf 82208726765350394861289480)) (node (lf 8254873651) (lf 7822320302841473335342) (lf 8254873651) (lf 8254873651)) (node (lf 8191327264458147414166) (lf 141298384551956) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1130536563082215610) (lf 1062960569982205960) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 85837127663781805736280076) (lf 7379454319987958022172) (lf 1044943972181000242) (lf 85837127663781805736280076)) (node (lf 1450145) (lf 927841587252805686) (lf 1450145) (lf 1450145)) (node (lf 14832738461) (lf 137449758998554) (lf 14832738461) (lf 14832738461)) (node (lf 3424565) (lf 1125976880844259340) (lf 3424565) (lf 3424565))) (node (node (lf 1035927981531652230) (lf 6862999530218191224862) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410282221707) (lf 8855419052257054507084) (lf 120410282221707) (lf 120410282221707)) (node (lf 136905372803241) (lf 1157560357452955718) (lf 136905372803241) (lf 136905372803241)) (node (lf 963877533110681628) (lf 9076743918260092289038) (lf 963877533110681628) (lf 963877533110681628)))) (node (node (node (lf 42334217805837) (lf 8043483061248158040088) (lf 747680004871340054) (lf 42334217805837)) (node (lf 134153036562613) (lf 783720901484331052) (lf 134153036562613) (lf 134153036562613)) (node (lf 8929206032956583854226) (lf 88520081489932) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 65978684325942) (lf 1062931982679457800) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 5704491029) (lf 7527109335172172431384) (lf 945866977925742618) (lf 5704491029)) (node (lf 4094074909) (lf 927837189206294574) (lf 4094074909) (lf 4094074909)) (node (lf 14564384981) (lf 134151224066068) (lf 14564384981) (lf 14564384981)) (node (lf 8523800671) (lf 7453124193896525578252) (lf 8523800671) (lf 8523800671))) (node (node (lf 86441664234464075638292494) (lf 6863008536317934354460) (lf 1099008059235991602) (lf 86441664234464075638292494)) (node (lf 1630279) (lf 8855337977568157040698) (lf 1630279) (lf 1630279)) (node (lf 14966972575) (lf 1157559255793827878) (lf 14966972575) (lf 14966972575)) (node (lf 3391821) (lf 909805195020632078) (lf 3391821) (lf 3391821))) (node (node (lf 3959808045) (lf 8043618172535514284062) (lf 3959808045) (lf 3959808045)) (node (lf 59928551661581) (lf 1080977168588996686) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 1157562557281550418) (lf 68726792233005) (lf 68726792233005)) (node (lf 963880284506996808) (lf 1125982378402168852) (lf 963880284506996808) (lf 963880284506996808)))) (node (node (node (lf 25840603766799) (lf 711652312464211992) (lf 1107967979624480790) (lf 25840603766799)) (node (lf 1107989974287311014) (lf 7896134299634698403884) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 134704738771141) (lf 88520215658510) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528440393817) (lf 882796790993436680) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 7895918115861830975622) (lf 7896134288639582126104) (lf 891803990382493734) (lf 7895918115861830975622)) (node (lf 4228309039) (lf 1116988373556199470) (lf 4228309039) (lf 4228309039)) (node (lf 52232909840411) (lf 1044923634303172630) (lf 52232909840411) (lf 52232909840411)) (node (lf 3383707) (lf 1125976880844013580) (lf 3383707) (lf 3383707))) (node (node (lf 270361) (lf 8043699236229295472668) (lf 9076861041537218084932) (lf 270361)) (node (lf 8486430125394151096454) (lf 8855419042361449857082) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2105565) (lf 141303753916466) (lf 2105565) (lf 2105565)) (node (lf 3457393) (lf 1044913185855062030) (lf 3457393) (lf 3457393))) (node (node (lf 1062952877965025420) (lf 8043744273325080887326) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1062970472097415308) (lf 1117024657305698416) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7583948847) (lf 1157562559697469558) (lf 7583948847) (lf 7583948847)) (node (lf 7600743184681767469072) (lf 945847186716147732) (lf 7600743184681767469072) (lf 7600743184681767469072))))) (node (node (node (node (lf 565269) (lf 7379535378184181071888) (lf 909835981346619412) (lf 565269)) (node (lf 7583703087) (lf 8043618178033072422952) (lf 7583703087) (lf 7583703087)) (node (lf 5436465225) (lf 91262015512584) (lf 5436465225) (lf 5436465225)) (node (lf 16846348531) (lf 882783596853706760) (lf 16846348531) (lf 16846348531))) (node (node (lf 113811198828687) (lf 6862972505321892069400) (lf 91262820859930) (lf 113811198828687)) (node (lf 12416622745) (lf 819750798014988334) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415255) (lf 1062938032275816462) (lf 135804250415255) (lf 135804250415255)) (node (lf 69827377979483) (lf 945863679390810120) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 49481915793435) (lf 6862900449926877265948) (lf 8707908129171172032550) (lf 49481915793435)) (node (lf 1564861) (lf 837769594705231926) (lf 1564861) (lf 1564861)) (node (lf 6241869853) (lf 115454224113690) (lf 6241869853) (lf 6241869853)) (node (lf 3490079) (lf 7305658327697637818380) (lf 3490079) (lf 3490079))) (node (node (lf 96218610196615) (lf 6420241643651337650206) (lf 96218610196615) (lf 96218610196615)) (node (lf 127557845983430) (lf 981894678385999944) (lf 127557845983430) (lf 127557845983430)) (node (lf 66528037642313) (lf 1157560357318737988) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506559) (lf 7748515294555805351950) (lf 3506559) (lf 3506559)))) (node (node (node (lf 40134926016521) (lf 1116971880747565072) (lf 1126034055449444372) (lf 40134926016521)) (node (lf 32439284441139) (lf 981877086199955496) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605092925651) (lf 141303082745864) (lf 133605092925651) (lf 133605092925651)) (node (lf 136355885498580) (lf 127550328307720) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 97316511015053) (lf 6863008534118911098904) (lf 137447141163034) (lf 97316511015053)) (node (lf 12752224443) (lf 7600977388355065577518) (lf 12752224443) (lf 12752224443)) (node (lf 9076798001593970114710) (lf 107762944606228) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732084797) (lf 1044950569250865160) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 990895282853224588) (lf 8043555121041219354652) (lf 945866977925742642) (lf 990895282853224588)) (node (lf 1614019) (lf 963870384137617462) (lf 1614019) (lf 1614019)) (node (lf 6376087583) (lf 882796797234806822) (lf 6376087583) (lf 6376087583)) (node (lf 3506491) (lf 7748524300655548481548) (lf 3506491) (lf 3506491))) (node (node (lf 57728185999369) (lf 6863008537417445982238) (lf 57728185999369) (lf 57728185999369)) (node (lf 8634058124478226456770) (lf 1080976069077368908) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1117024664621465768) (lf 1157552661139882058) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 878297596123529256) (lf 9076861011850404134926) (lf 878297596123529256) (lf 878297596123529256)))) (node (node (node (lf 112710479093899) (lf 6641539518842936737816) (lf 7748380190965030502422) (lf 112710479093899)) (node (lf 65424633258023) (lf 7527109346167288709164) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135158341) (lf 1157532865769537548) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775440055) (lf 91262015455240) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 30238650343447) (lf 8043618169236979400728) (lf 1108000964973576218) (lf 30238650343447)) (node (lf 8389107741) (lf 954858786836348974) (lf 8389107741) (lf 8389107741)) (node (lf 14564368585) (lf 137449758998548) (lf 14564368585) (lf 14564368585)) (node (lf 1056895) (lf 675616911396077580) (lf 1056895) (lf 1056895))) (node (node (lf 105014031999119) (lf 7379535384781250838556) (lf 1126034055449444402) (lf 105014031999119)) (node (lf 5235081287) (lf 8043699252721969889338) (lf 5235081287) (lf 5235081287)) (node (lf 761945) (lf 108856349179937) (lf 761945) (lf 761945)) (node (lf 3490127) (lf 1107963581577723918) (lf 3490127) (lf 3490127))) (node (node (lf 475182) (lf 837756400565698590) (lf 475182) (lf 475182)) (node (lf 121509793849541) (lf 1080980467258097748) (lf 121509793849541) (lf 121509793849541)) (node (lf 68177036410924) (lf 1157560359734657128) (lf 68177036410924) (lf 68177036410924)) (node (lf 112163273293900) (lf 108856348983316) (lf 112163273293900) (lf 112163273293900)))) (node (node (node (lf 42884040622095) (lf 6862945483724127797272) (lf 8560181045397803286550) (lf 42884040622095)) (node (lf 1107989974220062870) (lf 981879285088993324) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1098999269854716114) (lf 88520215707662) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 66528306077785) (lf 1044926379994693640) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 7896026205551422750854) (lf 927825094444171288) (lf 1062940778772709414) (lf 7896026205551422750854)) (node (lf 8523341871) (lf 7379535397975390371892) (lf 8523341871) (lf 8523341871)) (node (lf 67626072629275) (lf 1107974029086474262) (lf 67626072629275) (lf 67626072629275)) (node (lf 3457297) (lf 7231799293808627335180) (lf 3457297) (lf 3457297))) (node (node (lf 1319065) (lf 8043708243428550230044) (lf 9002920943954426413126) (lf 1319065)) (node (lf 57729259987013) (lf 9150666026733141884986) (lf 57729259987013) (lf 57729259987013)) (node (lf 1153043565163249824) (lf 891820489163980868) (lf 1153043565163249824) (lf 1153043565163249824)) (node (lf 3375481) (lf 747675606824828942) (lf 3375481) (lf 3375481))) (node (node (lf 3154436111) (lf 981871588641816606) (lf 3154436111) (lf 3154436111)) (node (lf 43435743043599) (lf 10805583880) (lf 43435743043599) (lf 43435743043599)) (node (lf 7516831790) (lf 76967558873096) (lf 7516831790) (lf 7516831790)) (node (lf 6862891436130552741904) (lf 1107976775717404692) (lf 6862891436130552741904) (lf 6862891436130552741904)))))) (node (node (node (node (node (lf 1204359) (lf 8043492064049366286352) (lf 115454224252948) (lf 1204359)) (node (lf 4228243471) (lf 7379481348182792060968) (lf 4228243471) (lf 4228243471)) (node (lf 100948774286038799349235726) (lf 141303753916449) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584161873) (lf 909804095508938760) (lf 7584161873) (lf 7584161873))) (node (node (lf 96216999387271) (lf 7895963151853741735960) (lf 9002920917566147346454) (lf 96216999387271)) (node (lf 8120639543) (lf 94566456721452) (lf 8120639543) (lf 8120639543)) (node (lf 65427317907539) (lf 141296774037518) (lf 65427317907539) (lf 65427317907539)) (node (lf 136905775554793) (lf 107756703334408) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 84628054252200188107194376) (lf 963853891597418520) (lf 7748515307749944885286) (lf 84628054252200188107194376)) (node (lf 12819292335) (lf 8855364995867386429492) (lf 12819292335) (lf 12819292335)) (node (lf 138003676356819) (lf 141298384551962) (lf 138003676356819) (lf 138003676356819)) (node (lf 3424537) (lf 9076473701182937939980) (lf 3424537) (lf 3424537))) (node (node (lf 1409192) (lf 8855419025868775440412) (lf 9224416980828165046342) (lf 1409192)) (node (lf 57729796874249) (lf 102263038115898) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925315) (lf 945863679390810145) (lf 1925315) (lf 1925315)) (node (lf 3506553) (lf 9224119712466432475150) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11208417415) (lf 7600959357463881646096) (lf 945866977925742612) (lf 11208417415)) (node (lf 7583703057) (lf 7822320299542938452008) (lf 7583703057) (lf 7583703057)) (node (lf 5436448785) (lf 107762944606216) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867093) (lf 1098956382188716040) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7600842271574581174406) (lf 7895990173451506008088) (lf 1062940778772611098) (lf 7600842271574581174406)) (node (lf 1531963) (lf 7822257252446690033710) (lf 1531963) (lf 1531963)) (node (lf 118211661586583) (lf 1157560353694859278) (lf 118211661586583) (lf 118211661586583)) (node (lf 68177976049722) (lf 1126007667169984520) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 51129237069845) (lf 7895918118056491204636) (lf 945863679390810162) (lf 51129237069845)) (node (lf 1548473) (lf 7896125297933001785398) (lf 1548473) (lf 1548473)) (node (lf 6241755165) (lf 141302814277658) (lf 6241755165) (lf 6241755165)) (node (lf 3506473) (lf 882782497342373900) (lf 3506473) (lf 3506473))) (node (node (lf 100617059360903) (lf 6862972508620426952734) (lf 100617059360903) (lf 100617059360903)) (node (lf 5235114059) (lf 8043708269816829296716) (lf 5235114059) (lf 5235114059)) (node (lf 65978214719528) (lf 1044943976006484038) (lf 65978214719528) (lf 65978214719528)) (node (lf 878288798956634136) (lf 7453376396575170412558) (lf 878288798956634136) (lf 878288798956634136)))) (node (node (node (lf 111060205011083) (lf 6420169582758764707864) (lf 891795194289274902) (lf 111060205011083)) (node (lf 31339638579221) (lf 1116985075021316136) (lf 31339638579221) (lf 31339638579221)) (node (lf 133605361377491) (lf 137449758998536) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023543) (lf 82465117093896) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 7896026202248525037592) (lf 909835981346619418) (lf 14161207443)) (node (lf 16778772667) (lf 918829989951537198) (lf 16778772667) (lf 16778772667)) (node (lf 5973401625) (lf 141300800765972) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658419772) (lf 1126034055449444360) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 52228882915351) (lf 8043564128240474112028) (lf 1044950569250865202) (lf 52228882915351)) (node (lf 46734412161093) (lf 1080963974583681078) (lf 46734412161093) (lf 46734412161093)) (node (lf 6375989279) (lf 909818394999078950) (lf 6375989279) (lf 6375989279)) (node (lf 3506497) (lf 9224416948942327840780) (lf 3506497) (lf 3506497))) (node (node (lf 12416524455) (lf 8855256897381701435422) (lf 12416524455) (lf 12416524455)) (node (lf 1679437) (lf 8855401038958056620110) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 1157560357721391178) (lf 15906726091) (lf 15906726091)) (node (lf 900827140072210486) (lf 882787994900283412) (lf 900827140072210486) (lf 900827140072210486)))) (node (node (node (lf 112711552966797) (lf 7600770210677578252312) (lf 882787994900512790) (lf 112711552966797)) (node (lf 101717107859607) (lf 7527172396562072010796) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726246480931749908) (lf 1157552656979132428) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1117028513516142774) (lf 115454224056328) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 47282624069655) (lf 8043681219631762702360) (lf 1126027458379579418) (lf 47282624069655)) (node (lf 12685058205) (lf 8855419035764380090414) (lf 12685058205) (lf 12685058205)) (node (lf 16711884953) (lf 1157516373765963798) (lf 16711884953) (lf 16711884953)) (node (lf 2105585) (lf 891789696731086860) (lf 2105585) (lf 2105585))) (node (node (lf 999887088878010510) (lf 8855274910680699322396) (lf 9224263857341322543172) (lf 999887088878010510)) (node (lf 113812943986823) (lf 8855364999165921312826) (lf 113812943986823) (lf 113812943986823)) (node (lf 1056849) (lf 115454224252961) (lf 1056849) (lf 1056849)) (node (lf 3440993) (lf 7305586271203111387150) (lf 3440993) (lf 3440993))) (node (node (lf 11068532865974057410572) (lf 918821193724297246) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 130305886871693) (lf 1117010363654537302) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957302051020) (lf 1126029660020228204) (lf 131957302051020) (lf 131957302051020)) (node (lf 131954482593904) (lf 134148203429908) (lf 131954482593904) (lf 131954482593904))))) (node (node (node (node (lf 1597587) (lf 7379481334988652527632) (lf 135247849472020) (lf 1597587)) (node (lf 104465417232550) (lf 9150368779262130241576) (lf 104465417232550) (lf 104465417232550)) (node (lf 122609439662223) (lf 88520215609352) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507057856689) (lf 1107962482066030600) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 113811198713999) (lf 756688308603781144) (lf 8707809041183276679190) (lf 113811198713999)) (node (lf 8120639529) (lf 6863008546213539004462) (lf 8120639529) (lf 8120639529)) (node (lf 65427317907479) (lf 1157533965415399438) (lf 65427317907479) (lf 65427317907479)) (node (lf 136905775456441) (lf 127550328553480) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 972878685320454294) (lf 1116976278794076184) (lf 7453376409769309945894) (lf 972878685320454294)) (node (lf 516157) (lf 8855419039062914973748) (lf 516157) (lf 516157)) (node (lf 999920078253867210) (lf 107762944606234) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3375389) (lf 891789696731136012) (lf 3375389) (lf 3375389))) (node (node (lf 30239724216359) (lf 1080949680932519964) (lf 9076861044835752968266) (lf 30239724216359)) (node (lf 119310502125765) (lf 8855365006862502707272) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257863) (lf 1044942876494856260) (lf 15638257863) (lf 15638257863)) (node (lf 3416479) (lf 945833992576712718) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1677860873) (lf 7822347307946563190800) (lf 1044950569250865172) (lf 1677860873)) (node (lf 16174686383) (lf 900812292772921384) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 111061479538696) (lf 1728595) (lf 1728595)) (node (lf 68177774944340) (lf 1744994312) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 26939175854089) (lf 783709906368053272) (lf 107756703334426) (lf 26939175854089)) (node (lf 34638576115739) (lf 837765196524503086) (lf 34638576115739) (lf 34638576115739)) (node (lf 135804653068439) (lf 8657256468) (lf 135804653068439) (lf 135804653068439)) (node (lf 138004951548090) (lf 1126008766681628680) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 85835946946058649289785356) (lf 711654511353249820) (lf 1126007667169984562) (lf 85835946946058649289785356)) (node (lf 1515697) (lf 7896134305132256542774) (lf 1515697) (lf 1515697)) (node (lf 14832853149) (lf 141303619682330) (lf 14832853149) (lf 14832853149)) (node (lf 3457325) (lf 1062926485121548300) (lf 3457325) (lf 3457325))) (node (node (lf 1035927981531660455) (lf 8043564129339985739806) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 129206509478091) (lf 954875279644983372) (lf 129206509478091) (lf 129206509478091)) (node (lf 136904835915977) (lf 1098987171535028294) (lf 136904835915977) (lf 136904835915977)) (node (lf 107212585271320) (lf 9224281842053018107918) (lf 107212585271320) (lf 107212585271320)))) (node (node (node (lf 24740957921293) (lf 7600761203478323494936) (lf 1098960780235325462) (lf 24740957921293)) (node (lf 11363716799950966136852) (lf 7600842279266732589100) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 8929206034056162730178) (lf 88520081440780) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 69826975031351) (lf 891795194289242120) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 46731190542357) (lf 819738703387082776) (lf 1098987168514752538) (lf 46731190542357)) (node (lf 4094124061) (lf 8855364992568851546158) (lf 4094124061) (lf 4094124061)) (node (lf 8120901705) (lf 127554154201108) (lf 8120901705) (lf 8120901705)) (node (lf 8523833463) (lf 639588116256112652) (lf 8523833463) (lf 8523833463))) (node (node (lf 34636696838159) (lf 7822230220953321111580) (lf 1062977062656868402) (lf 34636696838159)) (node (lf 112163609419970) (lf 7600959380553625829434) (lf 112163609419970) (lf 112163609419970)) (node (lf 14967070879) (lf 1157552658723962918) (lf 14967070879) (lf 14967070879)) (node (lf 3457353) (lf 78068681179150) (lf 3457353) (lf 3457353))) (node (node (lf 15637815465) (lf 7527109338470707314718) (lf 15637815465) (lf 15637815465)) (node (lf 59929625469003) (lf 981897976786665550) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727060930637) (lf 1157554860700041298) (lf 68727060930637) (lf 68727060930637)) (node (lf 981891933633462330) (lf 1062931982679457812) (lf 981891933633462330) (lf 981891933633462330)))) (node (node (node (lf 918828892453707914) (lf 8855148807692109463576) (lf 1044917583901769750) (lf 918828892453707914)) (node (lf 135802505322647) (lf 8855355984270085161004) (lf 135802505322647) (lf 135802505322647)) (node (lf 121510330785989) (lf 1157560353560641548) (lf 121510330785989) (lf 121510330785989)) (node (lf 1112522164304265398) (lf 135247849275400) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118209782210711) (lf 8043699234030272217112) (lf 1126034055449444378) (lf 118209782210711)) (node (lf 4228341807) (lf 1080959576402952238) (lf 4228341807) (lf 4228341807)) (node (lf 52232909905995) (lf 891801246972297238) (lf 52232909905995) (lf 52232909905995)) (node (lf 3482023) (lf 1062926485121302540) (lf 3482023) (lf 3482023))) (node (node (lf 1318945) (lf 7600959364060951412764) (lf 8560235113882099269700) (lf 1318945)) (node (lf 118211393151111) (lf 954865384040333370) (lf 118211393151111) (lf 118211393151111)) (node (lf 2105567) (lf 141302814277682) (lf 2105567) (lf 2105567)) (node (lf 3539297) (lf 9076473702282449567758) (lf 3539297) (lf 3539297))) (node (node (lf 12684992653) (lf 8855364983772758523934) (lf 12684992653) (lf 12684992653)) (node (lf 1062970472097464516) (lf 1117012562677792858) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 131957301805228) (lf 1157562559563251828) (lf 131957301805228) (lf 131957301805228)) (node (lf 5829855753602429288464) (lf 882796790993436692) (lf 5829855753602429288464) (lf 5829855753602429288464))))) (node (node (node (node (lf 565257) (lf 783705508455759888) (lf 1044942872669356052) (lf 565257)) (node (lf 104465350049934) (lf 8855256902879259574312) (lf 104465350049934) (lf 104465350049934)) (node (lf 122059683872910) (lf 88520752545800) (lf 122059683872910) (lf 122059683872910)) (node (lf 16577896691) (lf 78067070517256) (lf 16577896691) (lf 16577896691))) (node (node (lf 96217938911367) (lf 7600833261072361553944) (lf 9224434968838395494422) (lf 96217938911367)) (node (lf 12416639129) (lf 8043600166933097791534) (lf 12416639129) (lf 12416639129)) (node (lf 119311441748119) (lf 1157540562485264398) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854497302006923448) (lf 137447141163016) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 50031738724379) (lf 6346391615862070296604) (lf 9224263840848648126502) (lf 50031738724379)) (node (lf 466993) (lf 8043618185729653817398) (lf 466993) (lf 466993)) (node (lf 1810525) (lf 141300532297754) (lf 1810525) (lf 1810525)) (node (lf 3490077) (lf 1125976880844062732) (lf 3490077) (lf 3490077))) (node (node (lf 3624206375) (lf 6862945487022662680606) (lf 3624206375) (lf 3624206375)) (node (lf 1044953874296258756) (lf 9150548940839411433544) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15503777959) (lf 1098986072023400516) (lf 15503777959) (lf 15503777959)) (node (lf 3539325) (lf 1125977980355887118) (lf 3539325) (lf 3539325)))) (node (node (node (lf 4899282953) (lf 981863892060422160) (lf 1126015363751493652) (lf 4899282953)) (node (lf 11879653521) (lf 8855401018067335692328) (lf 11879653521) (lf 11879653521)) (node (lf 6040485971) (lf 127554154201096) (lf 6040485971) (lf 6040485971)) (node (lf 136905641320629) (lf 108856348934152) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 82209907429036952849072140) (lf 7600869289869380583448) (lf 127550328553498) (lf 82209907429036952849072140)) (node (lf 67623924949019) (lf 8855337970971087274030) (lf 67623924949019) (lf 67623924949019)) (node (lf 9076798002144061571222) (lf 10804936724) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1130536563082215610) (lf 1098989367538040840) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 85837127663781805736230924) (lf 8043537106642709839900) (lf 1098987168514752562) (lf 85837127663781805736230924)) (node (lf 2105521) (lf 8855392018564662329398) (lf 2105521) (lf 2105521)) (node (lf 1826911) (lf 141304022384666) (lf 1826911) (lf 1826911)) (node (lf 3359031) (lf 7305793435686459179020) (lf 3359031) (lf 3359031))) (node (node (lf 1384489) (lf 7822230222052832739358) (lf 1384489) (lf 1384489)) (node (lf 129206375243915) (lf 981896877275037772) (lf 129206375243915) (lf 129206375243915)) (node (lf 132506789159081) (lf 1157562556476244038) (lf 132506789159081) (lf 132506789159081)) (node (lf 878294296917508126) (lf 9224317870850037137422) (lf 878294296917508126) (lf 878294296917508126)))) (node (node (node (lf 95117487743115) (lf 6198817661073102192664) (lf 7231871356900223533078) (lf 95117487743115)) (node (lf 1499191) (lf 783720901618548780) (lf 1499191) (lf 1499191)) (node (lf 8929206034056095482002) (lf 141296639623180) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 69277219209270) (lf 1098960780235292680) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 46732801187861) (lf 7600896311467144855576) (lf 1044950569250865178) (lf 46732801187861)) (node (lf 8389107765) (lf 8043735274921919152174) (lf 8389107765) (lf 8389107765)) (node (lf 14564384969) (lf 141303619682324) (lf 14564384969) (lf 14564384969)) (node (lf 8523800639) (lf 7748272099076415275020) (lf 8523800639) (lf 8523800639))) (node (node (lf 86441664369572614550798358) (lf 7896026204447548293148) (lf 1108015258624950322) (lf 86441664369572614550798358)) (node (lf 47834058006599) (lf 9150485882748046737466) (lf 47834058006599) (lf 47834058006599)) (node (lf 778333) (lf 1157560355305472038) (lf 778333) (lf 778333)) (node (lf 3457357) (lf 945833992576466958) (lf 3457357) (lf 3457357))) (node (node (lf 3892690988) (lf 8855274911780210950174) (lf 3892690988) (lf 3892690988)) (node (lf 100344237589254090412032012) (lf 1080977168723214414) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68177238007884) (lf 1157554862176436328) (lf 68177238007884) (lf 68177238007884)) (node (lf 1080973874818842696) (lf 91262015455252) (lf 1080973874818842696) (lf 1080973874818842696)))) (node (node (node (lf 43432789811215) (lf 6420223625954293252120) (lf 1125982378402398230) (lf 43432789811215)) (node (lf 1107989974287310998) (lf 8855364991469339918380) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 134705007206597) (lf 141296773791758) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528440393785) (lf 891803990382395400) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 7896026205551489900690) (lf 8043708241229526974488) (lf 909818389160411174) (lf 7896026205551489900690)) (node (lf 4228309023) (lf 95665968349230) (lf 4228309023) (lf 4228309023)) (node (lf 67626072694859) (lf 1157552657650221078) (lf 67626072694859) (lf 67626072694859)) (node (lf 3375377) (lf 675616911664529420) (lf 3375377) (lf 3375377))) (node (node (lf 270353) (lf 8855355975473992138780) (lf 9224434994127162933316) (lf 270353)) (node (lf 8486466154191170060422) (lf 9150566947541339553850) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1810593) (lf 137449758998578) (lf 1810593) (lf 1810593)) (node (lf 3482023) (lf 1062927584632979470) (lf 3482023) (lf 3482023))) (node (node (lf 1433647) (lf 8855419026968287068190) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 1117024657439916144) (lf 1695823) (lf 1695823)) (node (lf 8523472943) (lf 639588113840177160) (lf 8523472943) (lf 8523472943)) (node (lf 7895891089861657165840) (lf 1044926379994693652) (lf 7895891089861657165840) (lf 7895891089861657165840))))) (node (node (node (node (lf 1170973287853948936) (lf 7527109330774125920272) (lf 945864778902454292) (lf 1170973287853948936)) (node (lf 3288702993) (lf 837761897989619752) (lf 3288702993) (lf 3288702993)) (node (lf 7583965263) (lf 91270269943816) (lf 7583965263) (lf 7583965263)) (node (lf 16577880275) (lf 891790796242665480) (lf 16577880275) (lf 16577880275))) (node (node (lf 6420178585566483398790) (lf 7379481339386699038744) (lf 882796790993436698) (lf 6420178585566483398790)) (node (lf 16711622837) (lf 819750798149206062) (lf 16711622837) (lf 16711622837)) (node (lf 122609976631495) (lf 1157554856136638478) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827377979451) (lf 1044942872669356040) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 49481915809819) (lf 7379409283991684235292) (lf 9003056034351061729318) (lf 49481915809819)) (node (lf 1564857) (lf 7896107283534492270646) (lf 1564857) (lf 1564857)) (node (lf 6241820749) (lf 115459526115354) (lf 6241820749) (lf 6241820749)) (node (lf 3522847) (lf 7748380185467472363532) (lf 3522847) (lf 3522847))) (node (node (lf 127005338443943) (lf 6862963501421172195358) (lf 127005338443943) (lf 127005338443943)) (node (lf 127557845983428) (lf 1080973870054113352) (lf 127557845983428) (lf 127557845983428)) (node (lf 66528037642281) (lf 1157562556342026308) (lf 66528037642281) (lf 66528037642281)) (node (lf 3539327) (lf 8560172033800502018062) (lf 3539327) (lf 3539327)))) (node (node (node (lf 40134926082057) (lf 1116971880881782800) (lf 1126035154961088532) (lf 40134926082057)) (node (lf 3624304691) (lf 9150666016837537234984) (lf 3624304691) (lf 3624304691)) (node (lf 118211795902611) (lf 134151224066056) (lf 118211795902611) (lf 118211795902611)) (node (lf 136355885498548) (lf 129749619998728) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 87970662170764) (lf 7379517368183718068248) (lf 891820483057057818) (lf 87970662170764)) (node (lf 137451705696443) (lf 7896125293534955274286) (lf 137451705696443) (lf 137451705696443)) (node (lf 1777753) (lf 141300398063636) (lf 1777753) (lf 1777753)) (node (lf 68727732019293) (lf 1062964968028782600) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 990895282853224588) (lf 774704906136551452) (lf 1044946171204288562) (lf 990895282853224588)) (node (lf 1630403) (lf 963870384271835190) (lf 1630403) (lf 1630403)) (node (lf 6376054863) (lf 882796795087323174) (lf 6376054863) (lf 6376054863)) (node (lf 3375425) (lf 8560181039900245147660) (lf 3375425) (lf 3375425))) (node (node (lf 10920724719606218145800) (lf 7379517371482252951582) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8043708269824413548682) (lf 1080976069211586636) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1080992019110232232) (lf 1157554860163170378) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 107213659013160) (lf 9224480000436622770190) (lf 107213659013160) (lf 107213659013160)))) (node (node (node (lf 112711552835723) (lf 6715326495137909162008) (lf 8560036930209727168534) (lf 112711552835723)) (node (lf 65424633258007) (lf 7600896322462261133356) (lf 65424633258007) (lf 65424633258007)) (node (lf 46734814781461) (lf 1157533965281181708) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775308983) (lf 3355656200) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 47830836387863) (lf 837753102030815256) (lf 1126015363751493658) (lf 47830836387863)) (node (lf 12685107381) (lf 954858786970566702) (lf 12685107381) (lf 12685107381)) (node (lf 16711885013) (lf 141304022384660) (lf 16711885013) (lf 16711885013)) (node (lf 1056893) (lf 76967558938636) (lf 1056893) (lf 1056893))) (node (node (lf 122606218043535) (lf 7527109337371195686940) (lf 7453376426261984362564) (lf 122606218043535)) (node (lf 5771952199) (lf 8855355991966666555450) (lf 5771952199) (lf 5771952199)) (node (lf 761937) (lf 108862456250418) (lf 761937) (lf 761937)) (node (lf 3391829) (lf 1125977980355641358) (lf 3391829) (lf 3391829))) (node (node (lf 1417261) (lf 7600959365160463040542) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 116556689277012) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873101) (lf 1126027460996972648) (lf 132507057873101) (lf 132507057873101)) (node (lf 963886881576763476) (lf 111055640674324) (lf 963886881576763476) (lf 963886881576763476)))) (node (node (node (lf 42884040736783) (lf 7379454317788934766616) (lf 8707754997987748134934) (lf 42884040736783)) (node (lf 1515577) (lf 981879285223211052) (lf 1515577) (lf 1515577)) (node (lf 1098999269854716100) (lf 141296773840910) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 66528306077753) (lf 1062940778772611080) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13745439023113) (lf 927825094578389016) (lf 1098969576328544294) (lf 13745439023113)) (node (lf 8523341855) (lf 8043618184630142189620) (lf 8523341855) (lf 8523341855)) (node (lf 121510733439179) (lf 1157560354231730198) (lf 121510733439179) (lf 121510733439179)) (node (lf 3490065) (lf 7305586270103599759372) (lf 3490065) (lf 3490065))) (node (node (lf 1319057) (lf 8855364982673246896156) (lf 9076707920249398837318) (lf 1319057)) (node (lf 40136939708425) (lf 1080966173472718906) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925351) (lf 891820487016497220) (lf 1925351) (lf 1925351)) (node (lf 3408249) (lf 7231871352502177021966) (lf 3408249) (lf 3408249))) (node (node (lf 385063) (lf 9150666011339979096094) (lf 385063) (lf 385063)) (node (lf 6375989323) (lf 10805583898) (lf 6375989323) (lf 6375989323)) (node (lf 8456355886) (lf 747674506507681800) (lf 8456355886) (lf 8456355886)) (node (lf 8043483056850111528976) (lf 1125991174495322132) (lf 8043483056850111528976) (lf 8043483056850111528976)))))) (node (node (node (node (node (lf 1597575) (lf 6420223621556246741008) (lf 127550328553492) (lf 1597575)) (node (lf 97318524477583) (lf 7600842277067709333544) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439695047) (lf 141304022384673) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584161841) (lf 945832893064773640) (lf 7584161841) (lf 7584161841))) (node (node (lf 113809185431687) (lf 8043537104443686584344) (lf 9076707893861119770646) (lf 113809185431687)) (node (lf 3825639449) (lf 6862999539014284247086) (lf 3825639449) (lf 3825639449)) (node (lf 65426781003847) (lf 882794047180668942) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775554777) (lf 108856349179912) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 101165808427158) (lf 981868290106933272) (lf 8560172046994641551398) (lf 101165808427158)) (node (lf 12819292319) (lf 927840487741177908) (lf 12819292319) (lf 12819292319)) (node (lf 138003676356811) (lf 10804936730) (lf 138003676356811) (lf 138003676356811)) (node (lf 3473689) (lf 9224047653772882788364) (lf 3473689) (lf 3473689))) (node (node (lf 1474728) (lf 9150566931048665137180) (lf 9224471024023693590598) (lf 1474728)) (node (lf 99135164195684672269221896) (lf 8855355999663247949896) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990851) (lf 945863684692525124) (lf 1990851) (lf 1990851)) (node (lf 3539321) (lf 882783596854001678) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13355901063) (lf 900799098767605776) (lf 1044946171204288532) (lf 13355901063)) (node (lf 11879702701) (lf 7896107275837910876200) (lf 11879702701) (lf 11879702701)) (node (lf 7583965257) (lf 141300398063624) (lf 7583965257) (lf 7583965257)) (node (lf 68727597867061) (lf 1107963581577674760) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7600842271574514024582) (lf 8043564126041450856472) (lf 1098969576328445978) (lf 7600842271574514024582)) (node (lf 4094124083) (lf 8043618181331607306286) (lf 4094124083) (lf 4094124083)) (node (lf 135804116164759) (lf 1157562552718147598) (lf 135804116164759) (lf 135804116164759)) (node (lf 69277487677498) (lf 909835981346619400) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 33537051025421) (lf 8043492070646436053020) (lf 1044942872669356082) (lf 33537051025421)) (node (lf 1548465) (lf 8855355989767643299894) (lf 1548465) (lf 1548465)) (node (lf 8389369885) (lf 129753177489434) (lf 8389369885) (lf 8389369885)) (node (lf 3522857) (lf 909804095509250060) (lf 3522857) (lf 3522857))) (node (node (lf 127005875364007) (lf 7379481342685233922078) (lf 127005875364007) (lf 127005875364007)) (node (lf 6040420427) (lf 8855365009061525962828) (lf 6040420427) (lf 6040420427)) (node (lf 61579698176040) (lf 1157552660871446598) (lf 61579698176040) (lf 61579698176040)) (node (lf 878294296514854936) (lf 7748542316153569624078) (lf 878294296514854936) (lf 878294296514854936)))) (node (node (node (lf 1155085) (lf 6715317487938654404632) (lf 945838390623027222) (lf 1155085)) (node (lf 64324987412501) (lf 92367433465896) (lf 64324987412501) (lf 64324987412501)) (node (lf 120410953375891) (lf 141304022384648) (lf 120410953375891) (lf 120410953375891)) (node (lf 69827109511255) (lf 747680004065902600) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14094090387) (lf 8043600154838469885976) (lf 945864778902454298) (lf 14094090387)) (node (lf 1548349) (lf 7822347324439237607470) (lf 1548349) (lf 1548349)) (node (lf 5973385289) (lf 115454224113684) (lf 5973385289) (lf 5973385289)) (node (lf 114852675792889672658288700) (lf 1126035154961088520) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 34636696870927) (lf 8855220867485170778140) (lf 1098993765584617522) (lf 34636696870927)) (node (lf 46184589230149) (lf 1116992771468492854) (lf 46184589230149) (lf 46184589230149)) (node (lf 8523603999) (lf 1157536166049300518) (lf 8523603999) (lf 8523603999)) (node (lf 3522881) (lf 675618010907705358) (lf 3522881) (lf 3522881))) (node (node (lf 15637749927) (lf 819742001921966110) (lf 15637749927) (lf 15637749927)) (node (lf 59928820162635) (lf 9150548944137946316878) (lf 59928820162635) (lf 59928820162635)) (node (lf 16846250187) (lf 1157562556744679498) (lf 16846250187) (lf 16846250187)) (node (lf 963877534855512118) (lf 891795194289242132) (lf 963877534855512118) (lf 963877534855512118)))) (node (node (node (lf 774704907479523466) (lf 7822131139562495524888) (lf 891795194289471510) (lf 774704907479523466)) (node (lf 135802102669479) (lf 7600977387255553949740) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400518164) (lf 1157554856002420748) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1117028513516011702) (lf 127550328356872) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 100615985488019) (lf 9150485864056349065240) (lf 1099008059235991578) (lf 100615985488019)) (node (lf 12684992669) (lf 981880384600621102) (lf 12684992669) (lf 12684992669)) (node (lf 1794139) (lf 88520752775190) (lf 1794139) (lf 1794139)) (node (lf 3391749) (lf 909804095509004300) (lf 3391749) (lf 3391749))) (node (node (lf 999903581619609750) (lf 9150422815860589019164) (lf 8560199085085080240196) (lf 999903581619609750)) (node (lf 127008023060679) (lf 927843786141843514) (lf 127008023060679) (lf 127008023060679)) (node (lf 106390194915959185433296928) (lf 115457378631730) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3473761) (lf 7453160223793056235534) (lf 3473761) (lf 3473761))) (node (node (lf 11879686285) (lf 918821193858514974) (lf 11879686285) (lf 11879686285)) (node (lf 130306960629957) (lf 117656200904790) (lf 130306960629957) (lf 130306960629957)) (node (lf 131957302050988) (lf 1157562559026380908) (lf 131957302050988) (lf 131957302050988)) (node (lf 136352529088632) (lf 135247849275412) (lf 136352529088632) (lf 136352529088632))))) (node (node (node (node (lf 106662426919046) (lf 7600842263873569800208) (lf 137447141163028) (lf 106662426919046)) (node (lf 96768768655502) (lf 783718702595293224) (lf 96768768655502) (lf 96768768655502)) (node (lf 122059683872966) (lf 141296773742600) (lf 122059683872966) (lf 122059683872966)) (node (lf 140753663525040) (lf 1125976880843948040) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 96217938911371) (lf 756688308737998872) (lf 9076843001849941131286) (lf 96217938911371)) (node (lf 8120639513) (lf 7600878309163263246382) (lf 8120639513) (lf 8120639513)) (node (lf 65426780905495) (lf 909815644944941070) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641238745) (lf 129749620244488) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 118759605141657) (lf 1116976278928293912) (lf 8560181054193896308774) (lf 118759605141657)) (node (lf 516153) (lf 981883683135504436) (lf 516153) (lf 516153)) (node (lf 1126021967399051474) (lf 107760797122586) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3391773) (lf 1044912086343434252) (lf 3391773) (lf 3391773))) (node (node (lf 29689901285415) (lf 85770363699228) (lf 9224471026222716846154) (lf 29689901285415)) (node (lf 128106595147973) (lf 9150512912042392404040) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 1157552660737228868) (lf 15638257831) (lf 15638257831)) (node (lf 3441021) (lf 1044913185855258638) (lf 3441021) (lf 3441021)))) (node (node (node (lf 2751602697) (lf 8855364976076177129488) (lf 1062964968028782612) (lf 2751602697)) (node (lf 11879686313) (lf 918826691416653864) (lf 11879686313) (lf 11879686313)) (node (lf 50033618231379) (lf 141300800765960) (lf 50033618231379) (lf 50033618231379)) (node (lf 68177774944308) (lf 91262015406088) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 44531361898505) (lf 783709906502271000) (lf 108856349179930) (lf 44531361898505)) (node (lf 8254906427) (lf 837765196658720814) (lf 8254906427) (lf 8254906427)) (node (lf 135804116066455) (lf 17247191060) (lf 135804116066455) (lf 135804116066455)) (node (lf 138004951417018) (lf 945866977925742600) (lf 138004951417018) (lf 138004951417018))) (node (node (lf 85837127537679366701088780) (lf 711654511487467548) (lf 909835981346619442) (lf 85837127537679366701088780)) (node (lf 1515681) (lf 8855364996966898057270) (lf 1515681) (lf 1515681)) (node (lf 14832804045) (lf 135250735710234) (lf 14832804045) (lf 14832804045)) (node (lf 3506477) (lf 1098955282677383180) (lf 3506477) (lf 3506477))) (node (node (lf 1035923583082487942) (lf 8855220868584682405918) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 113813212455051) (lf 8855401037858544992332) (lf 113813212455051) (lf 113813212455051)) (node (lf 128108608430249) (lf 1157559257941311558) (lf 128108608430249) (lf 128108608430249)) (node (lf 878288799225069596) (lf 8560235084195285319694) (lf 878288799225069596) (lf 878288799225069596)))) (node (node (node (lf 42333143965709) (lf 7822122132363240767512) (lf 1107967979624284182) (lf 42333143965709)) (node (lf 16443187381) (lf 8043564137036567134252) (lf 16443187381) (lf 16443187381)) (node (lf 8043744303020015894674) (lf 141296639574028) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 69277286588502) (lf 909809593067159560) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 3556974613) (lf 819738703521300504) (lf 1107994367903711258) (lf 3556974613)) (node (lf 8389107771) (lf 9150512897748741242926) (lf 8389107771) (lf 8389107771)) (node (lf 5973286937) (lf 141302814277652) (lf 5973286937) (lf 5973286937)) (node (lf 8523833439) (lf 7231763265011608305676) (lf 8523833439) (lf 8523833439))) (node (node (lf 52228882882575) (lf 8043591149838238384156) (lf 1108013059601662002) (lf 52228882882575)) (node (lf 116561655931074) (lf 7822320309438543102010) (lf 116561655931074) (lf 116561655931074)) (node (lf 14967038159) (lf 1157554857747251238) (lf 14967038159) (lf 14967038159)) (node (lf 3490121) (lf 882783596853755918) (lf 3490121) (lf 3490121))) (node (node (lf 15637881001) (lf 7822257243650597011486) (lf 15637881001) (lf 15637881001)) (node (lf 59928551710733) (lf 981897976920883278) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930605) (lf 1157559258746617938) (lf 68727060930605) (lf 68727060930605)) (node (lf 927851487487967304) (lf 1098960780235292692) (lf 927851487487967304) (lf 927851487487967304)))) (node (node (node (lf 918828892453732493) (lf 9150296712871999160344) (lf 1062931982679687190) (lf 918828892453732493)) (node (lf 135801968320663) (lf 918828890305691692) (lf 135801968320663) (lf 135801968320663)) (node (lf 134705007206611) (lf 1125988426924900364) (lf 134705007206611) (lf 134705007206611)) (node (lf 2039929) (lf 137447140966408) (lf 2039929) (lf 2039929))) (node (node (lf 118209782145159) (lf 918817895323631640) (lf 1126035154961088538) (lf 118209782145159)) (node (lf 4228341791) (lf 1080959576537169966) (lf 4228341791) (lf 4228341791)) (node (lf 52232909905947) (lf 1157533965952270358) (lf 52232909905947) (lf 52232909905947)) (node (lf 3514795) (lf 1098955282677137420) (lf 3514795) (lf 3514795))) (node (node (lf 270367) (lf 8043681221830785957916) (lf 9076843027138708570180) (lf 270367)) (node (lf 8486466157489772093634) (lf 963872583160873018) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1826977) (lf 141303082745906) (lf 1826977) (lf 1826977)) (node (lf 3408241) (lf 9224047654872394416142) (lf 3408241) (lf 3408241))) (node (node (lf 15906349229) (lf 927828393113272350) (lf 15906349229) (lf 15906349229)) (node (lf 990904631520952460) (lf 1117012562812010586) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523751503) (lf 1126035154961088545) (lf 8523751503) (lf 8523751503)) (node (lf 6198790635077291409424) (lf 891803990382395412) (lf 6198790635077291409424) (lf 6198790635077291409424))))) (node (node (node (node (lf 172045) (lf 7896026197850478526480) (lf 1107993268392067092) (lf 172045)) (node (lf 3288719405) (lf 9150404808059149271080) (lf 3288719405) (lf 3288719405)) (node (lf 122059683840142) (lf 141297310679048) (lf 122059683840142) (lf 122059683840142)) (node (lf 16846332147) (lf 747675606019325960) (lf 16846332147) (lf 16846332147))) (node (node (lf 113810124955783) (lf 6641611576436974796824) (lf 9076897045045469675542) (lf 113810124955783)) (node (lf 16711622839) (lf 8855256906177794457646) (lf 16711622839) (lf 16711622839)) (node (lf 135804250415303) (lf 1044923633766301710) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854496202495295672) (lf 891820483057057800) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 50031738740763) (lf 6641539521041959993372) (lf 8560235097389424853030) (lf 50031738740763)) (node (lf 1056825) (lf 8855274924974350483510) (lf 1056825) (lf 1056825)) (node (lf 6241869909) (lf 111061479538714) (lf 6241869909) (lf 6241869909)) (node (lf 3359007) (lf 747674507313201164) (lf 3359007) (lf 3359007))) (node (node (lf 3624255527) (lf 7379454321087469649950) (lf 3624255527) (lf 3624255527)) (node (lf 118760746303684) (lf 963880279876485192) (lf 118760746303684) (lf 118760746303684)) (node (lf 1108013067185733798) (lf 1157559257807093828) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3359103) (lf 7305793436785970806798) (lf 3359103) (lf 3359103)))) (node (node (node (lf 22541666230281) (lf 9150666003643397701648) (lf 1108013059601661972) (lf 22541666230281)) (node (lf 16174686377) (lf 9150548923247225389096) (lf 16174686377) (lf 16174686377)) (node (lf 6040502355) (lf 141302814277640) (lf 6040502355) (lf 6040502355)) (node (lf 134706483601589) (lf 111055640625160) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 82209907429036952849072136) (lf 7822230218754297856024) (lf 129749620244506) (lf 82209907429036952849072136)) (node (lf 8254873627) (lf 9150485876150976970798) (lf 8254873627) (lf 8254873627)) (node (lf 9076770979996205891734) (lf 8657453076) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727732084845) (lf 1107996566926999560) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 103364831715468) (lf 6862963500321660567580) (lf 1107994367903711282) (lf 103364831715468)) (node (lf 2105505) (lf 954863185017077814) (lf 2105505) (lf 2105505)) (node (lf 6376087639) (lf 141298384650278) (lf 6376087639) (lf 6376087639)) (node (lf 3506487) (lf 9224254819355742208012) (lf 3506487) (lf 3506487))) (node (node (lf 57727112241161) (lf 7896017198347805163550) (lf 57727112241161) (lf 57727112241161)) (node (lf 129207314800843) (lf 981896877409255500) (lf 129207314800843) (lf 129207314800843)) (node (lf 136904835670185) (lf 1157540566511796298) (lf 136904835670185) (lf 136904835670185)) (node (lf 878304192522305566) (lf 9076842997451894620174) (lf 878304192522305566) (lf 878304192522305566)))) (node (node (node (lf 112709673787531) (lf 6346391613663047041048) (lf 7305658333195195957270) (lf 112709673787531)) (node (lf 31339772796951) (lf 7822230229749414133804) (lf 31339772796951) (lf 31339772796951)) (node (lf 1744981) (lf 1157516373094875148) (lf 1744981) (lf 1744981)) (node (lf 136905775538391) (lf 1107967979624251400) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 5704687637) (lf 7822257240352062128152) (lf 1062964968028782618) (lf 5704687637)) (node (lf 4094009373) (lf 8855392014166615818286) (lf 4094009373) (lf 4094009373)) (node (lf 16711885015) (lf 135250735710228) (lf 16711885015) (lf 16711885015)) (node (lf 115457138711704186634616894) (lf 8559928838321111941132) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 86441664369572614550798350) (lf 8043600157037493141532) (lf 1126029657402867762) (lf 86441664369572614550798350)) (node (lf 47284235075655) (lf 900822188377571386) (lf 47284235075655) (lf 47284235075655)) (node (lf 778329) (lf 1157562554328760358) (lf 778329) (lf 778329)) (node (lf 3490125) (lf 1062927584632930318) (lf 3490125) (lf 3490125))) (node (node (lf 376876) (lf 9150422816960100646942) (lf 376876) (lf 376876)) (node (lf 100344827939109294114947084) (lf 1117005965742243918) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68177238007852) (lf 1157559260223012968) (lf 68177238007852) (lf 68177238007852)) (node (lf 109964250021960) (lf 3355656212) (lf 109964250021960) (lf 109964250021960)))) (node (node (node (lf 43433863553039) (lf 6641584554839210524696) (lf 7453367393773962166294) (lf 43433863553039)) (node (lf 1107986675685179542) (lf 927836089694666796) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9003002018649834406084) (lf 725162012908371982) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528440295513) (lf 909818389160312840) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 7896026202252887867526) (lf 8855364980474223640600) (lf 945847186716246054) (lf 7896026202252887867526)) (node (lf 8523341879) (lf 7896026217641687826484) (lf 8523341879) (lf 8523341879)) (node (lf 50033349713947) (lf 1157554856673509398) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408145) (lf 6124994649384040972300) (lf 3408145) (lf 3408145))) (node (node (lf 1319071) (lf 918820094212669468) (lf 8560199086184591867974) (lf 1319071)) (node (lf 8486466157489704943750) (lf 981886981670387770) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2105561) (lf 141304022384690) (lf 2105561) (lf 2105561)) (node (lf 3506545) (lf 1107963581577773070) (lf 3506545) (lf 3506545))) (node (node (lf 401455) (lf 9150566932148176764958) (lf 401455) (lf 401455)) (node (lf 5436465227) (lf 131949852065904) (lf 5436465227) (lf 5436465227)) (node (lf 8456634446) (lf 76967156219912) (lf 8456634446) (lf 8456634446)) (node (lf 684626316653428752) (lf 1062940778772611092) (lf 684626316653428752) (lf 684626316653428752))))) (node (node (node (node (lf 10134610055) (lf 8043618164838932889616) (lf 1044943972181000212) (lf 10134610055)) (node (lf 7583703085) (lf 837761898123837480) (lf 7583703085) (lf 7583703085)) (node (lf 5436465169) (lf 141298384551944) (lf 5436465169) (lf 5436465169)) (node (lf 16846315731) (lf 909805195020582920) (lf 16846315731) (lf 16846315731))) (node (node (lf 7600770206283894702214) (lf 7527055291976643887128) (lf 891803990382395418) (lf 7600770206283894702214)) (node (lf 12416524441) (lf 7379535394676855488558) (lf 12416524441) (lf 12416524441)) (node (lf 135804653068499) (lf 1098966829294845966) (lf 135804653068499) (lf 135804653068499)) (node (lf 68727731871803) (lf 1062957271447273480) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1286173) (lf 7526983236581629083676) (lf 9076861025044543668262) (lf 1286173)) (node (lf 1564849) (lf 8855337975369133785142) (lf 1564849) (lf 1564849)) (node (lf 8389369941) (lf 141301337702426) (lf 8389369941) (lf 8389369941)) (node (lf 3408169) (lf 8560036924712169029644) (lf 3408169) (lf 3408169))) (node (node (lf 100616656707719) (lf 7527046288075924013086) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663051) (lf 1080973870188331080) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 909835987185123398) (lf 62129453998121) (lf 62129453998121)) (node (lf 878285499884830736) (lf 8707745986390446866446) (lf 878285499884830736) (lf 878285499884830736)))) (node (node (node (lf 9597722763) (lf 79173293932560) (lf 747680004065935382) (lf 9597722763)) (node (lf 3892740147) (lf 1080956277868068904) (lf 3892740147) (lf 3892740147)) (node (lf 133605361361107) (lf 141303619682312) (lf 133605361361107) (lf 133605361361107)) (node (lf 1117027414004367540) (lf 134148203380744) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 792721505079378060) (lf 7527091320773662916632) (lf 1044942872669356058) (lf 792721505079378060)) (node (lf 137451705696443) (lf 8043699246124900122670) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973401685) (lf 108862456250388) (lf 5973401685) (lf 5973401685)) (node (lf 68727732019261) (lf 1126015363751493640) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1302559) (lf 774704906270769180) (lf 1098989367538040882) (lf 1302559)) (node (lf 1663171) (lf 981884782647132214) (lf 1663171) (lf 1663171)) (node (lf 8523604055) (lf 1157532867514368038) (lf 8523604055) (lf 8523604055)) (node (lf 3408193) (lf 8707754992490189996044) (lf 3408193) (lf 3408193))) (node (node (lf 89464347826477860678582280) (lf 7600878300367170224158) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8634004080183119200394) (lf 1117004866096398412) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1117020816129196200) (lf 1098989370558283850) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 900827139535339566) (lf 82465117093908) (lf 900827139535339566) (lf 900827139535339566)))) (node (node (node (lf 95118293082253) (lf 6862900447727854010392) (lf 8707610882799672016918) (lf 95118293082253)) (node (lf 65425170161687) (lf 8043618180232095678508) (lf 65425170161687) (lf 65425170161687)) (node (lf 64327135158293) (lf 1157536164304470028) (lf 64327135158293) (lf 64327135158293)) (node (lf 135805995245751) (lf 107756703137800) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 47832447000599) (lf 7600959361861928157208) (lf 1062977062656868378) (lf 47832447000599)) (node (lf 12685107373) (lf 8855401021365870575662) (lf 12685107373) (lf 12685107373)) (node (lf 14564368537) (lf 88520752578582) (lf 14564368537) (lf 14564368537)) (node (lf 1056889) (lf 747674506507747340) (lf 1056889) (lf 1056889))) (node (node (lf 122608365592727) (lf 7600896313666168111132) (lf 7748524331441874059332) (lf 122608365592727)) (node (lf 5772001351) (lf 918836586887086138) (lf 5772001351) (lf 5772001351)) (node (lf 1056861) (lf 141300532297778) (lf 1056861) (lf 1056861)) (node (lf 3424597) (lf 675618011176157198) (lf 3424597) (lf 3424597))) (node (node (lf 7315267629) (lf 8043681222930297585694) (lf 7315267629) (lf 7315267629)) (node (lf 112713566560397) (lf 9150666042126304673878) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873069) (lf 1157562558757945448) (lf 132507057873069) (lf 132507057873069)) (node (lf 117660831416406) (lf 115454224056340) (lf 117660831416406) (lf 117660831416406)))) (node (node (node (lf 96216999387275) (lf 7527028270378879615000) (lf 9224263832052555104278) (lf 96216999387275)) (node (lf 3825655861) (lf 9150666019036560490540) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 747686058359308302) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950812216) (lf 1098969576328445960) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 48929945346057) (lf 7896161310237346398232) (lf 1107976775717503014) (lf 48929945346057)) (node (lf 12819325111) (lf 9150422829054728552500) (lf 12819325111) (lf 12819325111)) (node (lf 138003542139091) (lf 1125988427595989014) (lf 138003542139091) (lf 138003542139091)) (node (lf 3522833) (lf 7748308127873434304524) (lf 3522833) (lf 3522833))) (node (node (lf 12148121769) (lf 927827293601644572) (lf 8707809067571555745862) (lf 12148121769)) (node (lf 57729259986953) (lf 1080966173606936634) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990887) (lf 1157533969039278148) (lf 1990887) (lf 1990887)) (node (lf 3424633) (lf 8560036925811680657422) (lf 3424633) (lf 3424633))) (node (node (lf 516143) (lf 1080950780444147742) (lf 516143) (lf 516143)) (node (lf 5302214671) (lf 141302814277665) (lf 5302214671) (lf 5302214671)) (node (lf 1974385) (lf 76969169485832) (lf 1974385) (lf 1974385)) (node (lf 702640715162943504) (lf 107756703334420) (lf 702640715162943504) (lf 702640715162943504)))))) (node (node (node (node (node (lf 1204363) (lf 774698309201002512) (lf 129749620244500) (lf 1204363)) (node (lf 105015105872015) (lf 7895990182247599030312) (lf 105015105872015) (lf 105015105872015)) (node (lf 113813078204559) (lf 88520081375240) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722695729) (lf 1044912086343319560) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 96217938927759) (lf 8855193843688383250456) (lf 9224281846451064619030) (lf 96217938927759)) (node (lf 8120639541) (lf 8855247898978539700270) (lf 8120639541) (lf 8120639541)) (node (lf 47834326425623) (lf 1157532865903755278) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775554745) (lf 111055640870920) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 118757994471574) (lf 9150666008041444212760) (lf 9076680881059448520742) (lf 118757994471574)) (node (lf 12819226783) (lf 8855392017465150701620) (lf 12819226783) (lf 12819226783)) (node (lf 138003407855819) (lf 17247387674) (lf 138003407855819) (lf 138003407855819)) (node (lf 3490073) (lf 747674506507796492) (lf 3490073) (lf 3490073))) (node (node (lf 1474732) (lf 981870488995971100) (lf 9224480031222948347974) (lf 1474732)) (node (lf 99135754527527676485877768) (lf 9150503904843137646664) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 133056612319426) (lf 945863682545041476) (lf 133056612319426) (lf 133056612319426)) (node (lf 3375485) (lf 891790796242960398) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13356032135) (lf 8043699229632225706000) (lf 1107996566926999572) (lf 13356032135)) (node (lf 11879702697) (lf 8855337967672552390696) (lf 11879702697) (lf 11879702697)) (node (lf 5436416017) (lf 108862456250376) (lf 5436416017) (lf 5436416017)) (node (lf 66528305913909) (lf 1125977980355592200) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1187857) (lf 8855220865286147522584) (lf 1107976775717404698) (lf 1187857)) (node (lf 8254890043) (lf 8855274920576303972398) (lf 8254890043) (lf 8254890043)) (node (lf 135804653068487) (lf 88520752545812) (lf 135804653068487) (lf 135804653068487)) (node (lf 138004481663163) (lf 945864778902454280) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 51129237069837) (lf 8855148809891132719132) (lf 1062957271447273522) (lf 51129237069837)) (node (lf 1548449) (lf 918834387863830582) (lf 1548449) (lf 1548449)) (node (lf 14832853205) (lf 141303082745882) (lf 14832853205) (lf 14832853205)) (node (lf 3391789) (lf 945832893065084940) (lf 3391789) (lf 3391789))) (node (node (lf 127005338427527) (lf 7600842271570151194654) (lf 127005338427527) (lf 127005338427527)) (node (lf 6040436811) (lf 927853681746493516) (lf 6040436811) (lf 6040436811)) (node (lf 65977744687144) (lf 1062958374515998790) (lf 65977744687144) (lf 65977744687144)) (node (lf 900827138058944536) (lf 8560199055398266290190) (lf 900827138058944536) (lf 900827138058944536)))) (node (node (node (lf 1946296333) (lf 6862891440528599253016) (lf 1044917583901573142) (lf 1946296333)) (node (lf 11363464596172608782356) (lf 6862972516317008347180) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 133605092909203) (lf 725157614727577612) (lf 133605092909203) (lf 133605092909203)) (node (lf 69827109511223) (lf 82466727706632) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1946361877) (lf 8855256894083166552088) (lf 1044943972181000218) (lf 1946361877)) (node (lf 4094124085) (lf 7896134300734210031662) (lf 4094124085) (lf 4094124085)) (node (lf 8120901717) (lf 115459526115348) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672121417788) (lf 639588114242846732) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 52228882915343) (lf 783712105525526556) (lf 1108000964973576242) (lf 52228882915343)) (node (lf 117111747322053) (lf 1116992771602710582) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070935) (lf 1157540564095877158) (lf 14967070935) (lf 14967070935)) (node (lf 3547567) (lf 78067070566414) (lf 3547567) (lf 3547567))) (node (node (lf 128104984289447) (lf 819742002056183838) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928551710789) (lf 963883578277150798) (lf 59928551710789) (lf 59928551710789)) (node (lf 137454793089226) (lf 1044950573076250706) (lf 137454793089226) (lf 137454793089226)) (node (lf 107214598537270) (lf 909809593067159572) (lf 107214598537270) (lf 107214598537270)))) (node (node (node (lf 918820095555379338) (lf 7895918115857467949080) (lf 909809593067388950) (lf 918820095555379338)) (node (lf 105015642742935) (lf 7896125292435443646508) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311307530437) (lf 1098966829160628236) (lf 119311307530437) (lf 119311307530437)) (node (lf 9150697582724241866934) (lf 129749620047880) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 118208171532435) (lf 900803496679899160) (lf 1108015258624950298) (lf 118208171532435)) (node (lf 1564735) (lf 981880384734838830) (lf 1564735) (lf 1564735)) (node (lf 51133398278219) (lf 141297310908438) (lf 51133398278219) (lf 51133398278219)) (node (lf 3416479) (lf 945832893064839180) (lf 3416479) (lf 3416479))) (node (node (lf 999903581619609742) (lf 837755300919853084) (lf 9076707919149887209540) (lf 999903581619609742)) (node (lf 118210990497927) (lf 927843786276061242) (lf 118210990497927) (lf 118210990497927)) (node (lf 1827037) (lf 141301337702450) (lf 1827037) (lf 1827037)) (node (lf 3490145) (lf 7748308128972945932302) (lf 3490145) (lf 3490145))) (node (node (lf 15906250925) (lf 7822347315643144585246) (lf 15906250925) (lf 15906250925)) (node (lf 121509793800333) (lf 1080983765658763354) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080994218401956012) (lf 1108019659557224564) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 13087260796) (lf 137447140966420) (lf 13087260796) (lf 13087260796))))) (node (node (node (node (lf 106505) (lf 7822203192758487072784) (lf 891820483057057812) (lf 106505)) (node (lf 104465417232526) (lf 7379508369780556333096) (lf 104465417232526) (lf 104465417232526)) (node (lf 999912930287337614) (lf 10804690952) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140753663492272) (lf 78066667864072) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 113810124955787) (lf 6420241640352802766872) (lf 9003074039953478221846) (lf 113810124955787)) (node (lf 12416639157) (lf 7822239238048180518958) (lf 12416639157) (lf 12416639157)) (node (lf 119311441748167) (lf 1157536164438687758) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302812360920) (lf 134148203626504) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 32437673631771) (lf 83571340443672) (lf 8707755006783841157158) (lf 32437673631771)) (node (lf 516145) (lf 1080962875072053300) (lf 516145) (lf 516145)) (node (lf 1126021967399051466) (lf 108856349040666) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3440925) (lf 1062926485121351692) (lf 3440925) (lf 3440925))) (node (node (lf 29689901285415) (lf 6641584558137745408030) (lf 9003074072938827055186) (lf 29689901285415)) (node (lf 128107668906183) (lf 927851482857455688) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781959) (lf 1062957275004371012) (lf 16577781959) (lf 16577781959)) (node (lf 3473789) (lf 1062927584633176078) (lf 3473789) (lf 3473789)))) (node (node (node (lf 4899086345) (lf 954842294296150032) (lf 1098993765584617492) (lf 4899086345)) (node (lf 11879686289) (lf 8855364989270316662824) (lf 11879686289) (lf 11879686289)) (node (lf 49483795300435) (lf 115459526115336) (lf 49483795300435) (lf 49483795300435)) (node (lf 65978550091828) (lf 3355607048) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 44531361882121) (lf 6715425574329711493144) (lf 111055640870938) (lf 44531361882121)) (node (lf 3959840795) (lf 7600959373956556062766) (lf 3959840795) (lf 3959840795)) (node (lf 9076798002144061571270) (lf 91270269943828) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 138004414546106) (lf 1044946171204288520) (lf 138004414546106) (lf 138004414546106))) (node (node (lf 85837127663781805736280084) (lf 6862945485923151052828) (lf 945864778902454322) (lf 85837127663781805736280084)) (node (lf 2105529) (lf 9150512902146787754038) (lf 2105529) (lf 2105529)) (node (lf 14832803997) (lf 141303753916442) (lf 14832803997) (lf 14832803997)) (node (lf 3391797) (lf 1107962482066341900) (lf 3391797) (lf 3391797))) (node (node (lf 1035927981128999046) (lf 6715425577628246376478) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 129207314784459) (lf 963882478765523020) (lf 129207314784459) (lf 129207314784459)) (node (lf 136905372803273) (lf 1107994370789785670) (lf 136905372803273) (lf 136905372803273)) (node (lf 900827138327379996) (lf 8707809036785230168078) (lf 900827138327379996) (lf 900827138327379996)))) (node (node (node (lf 42334217707533) (lf 7895909108658213191704) (lf 1125982378402201622) (lf 42334217707533)) (node (lf 16443220149) (lf 8855220876281263800364) (lf 16443220149) (lf 16443220149)) (node (lf 8929188018558074372242) (lf 1157507577001721868) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69277286588470) (lf 1044917583901540360) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 46732801155093) (lf 7379535382582227583000) (lf 1126008766681628698) (lf 46732801155093)) (node (lf 4094074925) (lf 927837189072076846) (lf 4094074925) (lf 4094074925)) (node (lf 8120901657) (lf 141303082745876) (lf 8120901657) (lf 8120901657)) (node (lf 8523833407) (lf 7305550241306580729868) (lf 8523833407) (lf 8523833407))) (node (node (lf 52231030431767) (lf 810733703289798684) (lf 1126027458379579442) (lf 52231030431767)) (node (lf 116561924366530) (lf 8043681238323460374586) (lf 116561924366530) (lf 116561924366530)) (node (lf 14967038111) (lf 1098969576328445985) (lf 14967038111) (lf 14967038111)) (node (lf 3539273) (lf 891790796242714638) (lf 3539273) (lf 3539273))) (node (node (lf 1044936280432255142) (lf 7896044219945569435678) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 44535388872717) (lf 9150666037728258162766) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722466349) (lf 1157560358258262098) (lf 62129722466349) (lf 62129722466349)) (node (lf 954873085252239432) (lf 1107967979624251412) (lf 954873085252239432) (lf 954873085252239432)))) (node (node (node (lf 1171471) (lf 711652312329994264) (lf 1098960780235522070) (lf 1171471)) (node (lf 855785096552431766) (lf 918828890439909420) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 134704470319301) (lf 1157562552583929868) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440393833) (lf 91262820859912) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6715326495144419672198) (lf 7822347312344609701912) (lf 882796790993535014) (lf 6715326495144419672198)) (node (lf 8523341883) (lf 1116988373421981742) (lf 8523341883) (lf 8523341883)) (node (lf 67626341195851) (lf 909815645481811990) (lf 67626341195851) (lf 67626341195851)) (node (lf 3547567) (lf 1107962482066096140) (lf 3547567) (lf 3547567))) (node (node (lf 270365) (lf 7822338307344378200092) (lf 9224416979728653418564) (lf 270365)) (node (lf 7896134315035445444742) (lf 963872583295090746) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1810649) (lf 141303619682354) (lf 1810649) (lf 1810649)) (node (lf 3441009) (lf 891790796242763790) (lf 3441009) (lf 3441009))) (node (node (lf 15906218125) (lf 8043735266125826129950) (lf 15906218125) (lf 15906218125)) (node (lf 1062970472097464460) (lf 119855224160346) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8523751471) (lf 1126035157578367094) (lf 8523751471) (lf 8523751471)) (node (lf 6420151563962208682000) (lf 909818389160312852) (lf 6420151563962208682000) (lf 6420151563962208682000))))) (node (node (node (node (lf 565261) (lf 819734305474789392) (lf 1126007667169984532) (lf 565261)) (node (lf 3288719377) (lf 819747499614322728) (lf 3288719377) (lf 3288719377)) (node (lf 5436465229) (lf 10804740104) (lf 5436465229) (lf 5436465229)) (node (lf 16443662547) (lf 78068681129992) (lf 16443662547) (lf 16443662547))) (node (node (lf 113811198697607) (lf 6715398552731947221016) (lf 9224470997635414523926) (lf 113811198697607)) (node (lf 12416622761) (lf 9150404811357684154414) (lf 12416622761) (lf 12416622761)) (node (lf 119311441649815) (lf 1157552657113350158) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056315) (lf 909834881834975240) (lf 2056315) (lf 2056315))) (node (node (lf 31887850700827) (lf 6715326497336932417564) (lf 9076743931454231822374) (lf 31887850700827)) (node (lf 96718788214909369626001440) (lf 837769594571014198) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369947) (lf 141300800765978) (lf 8389369947) (lf 8389369947)) (node (lf 3473695) (lf 7231871351402665394188) (lf 3473695) (lf 3473695))) (node (node (lf 100617059377319) (lf 8043537107742221467678) (lf 100617059377319) (lf 100617059377319)) (node (lf 127556839325892) (lf 981894678251782216) (lf 127556839325892) (lf 127556839325892)) (node (lf 1908841) (lf 1107993271278157892) (lf 1908841) (lf 1908841)) (node (lf 3383707) (lf 7453367389375915655182) (lf 3383707) (lf 3383707)))) (node (node (node (lf 40133852274697) (lf 1080943083862753296) (lf 1126027458379579412) (lf 40133852274697)) (node (lf 16174686353) (lf 981877086065737768) (lf 16174686353) (lf 16174686353)) (node (lf 120410953392339) (lf 129753177489416) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641074869) (lf 115454224007176) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 82209907429036952849055752) (lf 7896017195049270280216) (lf 135247849472026) (lf 82209907429036952849055752)) (node (lf 94905178124558541550665754) (lf 900815591442022446) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076798002144061472918) (lf 17247387668) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727732084829) (lf 1126010965704917000) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 120958896832669) (lf 7527046286976412385308) (lf 1126008766681628722) (lf 120958896832669)) (node (lf 9445588753034933305504) (lf 8855401025763917086774) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604059) (lf 882796790993436705) (lf 8523604059) (lf 8523604059)) (node (lf 3359035) (lf 7453376395475658784780) (lf 3359035) (lf 3359035))) (node (node (lf 57727649128457) (lf 8043591150937750011934) (lf 57727649128457) (lf 57727649128457)) (node (lf 120410416439435) (lf 9150666036628746534988) (lf 120410416439435) (lf 120410416439435)) (node (lf 1117024664621465800) (lf 1044946175029739594) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 963877533244899358) (lf 9224416950041839468558) (lf 963877533244899358) (lf 963877533244899358)))) (node (node (node (lf 95118293049483) (lf 6420178589958019465240) (lf 7453232285785140805654) (lf 95118293049483)) (node (lf 30239992635415) (lf 819749698637578284) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972369477) (lf 882794047046451212) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775538359) (lf 1125982378402168840) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1237015) (lf 7896044216647034552344) (lf 1098993765584617498) (lf 1237015)) (node (lf 8389107757) (lf 9150539919346505515054) (lf 8389107757) (lf 8389107757)) (node (lf 14564384921) (lf 141303753916436) (lf 14564384921) (lf 14564384921)) (node (lf 2105473) (lf 9076437672385918910476) (lf 2105473) (lf 2105473))) (node (node (lf 86441664369572614550765582) (lf 819740902544556060) (lf 1108019656671526962) (lf 86441664369572614550765582)) (node (lf 47284235075655) (lf 900822188511789114) (lf 47284235075655) (lf 47284235075655)) (node (lf 778321) (lf 141300398063666) (lf 778321) (lf 778321)) (node (lf 3359055) (lf 1098956382188765198) (lf 3359055) (lf 3359055))) (node (node (lf 475180) (lf 837756400431480862) (lf 475180) (lf 475180)) (node (lf 100344827939109294114897932) (lf 113258154393678) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 61579966644268) (lf 1108013062487457896) (lf 61579966644268) (lf 61579966644268)) (node (lf 963882483530252364) (lf 107756703137812) (lf 963882483530252364) (lf 963882483530252364)))) (node (node (node (lf 43433863667727) (lf 6715371531134182948888) (lf 7453376400973216923670) (lf 43433863667727)) (node (lf 9076653869361651826838) (lf 8855419034664868462636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990910679573217476) (lf 1157507577135939598) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 66528440295481) (lf 945847186716147720) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 7896026205551489900678) (lf 9150512885654113337368) (lf 1044926379994791974) (lf 7896026205551489900678)) (node (lf 4228243487) (lf 819754096684089396) (lf 4228243487) (lf 4228243487)) (node (lf 67626072694811) (lf 1157559254720086038) (lf 67626072694811) (lf 67626072694811)) (node (lf 3440913) (lf 675616913275142156) (lf 3440913) (lf 3440913))) (node (node (lf 1319069) (lf 918820094346887196) (lf 8707773038774536716358) (lf 1319069)) (node (lf 1646665) (lf 981886981804605498) (lf 1646665) (lf 1646665)) (node (lf 1777825) (lf 891820483057057825) (lf 1777825) (lf 1777825)) (node (lf 3539313) (lf 1125977980355690510) (lf 3539313) (lf 3539313))) (node (node (lf 3288719399) (lf 981871588507598878) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 136347898577016) (lf 5302214727) (lf 5302214727)) (node (lf 8456634414) (lf 675616911396012040) (lf 8456634414) (lf 8456634414)) (node (lf 5829873768000938803216) (lf 1098969576328445972) (lf 5829873768000938803216) (lf 5829873768000938803216))))) (node (node (node (node (lf 11208351879) (lf 837748703850086416) (lf 1062958370958917652) (lf 11208351879)) (node (lf 3288670225) (lf 7527172394363048755240) (lf 3288670225) (lf 3288670225)) (node (lf 5436448841) (lf 10804936712) (lf 5436448841) (lf 5436448841)) (node (lf 1126035163149394130) (lf 945833992576417800) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 7600842263877932630150) (lf 7600842268271616311320) (lf 945847186716147738) (lf 7600842263877932630150)) (node (lf 16711622825) (lf 7527109347266800336942) (lf 16711622825) (lf 16711622825)) (node (lf 122609976631447) (lf 1157559254183215118) (lf 122609976631447) (lf 122609976631447)) (node (lf 69827243499579) (lf 1098986069003108360) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 15944730714125) (lf 7600770212876601507868) (lf 891820483057057842) (lf 15944730714125)) (node (lf 1564833) (lf 9150485880549023481910) (lf 1564833) (lf 1564833)) (node (lf 6241820701) (lf 127550328414234) (lf 6241820701) (lf 6241820701)) (node (lf 3424553) (lf 9076545758776975998988) (lf 3424553) (lf 3424553))) (node (node (lf 127005875314855) (lf 8043555122140730982430) (lf 127005875314855) (lf 127005875314855)) (node (lf 50033081294923) (lf 1117002667207360584) (lf 50033081294923) (lf 50033081294923)) (node (lf 66527500509225) (lf 1157536168196784198) (lf 66527500509225) (lf 66527500509225)) (node (lf 878294295977984016) (lf 9076680867865308987406) (lf 878294295977984016) (lf 878294295977984016)))) (node (node (node (lf 13624254603) (lf 5829873772398985314328) (lf 82466727739414) (lf 13624254603)) (node (lf 3892756531) (lf 1080956278002286632) (lf 3892756531) (lf 3892756531)) (node (lf 120410819158163) (lf 135250735710216) (lf 120410819158163) (lf 120410819158163)) (node (lf 134706416484532) (lf 135247849226248) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 96767761850510) (lf 7600878297068635340824) (lf 1107993268392067098) (lf 96767761850510)) (node (lf 137451705696443) (lf 8855355985369596788782) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973401673) (lf 141300532297748) (lf 5973401673) (lf 5973401673)) (node (lf 68727329366109) (lf 1126027458379579400) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 17044242358287) (lf 6862972507520915324956) (lf 1107996566926999602) (lf 17044242358287)) (node (lf 1728707) (lf 981884782781349942) (lf 1728707) (lf 1728707)) (node (lf 6376054815) (lf 891803994342080550) (lf 6376054815) (lf 6376054815)) (node (lf 3440961) (lf 8560199054298754662412) (lf 3440961) (lf 3440961))) (node (node (lf 10920940896786848227336) (lf 7896026205547059920926) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 8634058123378647646346) (lf 1117004866230616140) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1117024664621220008) (lf 1157559258209747018) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 963877534318641198) (lf 747680004065902612) (lf 963877534318641198) (lf 963877534318641198)))) (node (node (node (lf 112710479126669) (lf 7379409281792660979736) (lf 9076545764274534137878) (lf 112710479126669)) (node (lf 65424633159703) (lf 837764097012875308) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135043605) (lf 945844441829752844) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805189939383) (lf 108856348983304) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 47832447049751) (lf 7822320290746845429784) (lf 1099005860212703258) (lf 47832447049751)) (node (lf 12685107357) (lf 9150548926545760272430) (lf 12685107357) (lf 12685107357)) (node (lf 16711885001) (lf 141297310711830) (lf 16711885001) (lf 16711885001)) (node (lf 1056881) (lf 76969169551372) (lf 1056881) (lf 1056881))) (node (node (lf 122608365592719) (lf 7822257242551085383708) (lf 8560181070686570725444) (lf 122608365592719)) (node (lf 118211393167559) (lf 918836587021303866) (lf 118211393167559) (lf 118211393167559)) (node (lf 1056857) (lf 111061479538738) (lf 1056857) (lf 1056857)) (node (lf 3375457) (lf 6124994650483552600078) (lf 3375457) (lf 3375457))) (node (node (lf 7315365933) (lf 8043699237328807100446) (lf 7315365933) (lf 7315365933)) (node (lf 130306960629963) (lf 1080981566635507798) (lf 130306960629963) (lf 130306960629963)) (node (lf 130307900154029) (lf 1157559260491448428) (lf 130307900154029) (lf 130307900154029)) (node (lf 117660831432790) (lf 127550328356884) (lf 117660831432790) (lf 117660831432790)))) (node (node (node (lf 113809185431691) (lf 7600815246673852039192) (lf 8560199059796312801302) (lf 113809185431691)) (node (lf 3825655849) (lf 1080958477025542188) (lf 3825655849) (lf 3825655849)) (node (lf 65426915254355) (lf 1157516373229092878) (lf 65426915254355) (lf 65426915254355)) (node (lf 113643749955258445145505848) (lf 1107976775717404680) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 84628054252200188107210772) (lf 8043744270026546003992) (lf 1125991174495420454) (lf 84628054252200188107210772)) (node (lf 12819325103) (lf 7527172400960118521908) (lf 12819325103) (lf 12819325103)) (node (lf 138003542139083) (lf 1157562553255018518) (lf 138003542139083) (lf 138003542139083)) (node (lf 3375385) (lf 8559964867118130970636) (lf 3375385) (lf 3375385))) (node (node (lf 12081004712) (lf 8043735265026314502172) (lf 9003056051943247773766) (lf 12081004712)) (node (lf 57730333745221) (lf 1116994970491748410) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892547) (lf 909834887673495620) (lf 1892547) (lf 1892547)) (node (lf 3449251) (lf 9002758783581515202574) (lf 3449251) (lf 3449251))) (node (node (lf 385039) (lf 86869875327006) (lf 385039) (lf 385039)) (node (lf 6375989319) (lf 141303082745889) (lf 6375989319) (lf 6375989319)) (node (lf 7584194665) (lf 882782497342062600) (lf 7584194665) (lf 7584194665)) (node (lf 6862900443329807499280) (lf 108856349179924) (lf 6862900443329807499280) (lf 6862900443329807499280)))))))
set_option maxRecDepth 524288 in
private def p36191 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc7c082885310be0314215817d10b20b4491988650a3e04cc38786e90eba118c314886ea46713641a392391fd548c60bc92150aea0cda4c8d23d1322214a912c5b50c711cc6099824b0e1e1dfc3984cb18c32161a2c2c32d0a230a7465a424980de05d4912816081c304fc06b802b005a02ac0b9806f0022003c070827b06360c8c91b82b911a20b2c4c78853052e0a4442c855d10b503861249203027e035c017802b005a02ac0b980a700de0044009800f19620c6418f8105244a214c42f8511030e094430986150c2e0382288c585023a05f442c923110ba044c91988692486019c01f8511069e4912288c4d9087a149c288861508f1490e2c2805b001a06740cc8308a4630b4417382fd10b621bc13e920ca44b4894089923a9963035c91b923d10a632c44c8ccaf045a07ac918498f859609ec14c829d0526263c4c8855d84720ba42ae8246a48316342c3522185c208b419b4cafa46e32bc16e92208493480c09f80d7005e00ac01680ab00de0044009800f0492490418d8323246e0ae44689233038605fc14c8852a4830474053806d027e035c0b9806f247a32c418c831d064249041658113246648ec429885f038a061c1289243248b0abc7fe52438c420fa41a3861110ca21ac28f86df02661c4c37687910d8a21ba920c0d7247a04fc912923f90ba0bfc0ff921a996348f491b8cb1059648cc42a8853038a0704918832910de149409987110dd61cac0f185c90b9a1844435523d82f20412658d23719620c9c082885d05b6061a91dc31f00de058c18385690a96154490a88a500ea23ca91cc1c5073548de0ba8160a4530d1c1cd52278b82161a912c31f00de058c18083070ad2154490a889991a601d444c4caf857232bc0b0922190ba485c4e44249a40604fc06b802f005600b4037801103d6092418d832d0572058446892330386214c65ac99511d7138408348d193260a7442e424983ca07ac09f80d7005600b4037824902fa489c914810510a6058c180854b10f2044c4424249802248840f281eb2406047409f80d7005602ac0b980a700de004c00788d105460b2c089923105ce0c7c1908105246646d40338001001223ac29181330e1a1c3c37386e90e7a1cc4157900d1ffa32d41a7834b062e1364912885904fa0924143885b0c4221b41348690a44b0c7c0b18305060e152c0d8857b0d6523ae430922511d548d61fc8358a4670abc7f45231855e32cc65b833691a307ac01580ab02e601bc008800f19620b9c18f8105245a234442e886110b20bf429182d110b621c4099827d0db248be38983170dda1d0a468c31f02c60c042a5855111a223641cf88d2a45b0f0c915c3fd074532c615c8caf02c2041442e4caf82ea05e442e4a2b995e32c419b488b9116485c5155229a44e058419b88530aea4852913c17502f2214a912c54b02c5488608e813f014e00440099221244e00fc03383dd244a3ff2913d001244b0abc08d5223855e43ba910c1132439487e17e82b8a43b076c0eb521b934a485c42b40e1a07640cc24480e0a433164c2c3521782f21384085521582f2042a909c3390b0d4846014800ca41f003c0088ede86db0cec1b6520d8db6149418b81330e7a482e3c5870ca4130c5c3b887730e81481e36d86df0ba948160fc81d4a40700b4900c1f90321157639787310dce1ba439e870f062e157409951ff8dc62f5c2f78bd0a3fb294456051fb8ae215ac19a83210a1a030c0b251f98dc62bcc57685cb158547de1998321041547d619a833300c202f28e3c61b238d47ce0fc81d8a3b71b8c37091daa3e3128c01280f8a3df1b8c37091ed8b6e47ae1bb8358a3d30df462051e78dc61b842ce859f1681476e2ce859f17b94736061800ca36712141ae51a786520c848d391b305721aba8e1c479166946ce8e191cd09ca469c0c483330642359c10591cb03121b8419783210c3235c413881fb23b646cc21a51d78dc6475a8f2c33d07ba0d3a8f1c32f06520942596c5f30bde2cb28f0c47d0869477e312823ca3a718a421951c3a39a474c30a8619238634748ea8dcea3bb0e342db51c3a38634ac6f491d5855e46ea8e1d1d503120c84197827109ca1b8411d91c30865476e37081fb15362a5c3228434a3b30abc11f51d787b6178a8eac2591bd21394219845d19ad474e8d391caa3a30ae435551cf840206528e6d1a70c3a472e8d286aaa3930fdc6d851c78dc20cbc19086610cc6129413751c5887e00328e1c6270c522d128e0c6e30dc215d42c583950b7d46fe1288184a37b095c67d51bb84b208fa8dcc245047946de01e809ea36b0f0c1d251b38c9246c63258af0a35f19245ea4a43807a290a8d4c3f7074d294637191a914a1290e010800c94771b8c3708a43147617bc50551a78b0217042e291a50d5a469c2b8856b0a1613940c483210666082c2c185810af646bc0fd83a703121b8c197832107e60ff41fb8c9b1b5200848d683751bc2128c67a827704be2a542f68a9aa35f469c272818906420ccc10583a503f646a40ea51ad8dc2128433051ab8ad6030c01284a306ea03e4209808f001946a637185cf0ba22baa8d3cd1703f607641578d6094a329442e58a4ea34b0ca419082b8a347007400651a1807a00328cfc1e1079a29a28cec5830b02466e2518452a333173c2e88be6a32f0fdc1ae519583f607628c9c1fb1a8d) (ReplayFast.packedGroup 6 0x4400788a71db605f4032806d007e0f0c7ed818d111f0fcc1d1418d81c200440098fd7001e3b6c05388a702fa01b41f48fe100ca00fc7ed9221063a0c842c28163005e00ac01680ab111e07cc7ea818d1fa607143078fdf07fa17fc47a418d84ae0632447c17d1956035c4c8888f11320b5417e922f1fa9229e910831d06420c7c2c280e101ae01bc0088013001e3f5c76d8339030e076c0f79243114e0d3c8f283e700b649b42b49210914f48fc45352738bfe17e2453c06f002203840098fd709b2035c18e9211001e3b6c01f802b00de10447f08321063a0e347ef861103fe17fc453524381c200442c29221063a003c76d818700263f5c19c80d7005601bc939834f23ca0f9c02d9243242149ce0078011015600ac2c2922101c2061c0ed8cab09b248dc91fc1f303a948ee06f88bea46f0c8418e82e702e6264490182d102561c34373873d062e09f4143923f24fe16d43498269039d48862c2816301c200bc01580a70022003c91b923b07e632a46568edb24420194036803f07860e8c7ed526da4f615e244bc85b00e2225a91dd23701ae01bc6548cad244248ec19b82db041e226291dc22703823f4c0fc923aa4873f6c19c856909a60e2c39d8fd924da3f7244cc88f1132074491dd21b00e6227a91bcca9195a3b6c0c3822d13b707ac19b473b889a113c30e850e8e7305f403247378e6e01d403989a48e6f276c0388aae8a230ce41a6416381ae01bc0b1831b246d0ade36a873b062d058e15b9273063205d40b18567026d058e0ba80d700de058a15bd2730a2205d407080d7005602ac0378011001e0adc2a88162856f0c1c182830105ce035c0b992431132264436c82cb247604ac917869f0e260adc376873884ab212447488cf11761b64165812b0e161c3437886e70e6e1cf418b8255056e1a6c47352818c26198a93fc8f700ea22a2930d26111d149f60ba8162a4f70e2c207527986760d8c0065277871a105293ac39906c206c40e7527381ae01bc91b527186760e62334c5c70b0d1996332857d0cd149be12b8ff8a4db121c1fc88f0a45f05cc9218991247e04ac17a8255245d49ae2da8caf07321a4c31992698b1e19aa449c6190cc1223e44780751125499e36c86dd12194996158823ea4c71bbc3b552618db2494292fc19704dd494645d88b10472233a288c17501ae01bc288831b02d215a408352478dd21df23aac12d0a6b1594386878b0ec114460ba8104885b14542164161a45e04aa070c0d7005e00ac01680ab02e601bc008813f01c2058418d92370a22214c14b8291053e216442d886d0dba08e408b45138a2614ac297886910ca10b629a842c84730ba411c44618332082212ec6dd04961cbc373873d0ef60c5c12e867c82c3038409f802f005600b405580ad0026003c2c28161107e214c42f8177248e0c6418e832108c204dc297853110ca2184437817d10aa0b5c28d925110d616cc30885c90ea9496e0bb853108c7018c09c4461a48e0c6409f802b001e004c00880ad01c216140b0883f02ee216409b85130a5614bc298886910ca2184437925b0db618a408b869d0d8a1e343c786e90dd61d743a9846309ea0f4a216c4bd085a1594230925d8ec21e2c3ad47678dda1d9c2b2525985fe496442e525b827e03841638116a4b30b9c181885b10e2495e36c8238a48f04fc015800f002602b4055802d01c216140b0883f02ee214c92382e3026e14c40be886110de215492ac2d72499494628d85cf0ea91ca637086e310de21b4435851d05ae188c26385cd08ca078c3ae877f0e51491e007801302e602b4055802d005604fc070858502c2214c41f8859248e4944929c2e5030d49460bb8137066e14c4116886110de2154169924ca49f12ec26984df09b2219c4368865050e189c28e8248a49b14842e8875583c60f5c39687690ea91cee39d924b8f2e1e52924c3a90a15491e00886d70dc221c4437886d05a61894143824b0e5e1b9c39e831705de045a922c6d70dc221c4437886d05f2263e16982870abb18944c74161805603842c280d700de05d40b08163060e0c642b38551026e2642123c6470c96240211cc2c704fa08e418b855d048d490e456807511f548fe44b8075117d484619c800d242248f60e78027073148460e28339071a4842901c89500ea22ca4c8c84300ea212a4c7c24b062e1576397878b0e79092636e84650eb61b9c3b0877b0aca122c33e40e1827e035c015802d015605cc0378011001e038434b824904f60c6c1919237131e214c14b829110b2216c2ae82bf11a1263e191831b053a263c15f89928493038434b813f01ae00ac12485851322480a91cc4df0d25264691c818705b6264291cc2dd1321480e15a82c110b9264615a885c81c3480c09f80d7005e00ac016806f0022003c0708991063648dc288885303863b72288c32d01ae1442919c5c10bd1264601580d70492003c008802d005e0384901899124663b7c09f80d7055e48fa919c31f020b035c0824991827e01bc4c84caf8b6a1a524c8c0d70b0a214c4c88187189a3b7c6258edd03820cdc16d82af10b9264676f82af195d161606b923c81c3480c09f80d7005e00ac01680ab02e601bc0088013001e03844c8827b06360c8c91b858510a60a5c148885910b6157415c88d08abb0b442ae4991814e0474003806700ca05cc03782491322)) (q (ReplayFast.packedGroup 6 0xbc0b1812b020a038406b82b7058a22cc039814d029605cc03782e7195a091a289c4c710ad091e11382e302ee0cdc17f83030c66091c45688fb11a622fc47b86470aba23bc26389db141e23ca123c2e302ee089c19b82ff060618cc9338513058e157439c88c31202240c46b88fd11fe131c12389da8e73037c460842d118918ce2da8caf0c6e18cc3498621115a190c47c88fb11a623bc36d879485cf053403880d702e601bc39c88ad1146157445084bd05ce1b5c37088ab1152215e311851d0e53159492e846485cf0b1c452842d0db622aa162c17300de1ca4459889d10b60b9c43188ad10ce0b144368649111a215c43342e790d6227442d822705c605dc19b82e705fe21c442e8541117a232443686470aba219426389db10d2283e2958c5893b71b6428a869f1173159445c86d491931b642da8caf0c6e1a4c31088650c8621bc3cac2cd0d3614743ca48bd90e21b64433855d10ca10b443488958a56225245cd24b0ebd18ce11385b5195e18cc34981cf033619aa394c17300de1ce439488b38ade225617188608e5322b4433889510da1b742ae8865085a21a4163872902fa21522aec2e302ee157244ac6e1195e18dc163886510d221bc36d842c911b199466b485790da1b741718177058e21a421688650abb14bc09b42c782ee28a2162c6e124d50ade0098011015a02ac015802f02c604ac082817300de0b1c0a5814d00e6215c15b84bb0aea134c26f84d9141e144c44e822702ee1574461890111fa09f436e86270472097446b82c51119157606f88c911821b741438627085a0924462851b13b622f2289c8f1113a48ea15bc2271166144c2ae88ad113a05dc15b88c312021b7411c88d705be0bfc19b86651206191c66b42b781be232444a82b7119a19943228cd6856f05dc19b82ff119a22e432282b7118a28a62959236912b0a1c36e82c5062e232c39e86250dce1cbc125455d8b6a49c444a4513844e227445f827d1452144c47b86dd0aba23e2514c2ff11f6495c46948b3916622b4507c8b701be22bc44ec3031451225611386e10b6a32bc28988410d260e64309830324d1215e038817701ae05cc0378739112a215c25d85690ade15d426984df09b2228c45488a10dba0a1c313842d0492229428d889d075249b41f68063030d215e038814b02e6215c45486dd050e22ac2aec2d30ab90ade14386dd056d22b62a6835f0829215e038814d029605dc03786e10b6a32bc349839b0c42190c91088a5115a1b6442b88aa858f004c00880ad015600ac0178163025604140b9806f10b20b1c0f9822724b228a442d8a0f0a2621b2507c12b02c600ac05581730022283c03d4a29844e065c1084a0f8dba05dc11c885d05be0cdc435c6e310e217b4435451382ee1b849298336858f216406b817300de1ce490d82c7249e21ba163c859248a1e8c0bb884110ce144c507886d0dba0b1a507c5b5195e0e6c34986210c86488443888690db214dc17c886f10af0b4c28b86990f2b1b5436287950f2e1e1a289c7a31082219c42c885b10ae21b436e823910ba144c4cac2df10c305dc09b48578b6a0e641b19275045a061a424d25b10c10b1e16385130af10b1e14386dd0a66152443488710c8a0be4424885710ba0ade163869f056d215e0bb82df05fa0cda424c2350bde21aa420c1770a9a0d7c2bc83950a5e1d56298834e820b05dc08241618e76142a095c16301c200bc015802d015605cc008800f025609ec420875510f6265449882990542052c507816114511d5613d8297053a0a7c458885f10921d54472484182560cac18d8163005600b4037884110ae214c038820f10e532ae197832b0dba1b7c444888711d716bc3074857865a210e06b88ea908304ac195831b04f6058c070802b015601bc008800f052e0a4414e829f1082070c104484182e6225c420807105e220fc42c816110d9210642b8843112a22a43aac14b02c30b4436e8160825b01d403988568257058c07080d7005e00ac01680ad02e60044007812b025a21ec4ca8931242a053425d84dd09c6288c514851f0dba1d52096c12b02c6038406b802b005a05cc03780110026003c90b8853108201c40a5814d00e621cc096887e911b0bfc19b48798c2a161a096c0d7195232b47eb8cab030a060c910822505c2221419b851905fe0c0c096888d10f221dc385869f01be1bc4441879509a615341af84b70c861b52941c22503e149fe1a38394a4a308240cb9250a4f71394930c3fd074d490e2728455086548de2a48578a45f136423c47398e72229a910c3390a9209549368579075213641a74c598a8e15e262bcc5718b20cda908c61904e5480e1a3852d07d91846371861093b715244c8c3a908251ce603a8073243516160ed81d484ab149c294834e831b15241d4840e825716140b180e1005e00ac0558173014e0044007818d000e04ac42f807111361ce4113818704aa23d617f830324c104ae0c6800701c2029c008800f02561ce639c8eda914f218c038889e825748840c680070b0a038401580ab014e0044009800f030e076c7eb8edb1956019c1e183dd1fb648fc44782e702e62644901923705a204ac26f870d24fe1b9c14388998e7a0c5a12acca9195a276c76d418d8b0a058c070802f005602ac0b98011001e4884173818d10be01c444d82ff060609520c6c0e1014e) (ReplayFast.packedGroup 6 0x21d41f8804500c2018c40b895702e6088c29282d9058a1bd4373870d026204cc39c82e691071b845a38575066a0cbc420488180b6003243fc6e1168e2cd45a486230dc62d0c43e85cd14ae30d461e86410c7215f40be85b8858b0114030881702e60b1243ec1f7187121de310847a90eb07dc3718b4316920d1c59485cb18710b9e0fb86e1168e1b8c5a18b490dae15d42b88335065211ec09b862112ae1a0442d811f0efa17342e586e914ae2ca437b83f100c2205c11182c5885202da0fbc2e70dc22d1c37185750ae2178c0fb82c5098e132c59a8b21068e11da439c4f91b6921b611184290c1121ae16986c8858b07dc37182e70bc617942b88335065221ac162846388c6255a162c2c50b921b845a38b490dae15d419a832f10b62106146884090d71b845a38b490aea15c431086232385216e16c85250d021b2442bc77b10ab1e2c3c448538dc22d1c39cc4cf059e23320fbc85303ee285c3708b4705160b1436b8575066a0cbc39c8681099e2102429c6e1168e2d2419783290c4218941288af690870b7c40b80351083043446642df866a0ccc16f47398dc62d0c11082e70bc6179416285c90dae0cd4199877d0dd21dbc3048429102e0b7e03080c083ef1b8c17385e50dc207dc30b884083ef0b7c37182e70bca07dc395c17d15ed07de3708b471642132c3718b43084a0b142e48b490dae0ccc1908625050e375434085b70b1a1df46a886e90ede18240fb820b15350b7e37182e70bca1b845a38b490f920ca419082df0e5616b42c3861d02fa2bdc312842d0e711cae17386e30bca0b7c16286e1168e2d246ea86250e562bda16fc61710850b1617386e1168e1b8c5a1859b142e0b7c162861710861792162c2df0dc62d0c3708b470b322c842cd8a170b2e0b9c5a487c90aea0ccc19785e502fa2bdc31281cf0732164c2c382c50c3a10b458c484980de083a395c6e302fa179216fc6e316861b845a3859916420b9c39585e50bc621241f4834716921b845a38b350c460b7a424c6e316861b845a3859b142e05f442447098dde1c22424c6e1168e2d2457b86251b9a15d42b884751b2a2cd43d1c45b19a51cae37182e70bca1e8c39548438dc221060be863a8e5715d42b884770dc22d1c3718b430b361cac50b47a38dc60b9c2f185e516861b845a385991642166c50b83470e5705f432042e7865e0ca4173872b0c4209423caccd70cde3332395c7a30b8215ec2e486e316862d2436b8575008a07bc52b85eb0f2a087416b81e307d21c9c39586e70dd61db43c786c90ab618243d2c59707351e8e17385c10b8616042bd85c90dc22d1c3718b4316921b5c2b88335065204ec4ab852505b21b243c486e70eda0b7c31c8795240617ac594817d0842285c110859b0c110b9e2c086e1168e2d2457b863b0c4a0b9c16f479586420ca415d8b190dc22d1c3718b43164216dc2cc87559ad60ac46ee473985762c62319c1130abb1a7469945139662150c4e3442d9bd60dd61588d6e85cf01142e486e1168e1b8c5a18b490dae15d42b881ef14ae17ac10e82d703c60fa4395847b0dd62cd43c786230a3a1b2216fccd3002a31a2167c575066a0cbc08642c98ae20cd4194813a858f0ca419091a705790b161948321056f187415d427b83f6353212ec3f71b6509263318de0848f0ccc19080270042082211cc257032905fe25180e082c70094070412b8b621a52082c105059a0b2449d4105926a0b5c4b340e186760dd2056c56b082902ae190856b02cd00b6017802b005a02ac056817300de00440098163025605dc070827b065e041411c885310f601cc43f8cab04ba220416284bb0ad215bc26984df1106222406f842d10ee221414788750c4e092428d887d075249b41f6806302fd08e6037824704710976297832310c1091e195831b041d08e6148810500de04b444b88a7047201c406f889b115a228a11cc105025a229c1488897053e0a5c197832304f605cc42f885910da1b7411c88d1048e2194263862704ba0b3c42a82b709a6219c124851b10910ade3d18841058e219c2168868848f14bc4ca410582ee035c14e8293048e041450880df144a135c0834247853a05dc06b8cb4820b05dc42140e18256058c06b802f005600b405580ad02e601bc0088013001e0384082885310f601c40a5814d00e621cc43f8247056e1b5c370888b11120b7c289888085bf1b8c4438c4d19760d1c0c1887d03de172c66742b7856e0b7c45982c485bf0b8c0bb852f09b215e42a6888301be21dc1818337044a060a123c0d710ea091c36b86e11116263c444424790ea21ec15b824711020b1425d856909a6137c4418889085a0a1c31388850492146c4c8887c858b22043d282c7058a22142168882848f21ec26c8246856f1b7415b8888858b05dc2a6835f0af21d541ca42b78dbe221c11588ea848f05dc29785790a9a220c06f88770606494c19b822502fd0386095816301c200bc01580ab015a05cc037801100260414123885f00e2052c0a680731136237415b8cad11660b8c1138177066e0bfc18188e9119e22ec06f88e10a9a0b14472864705be237c26389db058e238a16fc1770a5e15e2162c7a7058a0d347eb42c585c618dc12842b7844e05dc45888f5056e0cdc36b86e111ce263c47242b791ea089c16f88e70db64942123c00f0026004405680ab0056))) (q (q (ReplayFast.packedGroup 6 0x2f041948571066a04ec4bb82d90a4a05bc2ba832f110620a442486e3177610a41108bc10dae0ccc19081bf0e3a1c7c37386e90f121bdc39f86c9016a0c5c0378203042247e2441c3350666030243ec87d16021e045e086e317760cd4199817d14de03043a5882890ff1b8c370858d038a16e243ec8530f021b845df8bc10dc60cbc19082410c4a21f46ef863b1ada15f430985b91bc2071443bc8771a9921f65e087810dc62eec19983290b9a07c4537487784e221d612c805c90a7318c00a8ccc8fb3185c6e487d9199a18d41a78bab08b636323c0c6e1177e1b8c5dd8329064217ac3c085e30af617040be85b9145a0aec2cd875516bd212601a88168f031b8c3708bbf17822c0442186250bc617042e187811bd5210e37186e10c7616042f148418e1a1e2c38047718dd61dc240bc10d11d91f260f785ea8f031a5c5e085710ad60ca419082bf0a1e2d7c34e8bb48e9704740ed85cd009601b46324739985230941bc8c348e571a041c487810a271dcc3a5446383de1792173c0cf0196253a043c08715e50b1600f800c829f0ccc19781ce80bb1b8c37086d70aea15c45a48b43168e0b9c590842509961664231851300ba295c10e85cd0c121dbc3748749029e07de1628388829f053c02282cf119a0b9c5908335066600dc0608816829f1b8c5a182e7164210943708b470b322d2402e8a570b9a1b5c10e86090eda1b9c39382d703c501763718b430dc22d1c1738b210b3207dc5a4805d0c4a2bdc0a78b290b96374c37186e10e550b161a0847a829f1b845a382cf119a0a340b882e71642132c3718b43084a1ce43e4806300c2255c40b8223058a1bdc37c86e90dd61c0c3a08765029e04023e4c7390dc22d1c5a4805d0c4a2bdc16788cd051a1b8c5a182e716421664265842503ee15c41f8834102fa0e2450b874f04421c960df86ef0e4901763708b47059e233414685130dc62d0c1738b210b32132c21281f716921b5c2b88ddf0d02172c3c08b290dd61d2c39c838900ba0d041f84739859e23341738b21006e0b7c40b45138dc62d0c3708b4705ce2c842cc84cb084a2d2436b8575066a0cbc310851314ae08742e686090ede1ba43be88410d01144e28986e10dc60b9c2db857d0c761cae0be85be80bb01143718b430dc22d1c1738b210b32132c21286d7051a1a043be86e90e5605c437b895700ba205c11180b68e5701143718b430dc22d1c1738b210b32132c5a486d710b621d42e5881700c22ca2289c6e316862d240fb86e1168e0b9c59085991ba6172c59485cd14ae18842658575066a0cbc289804500c2018c40b8957108221d2289c6e316861b845a382e7164216645a481f71ba6173452b8333065207c2231c2e70f920d345a486e1168e2cd431186e316860b9c590859903ee15c42318b2907e2011439c85130e56377a39cc57103ee2d243718b4305ce2c842318b2907e201143708b470b32374c395c5cd14ae0184031881712ae21f414582870e56285a289c6e30dc218e42be85b688c7172c1a18d9085cf07dc3708b470dc62d0c5a487c908c62ca42e582e7166a188c6ef834f1b2218e430b8dcb08b6333a173c5750a260e642cb82e706821b8c5a18463165210845a485cb0a421b845a386d70e7201141eb87510ea61b9c375876d0f1e1824188821d04421b2452b8a170c4a1caa289c2e7068207dc3718b431692118c59485cb17fe108429086e1168e1b5c199832f06420e344218dd30b36285c0e7859303621ce402283d710a61d4437386f50ec215942898817044621240594513866a0ccc05f808b010e144a39cc46316520cd419980c10e72205a173c2e70aea0e5442186e316862d242318b290b9607dc2b88335065e333c0868477119a03ec67a80c3094603d2421c6e316862d242318b290b9607dc2b5833506660cbc1948321004200941b38169246233d459d89c701b62332231c6e30dc215d42318843068e0e6c8e085b890871b8c5a18463142e0b9c5a48575066a0cbc43b85cd1086295a43bcb490dc22d1c59a86230dc62d0c2318a170b3607dc6e988831bbd118e0fb85750ae20cd4197832908c621dc2cb839b068e2cd4667810d119a032c09b895690ef118c0fb88771bbe374c43f888385ce07dc37085750ad618e430986171bc2372c0098d91071a36a42578485167521fe0fb846305ce0d1c0098d9090ef1b845a38b490aea15c43108623166a0d1c23d446383ee1b8c5a18b490aea15c42e6888314ae0b7c40b846307e20e6c02280630b2e255c43e8b3510a621dc43acb4905b214943718b430852088c0b986e1168e1b5c19a887490fb2d2416c85250dc62d0c214822302e61b845a386d7066a188c26388758d021dec3be86e70dd21c3437b8763026202cc2b2814700de02ac4e344638dc62d0c5a485cd14ae220c3708b470dae15d42b88335065e0ca41a08347166a188c263851d10ea165c340877b0dce1d6c232810d119a032c231487596920d1c59a86e1168e188c3718b430b9a295c0be86410bfe3752173c1f70dc22d1c3718b43169215d417385970b36285c61c839b0b9a172c52b8b2902fa0d1c57b86410c4a30f239cc6e316862d242e581f718ca01341648956829f035c5a486d70ad60cd4190852505b2159418b814f02ca271a173c1f70dc22d1c3718b43169215c443e85cd0b96295c594888310fe) (ReplayFast.packedGroup 6 0x30a4371856b082a10045e940978dc61b8400e801f029e30544ca85890b6d024e397824b0dc620dc16789090ae20cd4194871d0b2e02b4037801d003e025c5e9841d0aae2bb404989fd0162086c53f817d161e032409b898a81631b843718bf3059e242414684cf02e2011436b832f064202cc37b83ff0dd20bcc05845578dc21b8c5f982cf12120a342678171008a1b5c1978321042e02cc37b83ff0dd20bc4058c77d00ba19fc3218276812f02b4037872f0e3a165c37182cf121220dc4bb824b0dc22fcc14684cf02e201145fa86d70aea025404b89fd15da0bdc10b83ff016602c42ab842301f6052c0ab927f0e2a2f6437886230ef21a021ffc6e10dc62fcc14684cf02e22fd436b86f70df21ba4375877d0e821a0418b862505ae2c3c0be8a7e815b1b8c1678909106e1cbc4bb8575072a255c056872f0dc620dc3708bf3059e24242678171008a2fd436b8bd308c22bb403a8217191602cc1ff83f70df2323c37583dd0eca052c4f2c5210ac91186199832108c125de00180010dc61b842b5833506660cbc19080250042009c0b481cf13fa162c4bb85b717c249e406d8bd300e631da397c6e3106e000c00082cf121205c40228a3f006a087c444872f0dd21bdc05b80b1083a01bc5e9927912ad1cbe10f80350dc21b8c5f9828d099e05c436b85750e061c7c3be810101ae1cbc1cc8597037a19fc0c4864313291cbe00180010dc615ac19a832124f200845e98c0d02d201cc4fe424b8dc620dc125872f08461074213814b17a62e74000800324f215d42b5839507ba1032125c6e3059e242410d8a7f04963042397c6e3106e00043708bf3059e242414684cf008a271c125822100c9092e3718035147e00dc5ce871d0b2e1b845f9828d099e2fd436b89e502fa2c3c312872f049527963718bf505a605f458749c782e2040c05b87030efe1bda4cac6e30aea15ac1978321096e09dc4c8cbe101ba01724c7c4f917d125de371833506660dac1b38bd3017e2e7441b803700e630324abc6e306660cd405f88370aea15ac20e842708462f4c5ce814b081e0f741ca494f8dc62fd416c852502de1b5c2b8856b05e6253c098870b0e261bc437687150f22054c36285390d2e143c5f4494f8dc60ca4190810f12070ae45be49018f2e1cca47fc335065e15d408445358dc62fd436b85710ad60cd447f804500b6016401e8055007e29fc4c580ab106e0fac16b852513fa109c29a8be90a1e17042f2453582de044429c8535026123fe3718571066a0ccc19483ed076201041d68be9017a04e40558bd3106e262c4fe8073022231ea47ec78311f31da438342198432182247bc8ef11e60de447ac1fb1a9523ce0fd8d4091df07ec69e42c580820b12454c59d115123b66d283f71b7123ae1798316911b1894143886b0ab21a02099c2d9026521ae312886a8e73223439c8d7d06fa3632424cd6f1aa20cbc1908cf704de2122474c6e30dc218e42c085e48fb3166c3ec48e78dc61b842db857b0bc9239646e875e91c71594470c7030efe1d8a46fc6eb0df123763cb871491af040c420813291a70acc11f48d18dc2184c33088c988fa10c2459c6e11165231667a8d6d065e0c841398de11187096c02e48c18dc2163c33148bd8dc20cbc190826f04e2184c2c788b3895a1982446c7390702223244ecda91b9612146f048858dc6221444e8bf49163160431c48779ada3784197832110ed22b60608836915736641e38dc2915300e461a48a58dc22fdc3718bf50aea0e6c5d08599006e30d2451c64917c122863708bf70c922f9244ec5cf1505225e57985f117ad22163718884911b0dec6d2488b851a216a444c6e30dc216fc5f98909147e2e742cf803b1869221e6b891bd1aa522162e585d114fd21f63248cfa8e5f1a04397878b0ef5214e011800c9093095c02e48178dde1bf23ecc0351869052e0a58183029628b43708bbf0dc62eec199832f06421f6443f85bf0b720ddc2c58589041609c4561805d0316354c6a085f106ab19241aa47d9902e214c3708bbf0dc62eec0a58a2d0b360ca419087d910fa21242bd91d090fb35ac19483211bba0aec1588b5e90931b845df86e31776052c516859b0b0a07cc4244853a3c6205a424c1ff03f6325c6a5801f035920a635582a303ad205e0a581848f031b842ba85710c76190430b847682971b845df8bc1065e0ca40a586210c4a09445804731803a02fa101c335066601b4035803d017d052e10180450dc22efc5e08575066a0ccc197814b105202fc01e822112ee01ac29282d902fa2c0414387310192205a398c16f0e61088619a8571065204da0a5c2030ae20cd419480a7029605f409b806c829715d419a832f1602205c2b883350652052c064813712ed052e3708bbf099e0a1c5e082d30dc62eec214822302e6080c02286d70ad60cd4190824b0e5e1b9c37a87010e7a02cc07f831700de035c0a5816913c9080e3c086e1177e1b8c5dd85750ae20cd419783290406166c516822102fa2c0409d8977021a23b406485ff199d1c762ba8333065e48f2145c027039d08863718bbb110620a43c08bc10ae20cd41948a6f0b9a31940258220840715c419a8329040621f4110c13b12ed080e429887f0f022f042ba833506660cbc51682030182043441488ed006a307461c91a70d6a3112101c8530dc22efc516828b10fe)) (q (ReplayFast.packedGroup 6 0x18843708bf30c4a2c3c3828133009a052c2ae8bd90aea155c91447058dc615745ec8333066a020406088370ea22fd429285750ae20cbc382810d08f624241a0834702960134211873d07ad1cbe37183ff0dce15745ec8333066a020406088370f121c345fa82d90a4a1b5c2ba832f0d921724397810d1212032458787050aae0e6c1a3814b009a1cf64428c0902fa00d451f47058dc60cd41978575021a24240648b0f066602040608837173a2224382873382fa012c53f472f8dc60ccc19a8081018220dc5fa852502de15c4099804d02960fc41a38721973a1b8c19983350102030441b8575065e04346088037121115763718333066a020406088370f121d6c3868bf505b214940b786e117e61b5c2b88623098e1b242e4855d02661194026834107e2052a2aec6e30aea0cd419780cb0ab91c163718333066a020406088370aea0cbc60480370abb0434484455790fe1b8c19983350102030441b83ff0dce1d443868bf505b214940b785710ad6155c1a0834702960134211813118aa0f4c8d3839d18de143c4c7455790fe1b8c19983350102030441b83ff0dce1e245fa85250dc22fcc36b85750ae20e542c585b90aae012c0268a7f029605f41f88b0f0b9221aa2abc5750ae20cd41978c4f004a043423b847b0186128c45e80f487ff1b8c5fa82d902de02043708bf30dae15d42b8833506661c043bd83ff161e0b3c48484cf051a040407f80cb01822f6441b8035006e28fc5ce817d14fe012c2ae839b0aae11ea2aec21b06820d1c0a584232499155e31085970d010ffe37086e317e61c0405882cf121102c6143816f099e032407f40818dc62fd43708bf3008a0b3c4848171099e0a340408b0f016208841ff40b18dc62fd43708bf301022c3c31280b113fa0b3c484828d099e011436b832f0642035c06c805d04e6190c33e877b0dce1c3429a8221131514d60b88525019204ca10ac1110ab9024e3ca8cd28103024c37186e1042a02042c685b881030cbc19482510102024c37182150a6a15d41cc8593035a06bc3978a3f016227f43708bf3059e242414684cf02e22fd436b832f064218842ab82730c86184c330867d0c720d7c3be834717a61ba40a58543082e1d8c4f245578126164c0c480810dc21b8c5f982cf12120a3426781710fc6035c2ab8837006a087c08081bb0e0a1dcc3904557866a0ccc05f8557234203a4070472f842a14d42ba839a8e4f05c446b4535859e2222179c4a104e5085637180b113fa024c04082cf121201142b88335065e0ca4128887f02fa188453f821505e6017406c85350df21cbc39380ef000e04dc4c5806b07ba253a397c6e125011c9e37086e317e615d42b58cfb0966228a37cc6e108de185c31c45358dc602c44fe82cf1212017406c809301021b845f985750ad615f42c985910c7211bc2578be101ee21f2179c6e301260ca4190819715da074448142158dc62fd453f82d7016227f404980810dc22fcc1678909051a133c0b880450fc61b5c2ba832f06420e6c5ce87390b260dc41b982f3032e2bb417b8215062e1cf439f86e70dd21c9c3be81e30cfa2214321814b04e614d4074800c85e71b8c5fa82d7016227f404980810dc22fcc1678909051a133c0b886d700ba06c406c82f30aae20dc10d8037062e040439f86eb8efe1c0a2abc3350666022c05f40b1836e020437187e3065e0c84058855704e603940064557864215ac19a80b1012609b40b240b180ba06dc04086e30fc602c400643ff931614940648133108203fa173c73f062d092e61e80fb19a502c637086e317e615ac19a8321016219245f080e702c906de19a803d015502c62b583350642059406b809303121b843718bf3059e242414684cf17ea1b5c2b8833506520c8405881370c42262c33e852505b21de43bd86f10dce1ccc3c482610d8a0ba434b8097857a2df2049c0810dc61f8c3708bf30126025c00681b713fa0394073805d17c219943248d2f1aa635c48d382c71be20acc5be41b78dc62fd4194809301021f8c04b800d0ae20cd409b898b05b20b3c48480b10c42035c3708bf3051a133c0b886d706660cbc190824b0dce1c0439e877b02021a0433e85970c86073c1388a3f00ba06dc475424b8dc62fd4194809301021f8c04b800d0ae20cd409b898b05b214941678909016218840618171008a1b5c2b5870d0f1204c436281110d2e14345f440978dc60cd41998321007a092c10480ab15da27f4038883700aa014c0a585eb110a025c6a640b18dc62fd43708bf30aea15c419a832f0652030c1288479026e2c3c5ec82e70c4a334a049c0810dc60b3c48487e3065e0ca404980b1049600342ab82510dc61b842ba856b065e0c841ff826f0c72017406e8be1087612c446084b28aaf1b8c3708b0f0aae1b8c5fa86e117e6189442445578c760ffe37185750ad60cbc19086130c2e09dc259899084971b8c5fa85710ad60ca4190803d007e31fc8d382bf0a1e32945be869d17d102c604986e3059e24242b58335065e0c840378169016227f204bc6e306660c8403781f9012d024e8fb8ce30dc607ec57640818dc6024c056801d003e020c576808103f6338a040c6e301260b3c48480ad010227f400f801d065e0c84058c0d904de0172056c335066602fa04bc21115d9024e39786e3106e0b3c484897701262e7401b8097181a) (q (ReplayFast.packedGroup 6 0x20961398824906f33346c6845b1b910f3e37085750ad612c41e78b490cca1c6a412c71b169116b62d68586902715ac20947fd91522e82099c52502661c4c3644795894603c2057c6e3015e052a38dc8a10e362f923c4c61311a2115431c475d82e20a3426780ff11fa1a02389c7910ed21c4a3abc6130b0d1cce2c5839a8e5f1b8c370858b0b71042604085750ad60cd419783210966231408482730b9601744508be5121e1c6e06e8cfa8cfb1b8c2bd85930b16179433e4215a34a085233ecd4b0bfe353220dc41b131225a408a892c88371ccc4ec811116ed0bce2ff8d22842b15c410a833b0dc215ac179841b0a1a185c8e2863888370bcc2b8821506761b842b586150d56171431c91c50a150bce17986150d590bce2b88329066a04e419983210cfa092c5bb82f3017a02ac41089d9022231ec038820f0c650bce1258b770ae20ca419a81390cfa08542ba856b065e0c8420d8d330e36345c2798d1d0dce04240b28cdf11b6276406c80db00ba0bcc5b7471b86761b842b8840707760f042bd85810b860dc431c86f1868e0fc220dc06f17060b642928b770c420d4404086d70ad60cd4190811113b20594373871b1ba21b1427a84ed0f0e371437884070eae2d9c20d84028e3713dc630811f19911b9e19d80c30c2e466a125c75d056a092a33ec98d131225a434e875d04970abc6ba42158c4215c419a833306520c8409c86e7008208540f882b90fc6092c38d872f0f1218cc04687fd06520ccc0f8832105721f8c125879516ee276433e81110df2348c390873c8f130ca419082b901021e24403c5f116cd1e262b88329066a04e43c480810eba044c2f88bcc8e370ca419082b900821f8c125806f011e0244319871b0ffb2634496898912d21a743fac1151a651f8e2b8856b0a1e142c2e0861d0d551c6e19483210572172438d824b0f291c6e0b786d717062ddc4ec852505b21b2429c82f702221e4c0aa86ef8dde1c6a3cac7330ebb34cc1588d068cfb2ddc4ec81111a2e34742798d32842b1b9c020857106520cd409c862106761b8c370856b064219f42bd85810c721d742e485eb0b820fb4901850f057e1be41b8807f011e02443198795042a1f8c62e8c5318c2074427a8b768fc7020437086d70aea0cd4197810d009620ec41e88250fea1664265888a842b2a0c4d08a7b042a29823cac93d03a225a23aec0410ae20cd419983ef0182122a33ec0410ae20ca419a81390ef20fbc0a5848b110a1d7403f807d0cf91e2604085f112f91de637185e48dcf15c4194833502721b8c1998321017a1b9c021848b075a0ecc10787890bca1de23c4c57106520cd409c80810f1226342e6893c8f130cd419980bd01021e242e6883d15e62f5c025807518911e260408a750be2294a3bcc3330642083c19a80bd18ca326c0ff8813128e012c529448b8dc6052c2f5888509151d766938c65023e333a3add2090c111cf604086e11702166c50e47338226043c4fc472f86761b8c370858b0b720dc41c6872182fa1e02373c329066607c402185c323ae1b9c3c046338c66251a386c2b503ad1b9e1998321065207c402185c30dc6178c1d6820f07620ae4357817d0dce22f4382c59303591b9e2b88329066a04e4199832f0642083c0d4867d0dce18cc0fd8d03023e28aa319caf315ce18cc55646ed822634ca373cc4918aa31bc62981f9056a2ab233ec08112fa17c44a3448b86660ca463281f107ff0ffc3fe8051100d0ffe026804f1279025e6a58dd904b235aa040c6e30ae20cd41948081012e04ec4c5424b8b821aba04bc0810dc60cd4199832f06520c841ff80d7018248c441b8909012e052c0268c0901f63132057c5eb110a319204bc6e10dc62fcc199832106520cbc1ff80d72462242419a8081018220dc04b8bf5015e188c3128bd9161e480c5ce8889006e1ccc60440af815e1b8c199832106520cbc1ff80d72462092c48440af8102025c2b883ed07de172437086e317e60ccc1908329065e0ffc06b923112120a342678335018220dc5fa82d90a4a05bc36b85750ad6188437c86c90f121b9c3b0877b0cfa190c2598be10912122c6308c31015e1592374cd17079a314a2aec32906420aea178c28305e20c5a1e7c32f064209bc2c88272812f0ffc06b86e30ad60cd4197832102ca27f41e78be902221c3448480d900ba025c69985c524221aa204bc6e317ea0ca419086970d3a025a1e7c3ff01ae1b8c2ba8335065e1ba41e786e3064215ac1ff80d7066a05944fe85750ae2036c06c8be100ba15743768bd9086e143425985c50cba1aaa2aec6e3079e1c142ae8bd90ddb032c65643cf8dc60c842b583ff01ae0cd40b289fd0652050c0878b7d0dda2f64386890901960f3c34b82be8e1b0ffc06b88fe8ddb1b8c190856b07fe035c19a816513fa043c5be87050aea0cbc2ae86e9821224222aec6e3064215ac1ff80d7066a05944fe87e30aea036c06c8be100ba10dc259865f0ab9119616c85250d8a215c33e43cf8dc62fd416c852502de02043708bf30dae0cd41998623098e1b143c4878d0f221b9c37486ed0ec21d74389856508ca04cc1e7814b07522f4c20e88ac8e0b0ca419085c5057d157632e85868aaf014463243ff87fe1b9c3718bf50dc22fcc39786210c4a2c3c382872101021b8c1998335018220dc5fa852502de0ffc373870d0e5e) (ReplayFast.packedGroup 6 0x110421d80c30b7e021a049c12f01261b845fb80810aea16641cc8ba08127017c19a85750ae20cbc194810d012604dc12883d3121d04be02f8dd5065e0ca466682511ad6091458841098dc61b842c591dc8163163c0a640af993e325c3378ca2814f0cd4199812f0162017c3708bf70aea15c41978329015e01140848ba1014e334c049838d08f613b65ed84618c4e0944588409380be334c3708bf70aea15c419783290126163c1288b110c4e2f6c23c814d8c3646b2053c04502122e8419a832f0aea043448780a70162017c3708bf7010215c4110898d01962f6c23d838d08c213b2084c335065e15d4086890f00be1b845fb8081006e1bf461e8109182102be19a832f0aea043448780b100be02042b883290276181c4c680cb01922f6c588847b015e012c0268a83178205f41a38a450e5e1ff2057c3410dc22fdc0408c090dfa00d45d08a45068e02ba058c575029a02c41cc414d829a0ccc19a80bf107a1b845fb8081174216640588c97186a02a463140b190fe02c2303cc4d182202a463944f187ba00fc033414d844226340228333066a02fc41e86e117ee02042ba832f021a243c30383410dfa2e840a68035148a1184278414d981a053461446fd899e10a411181730b3200dc05b83890dfa1d1c3a74607866a0cbc2ba810d121e017c2b8839508f62e845ed803701963042278cc73029a32fa230c98d019603245ed8b11068e05f403643d3931a032458842f18196147c393414d8ad610040a6410980be15d42b8834108be0422058c56b06660c8405842cf9622189c5ed414d882a2f5a084c47b17b502c620a821117ae053404040ad8ed21bea02fc6e117ee020436b86210212165c02f82cf121e05c414684cf0d021df43bf86f70162011417880ad107a088c21480b7006e00d45d08a4507a62f5c230814c87a715ac1b1841485e302c402286e117ee188402f82cf121e0a3408485970dae133c340877d0efe1bdc0b8808100de04a441e8083010a225a094c223085202ca058c6e117ee188402f82cf121e0a3408485970dae133c340877d0efe1bdc0b88081066a15d42b8832902762634441883d044610a4058806f004202cc05a804b009a00dc01a8a8317822e84522817d24fe1902058c08100be220c41e82cf121e15ac1998321016204a40128023082a084444b414d8be22bca094c129015231cc07d8c768253313407d8c4e8163220c41e808108520ca42b88335027626343708bf70c420b3c487828d0212165c36b84cf0d021e0c3b487070efa1dfc3b181710ad60c846068c091822040409480d70aca05a40a689fe80bf04242cb86210dc22fdc36b83350aea0cbc086890f00be0bc406b875d01620e5410a890f0fce0cd42ba8571065204dc4c680cb17b611dc06184a3001a06dc07840b18dc22fdc19a832f0aea043448784cf051a188408485970dae1a043c187690e0e05c417880d70202017c3be877f0ec61dec3c587510ae20ccc19483410df2181c1a38bc107a604ec060898d107a02c401a804d16222914057c17d015d0f4e04084210dae0cd42b8856b0652011409b898d0a4615941e9839d0a162fbc27584f11a39181e36b86210212165c19a832f0aea043448786e117ee0bc406b875d0ae20ca45ed83cf819604dc4c642f180be04241e7872f05e20d7c5eb8081021207142f891f715e50bc608483cf0b160cd41978575021a243c37082f0879f017c19a832f0aea043448783950df20f3a2dfc6e10b1219821e7c5750ad612c437083cf05e3021c10ec6130cc1021e19783211049017e3708bf70c420cd41978575021a243c14681090b2e1b5c26786810f061da4383877d0efe1cfc371856b06422e842df85b70afa16242c5858d0c7605f454188e704e221dc5a488851782017c25b871a80bf2d24040821d0dc22fdc48784cf051a05c43f386d7066a15d42b5833301ae040401b883d018202fc02a805f001a263406182d5095e0bc404380f682130cd42b88329026e0422101cda519e6121c6e4412f817e20f2084c6e117ee020419a833302120b3c487812f04062e84060871d107a13b63ec8a4484070424167890f0002263419a85750666080c0978ba10732181c01080bf00cd04be167890f04060d043708bf7051a188404086d7066a0ccc2cc812f199a00dc07d883d0e6233ca101c3350aea0ccc1cd88a5174220f439c8021017d04263708bf70fce020419a857506660cbc084810d0736243c5d088a50b321ce441e8ccd040630d410a80bf01f600f48e68cf2840715d42b88477106e2f6a084c10916221be42768ba101021b845fb85991b920cd42ba85710ad60ccc197810d186a243c01d8037148a20f40be80c104060f746dc850b1a4613d45f744ed8df20d040848b11131a05bc31086e117ee020436b83350aea15c42b5832f021a0e644878215051a133c02286071782080c210852302fa29142cd8dc90d021dec3be878b0efe1d443b183d30aca348c1ce84ed0a162fba303c6f90dc215c42b5834707ba2f6c31c80cb0c2a332466d8cc30a1213cc5f74109931a0cd42ba832f02120434487412f884a1664265872a82131b84120863b0c2618543c086f90c820b445fb828702de020436b84cf0192333465b8cdb0b322e841a38bc11086148c0848ccf01ae181c07f87070e061da43bf87430e1e0c5c09782ab0d41))))) (q (q (q (ReplayFast.packedGroup 6 0xfc09c877b0c661e043858acf159204bc55047818c661b8c376877d8bda2b8a3bdc1ff00a1015e1948321057e0ccc028806f041e01fc021805700f91d8e2bd86e30ae215ac19983290a1e0ec401f875d8bc607c23a8caa7127e2aac3a588088e9f31540f08d4c8aaf0cd403780ab0aae07e45248a4d1332291c52881151a4d155e6aa85571a051c3e3878a748e7f074434d8ace8e1f1b8c53985ef149501fe028807f0afa15ec383927b0d511c1e199806f0642083c19482bf0e0e0ff40ff8aa08e0f0e742b8856b0a1e0cd403780ab03fe0ff43858ad1159e2b24097c69b0fe901462bd86e3066a15c42b583290642014403f8707007a0104047813918ba345c3978d45234e0afc2878dc50e1e106c15a85e51b760784097472f8ad61c762c9840c8e1f1c1c02081db00a201fc68b870d1b891c1e028807f0afa15ec37183350ae20ccc1948321191e00fc1d683b7017a312409c8c7b0bc61aa40f88c9b194a0afc24581e10aaf0ad4097c73f0d32297a03fc3f30afe15ec37185710ad60e74409803d00fe023c048840d0b260d842ab85e507de04bc1a591a71a7a31546a6867d0792078453545578af61b8c199832903e201542f1412f873a15c41948335027204bc1f786e30ad60c8415f850f0e0e155c387871d1036256c5ad874b16b91c761ce874f09f21cc2387c6e30ea1155e383839d0ae20fbc0e8855715821a6c3b14707873a15c42b5850f0e0e1d3c39884f90e7d1c1e1ce85710ad6143c1f7877b0ec5155e1ce874f056a1cc202ac3c3074501462be857b0dc6014402a803d0082317438385e51b7607842ab47078afa15ec0ed85579052010468b857106520cd401e81390ad60ccc19082bf0a1e371403e820b011a1c7203ecd171b8a0ad42b8856b0a1e01f43658dc30b2235140fd81b7954a1a64555407d8102201c319405580a215f42bd86e3066a15c419983290642083c647803f017a312409c807d0bca326c0f081b70aae1aa41d8848b00aa29aa2abcc7b06520c8465282bf056a291c53085f314b506de37183ff14a217cc2f78a7280fb0ca401f8c490af61b8c19981f10bc60f6c00b8c8680a315f42bd872f0e1e00f403e86ab0d520a8c27283a50ae20ca419a81390af61b8c2f283330642014410583a70b260fdc62d83cd1b5101462bd86e30bca0e740eb81b70aae0e9c52885ed18ca01444a245578dc617cc2f791ff12f617442ab41b78af61b8c2f2833506660304097407d8ae20ca419a803d027215ec37185e5073a0fbc2b58321057e143c3be814b0f0206dc37685f300fa02343ae41b78af61b8c2f2839d0ae20fbc0a58707036d1e060a586e3176217b45d1477d873a15c42b5850f0dc61cc43a782b509f22d845b885ed16ed1d761ce857106520cd409c812f07de15ac19082bf0a1e1d743b1877b0efa1a6434f8b5c8efb1b8c5d8897117661d2c413477b94b21a7c5344763873a15c42b5850f07de31bc6998de5233e078452c811513391d761ce85710ad6143c194833502720fbc371873103aa1d3c15a84f90ea32dc44b08b750e9620723a7c6e91a4d1cfe52e869b14f11cc663783cd1bc91c3e2bd857d06520c848e8870e8e5f15f42bd832906424744397803d0e1f31ec1ce85710ad60ca419082bf0a1e329438782b509f22d82397c1db0afa15ec41481db247e15c41948321057e0cd409c86e30af60ccc0f885e307861cae1ce85710ad6143c1d283a30ddb1bb4393c5f30be20202376c6e30c6617b455389450d3e1bb238ec41b0b221c6e3658dc28e2b01cc03a89aa8e1f0ccc1908c7b194a0fdc27c8c8b0b26163c1088ca30d9602042f88ae6836f31bc2bd86e30ae217941f78de5079a06da385c6e313da27ac2f789a68e0f1a645d3470389f20e9237ecbb31762173453441b782961b8c5d280558bda29942e68ba680a706dc3718acb13d62f44038882d00aa014c5d285d114e51bee5578b8f0bde2e2a33fc7371045181e0b780cb0512040a2dfca9723622b7a276c5f70b36193a230c1550e2a1e5c379870b01660c4409844418a5215e209dc1770275105e079829902190f4e16c86c6879f159c1f742cf89a615342bc414d803a026a09bc16d082e01dc2b288e502ad042e14684cf0aca238407f4087807e0eea02fc05f065e0ca42ba80870ae211ec5ed86e117ee118419a832f0aea0434487805f010e15c423d8bdb06520f3c66940a78c321aaa049c87f0735021e053806f01021b5c19a85750ae20ccc19783290126165c0848087007a010409c898d02de030441e8223085204bc2e4886d0eea1da437d80b5025201345e0810b021a243c01b80cb174249fc5ed412f8ae20ccc19481f107de122a085c0a7010e00f4626805f19a615c419483350272263404981090dc22fdc2ba8333065e03040868c11107a243c01a8037009a012c5228ba117822a0c93f817d059d021e053805f0fce0cd42ba832f0652021c006801f003a042c4878251109204bc588824519ce03ec610412f866a0cbc053801d0aea042c487801f012604242cb86e117ee15ac190826f169204bc06e8be5096212dc2c491c6825f133c14681710dae03fc6738ce30e0e09643b487830cfd021e097809300be1b845fb83350aea0cbc1948cd3021a243c04384ec825f024c19a8575065e0434487808717b6032c110898c810f017c2ba857108f2) (ReplayFast.packedGroup 6 0x17433e869b1679236e371808117ce1a6c5b848d789ca10d2461c6b50d4522b637186fa91531b2c35248a589f20e9a451c4f708691d2e37186e10e9522866aa8ddd1036225e6ba825719fd222e23e88290cc922265ea8acd0bde2f3a3c0c6e30f022b1a38dc71b1949221e5958647178921f637186e117ba191c59b48418dc6210243ac1f303b1015e02b88578af615f48e54827904e338c443825b1a691cfe37186e10e7d210651991db172120de37186e110f920962cd859d15691e0e60e801114551d2e5748a090b3e2aca38dc321065e09c463f8ca319061b2c43a43558f06376202bc24b03b220942c888570496164c38d832906420afc02b874b06aa20dc0cf873d0d9608fc6b8474b8b2e15ec37186e10aea36c43658081170217fc2cc88411b510d5641d87270b2e15ec37185750ae215ac1aa86cb0bde2dec34c8b710a1a47a41d4842b16a2178c1c98de106821ad43a543558b2e15ec370857501022e042ff859916ae0e4c8eb83551bc1215e412871b10ae015a43ecadf140e166c56e48578b2616446f8832906420afc1258d7510ae21f4442c5ef03b121f637186e116f2191c11f48578b2e15ec37186e10aea02045c085ff0b323794420cb571082178a41bc6e300ba17bc58a48258e360ccc190820b0b2e0ca415f86e30dc20cbc125882515522a9c2cd81cf14012096125882504a607ec11f8d34904b20942c7824b0e3620dc2cb832906420afc02b857f0dc61b842b8856b0cca20ec42b85ef16f61a645b883a90a1a10dc397834911ee2d4242bc5970dc215d40408b8110fa17fc2cc827b16ae21061ed839290771c9c3718b630bde2d9a41bcd5504964652412c3330642082c38d859706520afc02b8595104a329441b8c7a904b01442bf857b080e00841e080a523f6003238dc32906420afc41d871b0b1a164c2c8801f1bba348c15a8d6b104a20a6129823e904b1b846ec86cb170201442bf85750ad601743c1864916de4734257471b8e3616246ee8d2311ea122a38dc3330642082c41d8329057e015c028857f0dc215d42b5832f04e2092c420858b104a215c38d876303f634d43658b8100ba192412d8b6f19c620a4257487d8102017c2bd86e30bc6052c2e5827a8e370c8419782710af61b8c5568aab154e2a2c34c8aa50752178c54f85cb0e35215e42487630d961c9c5b348498dc62a84421caad0bda2a9a412c8251aa92106190832f04e223d404b8a8a90770ca419082bf066632941078c9718f616342c48837856a31fc65181fb0d962ab240dc6e30dc2206c8f38b1d0b362c7a414c01d2399209e443825904be339a412cdf1237635d240dc6e30dc2284c50a85991421204e553869b15d520465688acf10131a641d348079ad60ac455047fd945e28c42cc8a208feb1b2c2fd47d9891a096c59545bf8dc216fa3cbc6e30dc22b345658599155d1e0e6798d6b0d96230a3c0cbc90bde2f0a2dfc5bf0f02191c3228a908f031b842df805d0c922b823bdc08115e2166c0a78a0c8ec707ec6a9475d8b3228d23a8cd4704b2359a3a5cde91b9e1be46cc473f97e228f42cf8b9a8e5f15d41cc471b9a9a378412c8d6c8cfb01745898699162d0cd634f869d00bd06de0ed818280af015c0db42f38aae2f3434d8bca836f15c42b5850f06520c8415f82f31b8a345c15a83351b7219f40db80588cfb0ccc190820b0336164438d873c866b0ccc190858d0b12082c33e8dc285e715ec37183b7066a15c42b5850f06520c8415f86e306660bcc2c585930b1e082c02c86cb1bc2376469785ff056a1cfa179c3350ae215ac28782f303b11cae1fb8da885e70ca419082bf06660ad46938d1307ee17e4179858d0b12082c697867d8d96016219ac57b0dc60cd41db8de4866b076469985710ad6143c37186e1066a0ccc190867d0b16164c2c78ddd041637c42ff8ae301022ba408a86450c8e26b456e8a9501d6059233ec6e10aea15ac1998321081a09742fc85ff1bba16342c4820b1be22b345688ac90c8a191c08a8ac7151a269c07584b689170ad40ec43b78b0a179202bc1f306520c8415f857b0dc60edc02b85e30bca0f0c92d872a876f15c42b5850f1b8a345c15a81fb0e4e3514397855680af15c42b5850f06520c8415f86e3076e015c24581fb0e4e155c206872f0cfa340c39fc4f916e11c2e2bf834a8aaf2d845b3869916c9122e37181d1056a07ec6938d030b1a164c39782f31a260fdc53943b783b6092c0eb405786520c8415f86e31bca07ec6aa858d0b261cbc6ee825d0bfe092c5b1405180ae15f42bd86ab0546014409cc1ff03b102ae0ff858480b3017c573869d1559015e199805100de0c84107857b0dc60cd42b8856b06520afc02b85e500b200fc05e8139015610541d683b70b26122c2ab81ff04961d42055c57106520cd401f813900de0ccc05e8321057e083c37180ab076207fc3c0863300fa20344a08aa10e7e012c637412f82222972055c57106520cd409c806f066602f419080ab041e1b8c24581ff00fa01fc5658acf101a1d2c4a0407f8bda204403989ac80fb293c2f68a4a80b315ec37180570bca0ca419082bf06660144037820f00fe345c4098dc5008636ec0ff807d056a294402c8a9e80af0144037857b0dc60ccc1948057102600fc1d6875c80af1d8c1948321057e0cd4028806f01560ccc107857100ae)) (q (ReplayFast.packedGroup 6 0x28961578a16943b0b740f84137a13a34fc27a82af074a0e9c08d81d907960bdc09b4a17847a075c12081db030d28567f68a13802239ca315c66f0c56172c2d04a118746283e1bb8a0d87860d2a06ac0d50475276e1e683a2914f13d421a488d87f20d7243ec7710ebd21ae21a84e50d6511860b7846090b70cfc8d546ed89ca1bb23c5c2ef13b501fe2f9807e88cb1b6c232410b82e2042a099c16f02651dfe36d885a8e770cfc39d477382de4832178c4c905e11dae36e888c825b04b445346078992181a3b4c87d01010f4e36d83d28ecb1b7443542198dbe0862095c6e102551d86148925e8dab1b8465746818dba1a02098c16f02611b0e36c86d482e71b6c36140b782e602da059c1730165182636f8608820705c408140ff82e203fa080c17102011b1636d86c48d931b6c36446c18db61b02363c6db0d8d1d663b487588e9b1da43a647198ed21c623a9c7730ea51d263bf874880371e2c00d45658ed615923afc7650ac91d0e3b085648e831d7c2b243178e860c5a372c741062d006e372801a94170ce48d0415182da05420a9c16d02a505560b68154816b05cc05a415782da055a503c6e12471021e19e808694030b74941412982e604a2436c6df10d905fe012817e916701444594255867209524fec4d924fd27b639391fe818305ec06040bb82f602ea05fc17b017d0d2e19c834a817b05ec05e413582ee04d24f5c051238d0ef619e83bc82d305d40b4416582ea0592307c6e30c1d1836371860c869f0ce41a7444f867e113a226c33f0899112e19f844a86930ce41a4437386760dca1b7c33b06dd0dc619d837088a30cfc2284453867e114a1dcc33d07710f0619e83c0821b05e4086410782f2041a1ddc33d07750efe19e83be93cb170c8eb46958dc21a52349c6e10d251a4637086908d1f1b8434749bf818646720b3c17502cd2686172925a8e3f1dfc38f4745862e15949318744933313d41d34747862e1d1c3a2421380420382106c20d063a084a443c8870e4e16fa4cac4012365264630e8586910f0d543708886931f1b840408bd50b322e3a4c6c8fd07ee323a2abc02301f10bce2ab833505e525f604086e312f9262e35a8dd492fb2d8c34d8bd092f736c46d28db3128225de365808092af30a40078c5a928f090411e48578c522f8a403c05123dd015e246835c80a30ccc197805100ae162c2c981ce80af0ca41908857057615ac02b806f100e1054028819b127b092c44bc83b1091201e42b89568f032a845688acf151a1a6c44b8d548e5f26fc039881486ab1b841aa91af00b90d56322864b165d014602b806f0ad60ccc194832100a216342c98415041e215c15d8355127a1d2c4a388071bb90d560ff805680a3014402b806f06660cbc19082090e5e215c4ab858b0b1e0d540ff878092af0ca419082bb00ae07fc2b5806f082a0ccc10483688e5f0ccc190805700de0824194897703fe1d2c39783610b1e354c6b891a70576255c6f8472f86660c8402b806f041207fc3a585970e5d25de199832100ae01bc104832f0c8609c44bb81ff0e960d942df49778c86165c2ca49418bfe36a249ec5930b1a1cba41bc66f0ca11ff637187fd106e167c2cd8b8a906f1b8c3708bcf0b3a2e323aec5070d510146028875d0b26162c0a7405180ae1d742c981ff00a201bc19083330422163c2c58837127a25048d38df1234a35c44abc2b1109125063ae858b0b26163c02b806f06420ccc108805103fe20dc4ab893d8dc2352c6a98977128224f24bbc6e30dc22814566859b1595255e02b875d0b2607fc028847d00de0c8419982110b7e094c8e749418dc61b8432285ed15d124f60408af10b36283241bc0570eba164c0ff805108fa01bc19083330422163c2c583610e96352c6ec89410b7d01463ae85930666162c19781cf00a10da6125884880a3015c3ae859303fe01bc19083330422162c028857f0afa15ec2b8856b106e0da41b2874b1a9624f41fe8db90782255c355850c92af0a8c8f9493d8b1e162c6ec859300ae01bc190833304221b841978ad1159a191c1388a8c906f015c037859306420ccc108858f0b160cbc41b87819bb209c42df475d80ae01bc2ba856b06660c8449e858d0b2212bc107875d121207fc3c084011b6216fc0cf872f0e951e0602b893d0b221d740ff858d12120ccc190806f041e15ac20a857507321e5a3aec333127a0c8402b806f041e15d42b58591095e10543c0875d033e1c9c20085bf1b611d762b5805700de24f420a85750b2212bc1998321041e1e042c6894707321d724a7c64b047d251e2008da4910f221c5e4493d8afa15ec8e5893c9283094c0ca493d86520c8415d805703fe01bc19982110ad61054028857f0af615c4125850d15420f0447e474b8dc21d2a3fec6e30dc21ff2496c1b3032121066d988411be1206e40d8d52921f1b8c5e18bc70b9a29c2484cda51bb212146e44903880235023a5c74b104a282c2cc8a0291ff1b8c56585cd159d206e6a084851a8d1d76370875d103523f61fe84011b3d23ae6a0825f19d9239e40a8071137d21062428dd08ebb1b8442091db0eb92286371814b0bde2e1240dc8411726166c51243558b1e0c8419782710b160d9425188271142206c1aa487391ce21cc68e48e789ee13cc68b48e18dc202045f6859b147119f633e833511c1239627b8b7691c3) (q (ReplayFast.packedGroup 6 0x3ffa598c1d917e60a8c1f980e108fa2b7e56f8b31074934de2448434962b07545a48af7090a0f1c85d4b1189a60e6a566c1f303a243da23fc13708fe07ec0ea81db030606cc0c78b1f03f607542e78b11162911fe56683f7191e13ac27a88a7074a11fc1e38d371a7606e48824acd95ba2b341d34d5983f632fa68cc0191f7d331621a847f03712ffe0e28c11035e06141478b6f860609ca570d21d030519de6798cf1066d06ee26b810c826f06ec09b81db030606cc0e286770906341a33bca9f15c2120c84e8243890a465a0eec1fb19bd04de0eb81d503e607ec57b8c1107860d2c1bb838d16de04dc54f8b01213906ee12181dd0375120e0fd819083bb076c0c181b303be07745ff8d652286358c2ff8a650b46120c2e983a3074a19dc33a851707f60fd43a24bff83b6060c0d981df03ba0ce42758c390bfe2cbc53285a30906174c1bb83a3074a1b7433b86750a2e0d341fb83f508aa1d145ff8d58987340140088e8a8377090c34b920703ae07540fd81fd03ea2bdc1e183cb06960ddc61c91430bfe2cbc31585a10baa19dc16686c50f1a1e4c38f8747037600446624c3987860d2c1bb834f08aa2a7c2188433073e46c485942a59e122a7c7934243944a090c0ed81e1235e061c120823d0476074412c825b17e60fcc1fb8f0d18722df46908d23208e431c2c980e108fa125c25484310af2115451f42438d2e075457b83c306960ddc1a78455079607d40fd81f303ae0aa41529207144a0d0412190d31a3217fc31585a10baa19dc68fc6c5166b215444c424385520a9427584310866121423f839f166a46c45be8f7b1a3e164c1214a47891210c2121c1b1148e094c121823a9d73004475c51b18bfe168432285f49f933f240088e4e870b11fc1c251af83b629940c38b1f0482074411e51ad87fa46ae0ff919f97e607528cec1f9197d466e0f081d6a2470cfc3578513071a15341a6834b087611ac1f790fb9416104a87bc8290361251e4a38186a1eb076c0c3824107861744318c34f08aa18c284fc61d067e11bc1a68a070c713f1685282af21f53dee7ef82af200929c60ed8a7099070cfc8778f171ef600f4006823f0186320a6ccc1811afb0c9419582509a7f08b40f840b9a36e02e40e74c1d84b23e3460e8f290186282a68dc1650149345e1708225066d343e0ca82592245341e73b80111fe1317e6308c5f066d340e68e8d1b066d33fe33785a699f718543584ced9cde004c8774ce784b208ea66fc259031d334e11a8610997f24b465dc585030532de2b9817702f60fac0334cb584621832657c241030932b612c8cab832606cc64f4a39890a28e264fcb5f030930462c68c10991f426c00c8fd2990743bc12d905298e72b741d384f5217531a67e280111c95316e56e8e9918b30df41ac4c3d802639da61cd0d3144a450a614d0bb0026397a610cf9500323d3a60ec25f04b241aa60ac48506b52b862c58ae0982307140d64c0d852e073a5ffc3a308620fcc5fac47d06dd28c627a8a30849b0734126818497e70e8c2e785f897df0f1c1a885ff165e168c1bb84cb06e206e41f986d10be92f961f985f301c211f43294be186ee2cba5edce1b00223d3a5ecc02117af38540088f4897a70fdc02b4b7d96fa42825e6c61d08a2113c2478b8e97970a543484bc981863f225e3c3f9142109e6129864e84eb09e418d8274942328441ac4bc5822a01ea5e0c47d06b52efe12d91d8977711bc2884bb58c3a0e3c5c78b6708a2126c2368578976706d40c94bab88d60d3a5d1c46b147d2e8614f869097270ddc1a54b8f89fa140c2bc4b8da446426a5c1c38d06952df615790f696f311bc1a74b6fa13e0abc87a4b678c3a114a5b1c37706e1098e2c681c904c606ba51ac0270b260d441e38b4909d628d433a81b896bf090411d4b5187ee0e8a5a4c1d503ae07cc15181b104a6194c2f98b31074d2d1e1208640968706cc5974b3d874a2c740eb4b3b91ae1ab259ad0c71a1e06e2598c4e50d592cbe2ff85a496530ddc1a24b218bae174c0ef86c4963f0e940ec8b1d89ca2c6615186ac8d5f162c1c683708d5b1abc2c086ac962b07ec0ea85cf15be17e2588c64b0bed2b861c6837107e628341d146d383fe0752275c4eb07f60e9a289c58b15c106e62ff8385090607740ef83cb0371120e0fe86d30bed0e162ff81d703aa17542eb82eb03ea148416681b9878a1d143af86770a2616842d181b9070904de242847f0912120c09b4b0f86ee0d5a580c3f706ad2bde1d185f10bad04de09b90f095e707e4576c25f03292b8e38c831695c30e341b94a399472295e52b851095bf0e7c21a4add878e0e8a568c511069613442968578959b13d484d4ac3836a064255ac377155f11542884aa186fa0d6a54fc4f515230e942198a83878611541a74a7f878629ee52b834e94cb076c5328a718366060a537c253036606ba532c3c30b9e0d2c1bb85a48c570f0c1a7834b08aa0ddc315462f8cde18ba52fc3f90745296e51c834a94af11542184a4f852209ca526d15f218e0f1c27a83a4949709340e181849493091411d4a4787460e9c1e583c509d61d12522c1c1035928fe1f3834e947b381c0088ee894730ddc1ad4a358ca2094c0d781b30b4e168c1bb85cf111e0dc2519c253036128c645383a708fa0fcc0704a2f88ba10c2516c37707e60dc2514c33910f1) (ReplayFast.packedGroup 6 0x1f24435827310fe0e6c1b9837101d222b2212c041080e10923becdcf0d963742376c6e30e4e1bb43be86328f2f0d0437185810bc615c423183ec8e430d0437185810bca178c2b882190dc616042f183e30c2618541a085e503b602543908797104e009410a801919b61b2c66b472180a2009c39081ac915b0eb400648a19bba1b2c6ec4797917a075402e86e303fe2cb4203871a8edb0cbc1908272843307bc1f64095843221fc04a448387ee0d6204ac0950432120c3b688a1100d0256241876d012a22842b5840d11e62adc3cb48a187ee255a408c8070f2d1f260ff81fb18fd1e5e47988111b651db637086e300a208642db86e30aea0e541f487c88e0f1c1c6524483812a120c10c407d8dc601f2241c6e10dc601442dc81b310fe120c6a24219812a15ac20682190ed91dbe0fd81d48edb367c6dc8575185a0e641be88a08ed70f0c2f544259106027a10cc0950ad610342ba821905af0e644504219812a15ac2068377157e0fdc10c879710222adc6ee4219957e0fdc456856b012a103402889ed164223d40ff8c97003e06b410c8081162a2bc210cc1f503fa2ff44f685c90dc21b5c2ba832f084a17bc10c8bd50eee1db43b78855248e1dac582817d021a29d447d82d7051a1d1a578cddd06520c845784b218ad6025420689ed157e0fdc1bb88ad0e960df44c785ef162a20246224b158dc21b8c5e7833900a215d42b585c10bca28a42c3861d0c3205f42578b03178618943228de8957f0ddc45683390ad6025420680510dc61b846d28abf0f2e263c2f78bcf162a170451485871b5a18643378db0962b0ca41908db315e30aec4be4abf8dc61c9c539859901022bac55b8db30d36076255bc6e30b820eda539c7270dc61b8457485ed15e1294e2e0887893cb36e46cf83791b0122b62ba83930ad6025420688ac934b15c41f685e28ffb17b455f407d8ffa01f452947fd8e4e1b8c53985ef14e90b7e2e1803f07c60ef204ac2df012a15d44f2839311591d2e3a587270ff922b639c88a18dc622b43938ab30bda2ada16fc9e500a21b8c3708575072a16da04ac33d0dc6170c2f285e30ad6105402089e5012a226c00680510b0e076c1f9832f064222840d882530e720b7c04d80e504e618641ac8d5d24ca36ca450c8a111ef23cc0ea48a186b223dc0ea489b803e053a04ac5c3134a025444d88a11b19269637185e291430f8c00b8c62913715d41c98b18812b014404a81ad0aea0e4c58a8d3d1a9635043a5837911420f8c00b8c54812b15d41c9856b082a0fcc00f8095003a1ce444d83591a81226e2ba832f242a0ccc1948321163219dc47a89a5032a036444d4b1983f61d2a58ac5c30dc60f0c2f14af78b860ef20b0c56f0ad2137426b816095bf149c2874a4d8082003251ac2e503e1251e4f1810f12e921ae01381b0841b08341078027044e06ba315c30702cd13ae14e810c83a30e2c28841b98bfe175a0c7cc85190e15e205cc0b9026e063c0ec8cbf1719063e8d681fb031e2bdc0f081d11905063e1e68b8d190502e605c919f07ee063c65f8a14831f04dc2e4839d224602e48cf83fd026e07540ed81e1030606cc0dc818f183a299458f41b9817204dc0dc8b1e817302e40fd84eb07ee2852275c137017207ec1d383a309ca0f0c5bc84eb21ea2c640eb44eb9422444205cc39d0b9204dc89181ff03f607cc34b864303720e8c57b83a507e60fec1fa85f103b607842e98183030e145c0d9829709d6427c315867501723c7233ac66f0b4518ae2e986db22362c846a78b2f0b461e44265876689d7190c7be909f0b4619bc7bf41b987862de40dc81d721ea299488d41b987862de45be862b1f8904de0dc813709cf071460881f31975115e052809d03bf08a4060413783be04dc6ac8c3c826f077c09b910303f6343a0efc675078e0e9427281df163207620efc675078e0e942738add07ee006427581b903f607f40fa8af70be2077c2e986db1fda17cc1fa83f30b162f94070847d086219340098457050630643a24675826e19d40ea8bf307ee21ac65f910090d719d40ea8bf307e606e42c580e108fa07545f981d905462b7a33ac13703f60e1673880111fd506e61c2894703720f1c58f8add07ee004c4358ea68373251c09b838522d6361c6c185ff146a17e458f83f307ee0fec0dc915d0cea164c5b185a0946b360c6c38a3322ba0fdc62d4a3383e6164c0d881ad04a606cc5f28bef0745251e09b8385128e0f1c5198b1e928f45ac6c38d83220617fc0fd85f70bf22c7c36883f7037219d44a34a3383f630f24a3c5a3036a3a62435c59317ca11fe0f98a32870b04dc23f838510d60e8c1d283f709ea30a2435c86b078e13ac1fb839f149a35dc6bd8cc490d7090c639438590d60e142c9894717e60fcc070847d114e2c7c1e390bd1a12343451a49478b2607cc0d681b10366094c5f283a30b9e0f1c1d385f509ea1b6485e8d0917dd0e1627581d5240e2bdc1e38947162a0fdc1cf8a4d1aee0e1421a4b15874e13d4855494783aa2bdc1e38593169211f4070837307e60ddc1d391b109ea42f2435cb3110d6251c0ec8bf3055e0fdc85d83c7163d251e0ed81d1128d21ae59881d503ae2bdc15182af078e2c5485d857b0afa12144354b318b26358c5668b309ac7164c0ea81d7169207cc57b82af08fa06b41e3837303662f8485e4d3b8032)))) (q (q (ReplayFast.packedGroup 6 0x1c86390873c8ed715d43d2475da3ee016239ec73d066a2382390c6e30dc21c8419a869916f62dfc2cd8a1a8e43236c390859b146e1a6c50c47218dc22fac34d8b728e371b845f6833517011bb60d986b780a20ccc190820f0416007c0d744638dc6118a33dc6030dc626921a2c6030cf6180c1a286791b7d0d1635b86f906891ade34b86030ae215ac19483210a121adc15f86b88d6f1a5c194832105760cd435b46b9969e2e6434d8b968d6f2d5c34c8b548cf71b8433c8dc30cde1b2c5cf43458c0601640f986791b0236fc2c286e30bd623a41e18455068919e602c81f30dc607540ec81db066a46d42f540a786520c8415c80a68ce719bc32646718c3a1d72329c13f00f5193e1cd83708c6710d46e4460584e606ba301c5c306eb1de404ac1db247e0162049c4e506ea22a202cc0590b86024c04a833b00a2161a23ac4590861111e22c842e884b22cc137416981ca059202cc05902d2024c04a833b00a2161c2e083fb9b36004c62243698dc60e9c1d2872703f90d8e0ec82c98e4e0e9a0fec1fd03a90a1e3718812842b1c9c2f7897c80bb236c2f7805d154907f60ed876a83bb21543a1405d8bde0a1a02cc69706520c8415d8093012a016423a8d711b860ac421282c880b31b2c3218169012a0cbc190805904e209cc013887f0d2e0ca419082bb00a215d42b8856b07360dcc2518509049621cc5bb4059812a0cec04980510b0e1a5c19483210576190c36585710ad621ac02e882710b614240ee805882d30254028832f06420da4321816906c6094c1388027035a1b2c0fe821524ca35ba10ac093012a1b8c370863b042a05f41f485ea86c70254028886b06d205a422380950676024c02885870d960d8c0eec72703f60fea0b4c3690c86111c04a833b012601442c385c10dc61b846ba860310d605a46aa81fb152e2a542cd81dc8c07025419d809300a2161c2e08d7504a6092c11f41fd86d2190c0fe4369812a0cec04980510b0e17041b484ef988a004466d44c794fe0e8a1b4c0950676024c02885870b820ca419082bb098e35c46e182b109de094c4358d5303f60b26164836889df131c9328d70898f024c04a84759182094c23a92651ac111d6049809511820144370866108fa094c058821924ca359a223c0950676024c02885870b820ca419082bb02121b846dc8ddd088e376405886611b9211f410c4447812a04246b58ddd056236e43658aad084b1c9c1b443fb8b8235541b48d4486d729cc37186e111110866279843483fb025419d809300a2161c2e0810903fa0dac6e182191b890dae04a833b012601442c385c10dc60dac6f8866f14e60e8c32783c30bd6076c0ea85ef172616821b5c6e30432300c1b4872714e60fec0ec867b0cf20ab41b5869b084317b4575436b8dae020402f86050c061adc35c874486d31b8c1d183a707860cd490e85ea843319bc365864e83fb014436b8bfd1b7237646ee86cb0102017c35b86b90c9e194c339867108fa07f41f983fd01c2008464b41fd87460e9c3fa842109de07f40fa874481271b8c2c085e307860da4393809307b60e8c0c7cc2d0022330a049c6e30b0217942f18571043202541b5802706d2024c37185810bc615d42b8856b07c610940ff818e86d70da404988ef0dc616042f183db06d21c9c1e1836b03f60da21b5c3a31a890da63718581076d0d8e08486e10ef50a1e34d8ae482d335546f882591ae9024e37185810bca178c04a85750ad60cbc190809300060084012802723ea05a490a82870c3a02c413988270e36017403f836306d22a3420983a906d611321b4c05d004a15d41979215004215ac1908169004e1b8c1008b2d0bde338c1b58369166d0d8e190832f04e6209c02e861d0dc610e421e836311ce08042f78ce306d3231c06d89c286c7017454c8a930b7e1a646f84287812a024c01380210e420d0437185810bc6014437085750ae215ac23a8369088e1f2456a8ad715b20a1c56d841307520d8c56985b715621a642cc8ddc888f1c8422343698ae20d042ba872108ea02540498025065e009c37183210c3209cc413805d088e2ccc2f78a8e81271b8c2c085e306520c843cb809306d20ea422fc2b90d59111e22387a31b99111e22c845f19910da6049861d117a1c841948321057215c41a0857508ea0a1c424827d08b2359c1578d1c850f1b8c56d8ad50bda2b1213ecd6f055e34aa049c8bd0dc616042f1879707c61c841a085e5012a172402885750ae215ac1948321057623ec0be842523ea024c32180b108ea09f414380e10cba12b443581690f021bb453984e5059210b41b4805f0c4a2a221b4c6e300fe17b46498aeb23a62a1a164c6e310850a1e194832105761b841d482c90c66092c5528a8515462aac554893f050e189c263869908c909f619483210576014437186e106e61974164824b153a2a145518aa715562aa449f8a8b04fa189c26285990efd024e19d80510c3e024c1b98371088e22b2049c57501260ca419082bb06760cbc138836907520eb41af800d0b7e030c6f888270cf90da6194832105760da247dc3290e420cbc8df46ed8ae20ca432e84ad06be1e0409d86ec917b1b8c2c085e30f2e0f8c3908341012a109445e80510aea1f2443f886b07360dcc32e876d0946187a45ec0950f2e1b8c2c085e307c610941a0833b00a215d419783210c32) (ReplayFast.packedGroup 6 0x10ee6268011181110be3708095017210bc31c845500a210ec330847d00a223441ad8da08877025405c82d7085e1b8421d86388b0b1214218443b8b2e1b8c2ba856b081a10ec2ff858517a22e2c2e88393068e2e922c2c5750ae20fdc6ae91af08ed10ee02c843b07ee25ea21dc56b0aea12bc371832906420aec1d185cf0ba20e9c5ef8b7b066a2102217c3290642184c30a8617057615ac2cb8059081a25ec2ff83f7160225f442042d7812a15ac20685970aea07540f982d684f305f450f40b99b3e02e46e180591b7602542ff80810b4219141ad40b99b3e01646dd80950ae215ac19483210172186430d8dc5057614245a18720817301443708bc10cc1025604a8333064209e42b5840d06d6082c107801f00b202e41bb85970dc61b842b885851b7627946cf85ff0a222f3c22a842f06a60fbc2188bdd141610ec6da458586d607cc02c86e30dc2161439585ff17e21c6e58f85d103a916163b5836a884b0fbc1a540b98e3602561bb8095017210946e2888f048d109602c8de507860d2c3ae428b804e0dca0a7c251030d02e60a7827906ee01442b58585082600842ff867b017249cc2d181f3036606b414581b303e62c62145c0510dc20cbc19084251aa502e6028856b0bfe19ec2c2841300420dcc93985a308fa07cc0d98651035a062c6a28add0171053e1bb805900a236ec0a7802706e20fcc145876b83e6167e0ec8b1d074d166612d865087070d140ec428b80b2053c013837700a20dcc23e81b104a635b41458dcb047e0d161518b3a85170cbc19080b1094609ca0a7c27906ee01642cb86e106660c84105827b051620940a78a3a8517016437186e106660c84105827b15d109e6145859901020d1429b80950b2e1b5c199832f0b3e30146aa81cf188a09e428b83828b3f1394265d1a50d59109630c84250cc50e0e265859f07061d9c0c881930f320be43bd428b8ed60ddc028802706e20a2c0f983f30b3217e2145c76b004e01440d8837706e20fcc1b980950f2e1e8c3b680b105151e8e251828a8f2f009c19d805900a21b5c6f28dc5180a171c2c3919f0cba28cc6f847818c861b0a3bdc6470d851de62b88329007a04ea3b5c34509ca0ca4190845f0e351d2e23c85108e7f0f0c5a8471b812a36cc1be8c448cf308fc6b7442f86ee0d2c4f2428b8ae215ac194842e848f165c028828b06e2091c3a5442f8a16487c356434580b20d146dd859f0b320ddc2cb805900a21b8c21783a707e60a2c1b88021048e326c0ff8a08885f01646d491b50cf10d162cc83770b2e0d1439f85d307860d2c21783a707e61ce4145c05106660cbc145442f86ee0f0c38d434586ee10bc1e185d106960d14164c2c903a91d766e283c71b3510be1d2842e85170a2c1b8442f812a37142cc837700b215c43ae83eb0a2211542178dbf0df210cc6da442f88aa014437086210cde18946e186190cc211f43b5842f1b691dae371832f065210dc1288b0a8ebb0ddc38dc34b068b36041c08c2c812b0d1404a80810d321a5c2b8856b06520c8428782bf11b50d1604a86970dc615c42b5832906420d142848be7066a193e15d8b7a8c071bbc2b243458dc21b8c04a8bf10fc20ddc1a280510c06193c2c386170ba60f0c1a588ab0cde36fc1e38d948c9f160437180950fc201442c3869700b2171a301c6e30fc2193a1a2c0950d2e016402886e31b761c6c3f0834517ce13cc6e589770c0637821a2c6e10dc6025438d8bf101021a5c02c85710ad614243ae8de10cde19146ef8bdf0c2e0d1431c475d8ae215ac284837700b2014437080b10c3636a43308379068a14446c8471b80b236ec04a808103fb1a6434d8362812b02541bb859903fa17fc38d467986ee01641bc86788e3701642b5871b0e561034404898e8e371a5c19483210cf620241d384e505761c6a35bc6cb0c991616028858506d519ee02883f30b0a29ca0fec59903fa025233cc34b1b2107f637087e517ee01642ff81fd0c9e19a63658de08c9f1a5c02c80510c07186c33441fd8d2e016437085710ad6372c28484f317d5025602c85ff1b75016630181fd0dc601646e285c10129016630181fd00b207cc6b0859d85620762231cc350022333213cc3770dc21cfc2ce8599148107f6231827907e607f213cc27906ee01640288585848e0dc2231c05903e6118c33c8ab71b65118e1fb81fc84f3118c13c8c350c9e16141f4800f18c5161602c81f30dc616142f5464f80b201442ba84630cf6091c35b83f30c9d1ade13c84630c0607f46dc467b84f2118c3018db903fa180c476446390fe1d721fdc1db03a50dd60cb820a84f309e41ba4095812a17921b4c8290cc509e613c860300b20144370833306520c842c085c10cc6082c129819705760da43f1872086d3327c6ba43458ae215ac21b850884f319ec13c41fd80b207cc37181fd074509e61a2827908c60da427a8d3284f30d1433d8dd104f237ac37c83fa84f30d1433d8df108c601640f986e30cde07542d385a103b606cc2f583c307461adc2f682788cf717041ba44638c061dac1a28dc50b82118c33d476b8c060d146e285c10dc6178c1f48c5d001e30b239ec1b3195d0d161a2873d0ed60a8c43a80588ed7180c3bc86791b8619bc365876a8ef3180c02c81f30cf236fc2c286e30bd60d1c474476b8c061b845c082b10cf2358239ec76b0689)) (q (ReplayFast.packedGroup 6 0x5922cfc0ed00b215c41f78a0b07d513a60f88186898f02e419d80ed00191306098812911be1c4222cc249010217fc05c818f0ae20164124814b07d60424040805f0b9a1e8c04a8b3d1bb90e0e151823e849301646b6818f0492139469382af06c5092602c8d6d012a37941c18dcb0c3a02e419d80510b0e1ab44df82a319ea092411f43838856016404a8de5031e1b842ba85710706377c30a863908ee2a7c693438380b20e0c6f080951bca02e4076818f00a2116423e80e106e60fcc1bb84c110fe374c337859f03e606b40d985a68983016404a8de5234e353222cc059145e333a217c66f0b4e29bc3284383812a01646f280b9031e014437080b10c32372c330847d03fa377c218838308b21c9c2638d90812b016405c8095021210bc2b880590172025408483eb06661a5c0c7856b0642052c3658721098222ac05885090e5613cc105855d00b91306390857100b202e404a810907d61a5c2b584c10a1e1d3a260c7210ae2016405c809502120fac0a586cf0d9a1b8c02886e10b6e063c36b8333064213a427c869917722ef42f786010bda2b045d3821101320d7c03789e3175e05b40aa84c10c051d3e0a586e306660c845d885ef04162af2390c87f0129052e3d1814a8dfb1b8c37e8a6914f2172c53b46fd83b61b8c8cc86fc8d4717fc4bb4463999a01646e9832f065235ac0fe8dd504a21ad41228b0c87431a8c1d041fd80a21b843c4409588c6063c0fe84e509f2025434b855d0e4206cc59780591a4d1cae02c8dcb078e36220fec6970ae215ac28781fc8d470fcc8f080e083fb1a8c34b855d11b6092c5bb8b750b9607f2351c3a5031d07f60c7805903fa0b1e1588d6c83fb07f4351419983ae174435140b9817206241998321041606642b580b9058e103449e4199a34e02e60cc80b908c5066643f878281db066407680210e9d03b60cc83330642082c0cc80ed03b620440c780b90e56014437186e10ad6103410e88f523da23ca10ec6e3043a2b3a408c18f07ee23da395c0591ba636a439588068e9f03b40ed87c903a908761d185cb1595066602c818f0aea009c00f887f017236941cc8c971ba60fe41d183c3078e0d2c6c640ed80b215ac42d887301da009c05c840f030621fc0cc8c971ba623f410e40ed81da11f443983330642082442d800100b215c419781830e9e009442180bf039e09dc08483eb00d21f242df889c8e9f060c43983330642082442d80590ad60cbc20787c9039e1d3c6d48c8b11fa23fa3a7c87306660c84104856b081e03b423e818f00a21b843a786610c322634408474f90e60ccc19082090f9203b423e818f065e09c444740ed830606cc43983330642082442d8001031e016402886e30dc215c4197818301da02fc0e785b702120d9c1f5806910121d3c0fd8aba81db21cc199856b081e060c370832f039e03b4444889b115a199244dc89b115b094c0c9489b86660c84104818f03f6223a444c0591a9a31fc481890e81db15d437180510dc2060c199832f039e16dc1ca887300520c8410481870ad603b425786f923c503b6076856b081e014437083290642198c30c82bb127921ce42d80510dc61b842ba856b003e008400e81830366226c44485b706ee22b425b84b10c36198c1298872915b210c456835b065e0c8442182770ed201646d488eb0b9a2ce2456cc410022335a444c32f0642007c00e847d108609dc010818f0ad6060c44d8889111e10340fd88871aa5227602c8de103c231aa447c5bf1b6247244034889803e47da42dc33306421f9400f820b0fca008442d487383261e0e199832f06520c843c1485b8ad6103403e484981f63332421c6e1065e0c841378664908324b42dc482d895a09c2414cb75021e261a409c4a308a51bf637186fc90130ccc1978329064220241e68c57078e202602c8d91079231923f2c56b06660c84209820f00f91f8e2f683a28fc3016406188c48f4b009c0d7442180be1b8c2108ace8f4702042e5805e8f2f020402f85ff13151dee01181ac8c9b016437086cb00be193421a84310c460cd422a8ddf168e08f2124c05900a21b84129825b04911dae4e789b901ba21723aec69913b11c3e01f800c8b3700fc1ee83bc84f3173c2e68b5c83eb016402886e30ad60ccc1908413041e326c1b585ff01022f44565880903ea1f2402a8ba5078a0f2c1e685d100fa02fc41680b90166009c37a81ad10aa05f4581862505a61b1212ec05906660ca40f8870f043b07fc47f40b98ad6103410e827901721e5c04a85970dc615d41cc834b07860b2402c86e312822e6c5c586b50e4e2c7c12e421d8b2e15d41cc821d04f202e45068b511b590b262ff83f7171509e605c8797043a02542cb80590dc615d42b883eb072609e46ca83c70bfe2e1213cc57100b20fac2ba8597072609e42cd82c909ca075c15183350d5a1d722cdc6e30ef509e637186e1170a2e245c3876b0c4a166c531827915fd1e5e02c821d1bbe35b46678059048a08f416bc2af1a4d087605c805905ae36a43cb86f90f461e9402c80510dc211f410e889c8f4b016437c8dcb0dc2296c1a384350c7213cc30a8de48f470b5c3cb86f90a22115402c8dcb00a2234444e84308f2f016416b842f9b22006466742d7812a165c02c86e30aea15c416b842f0df20fac1c9876b0ef7173c2e88b9a8ed71b8c5c285cd1711) (q (ReplayFast.packedGroup 6 0x2e405880ed076a0ebc0a5821510fe18cc2ff8287032e060c0ed81d309de0ac42188d6681db236c2ff887f08c6372205cc5750ad612c437c843710fe0e4c39c86b88113169453885d680fb101c1e040558782038427291e080a7194402a80530112092405c833b01da063c02c85710ad60ccc19783290642003403e803d03e2053c1e686e903ea142c62f84f50df907d605c80ed00a215d419784a302fe023c08680f0829f02e419d805101da0224006807d03ea161c199832900b200f40f88779049201540a58053031e1b8c0a7817f137e023c353870718a6078410e414f80a602e407680890676003403e81f511660ccc1948059007a07c412480550296063c371821d03c2053a10ec7e314d507d62b8856b06520c840fa414f831e0924076813718d501f605c805100a615ac209817f064215c4194821c80ab014c044859f0172063c12480ed00a215ac209805501c205fc256813719450156916818e80a7022402a818f098e014c0a7859f245a31da029c055049202e40c7833306420f341e38c4f19d200f4084807d18ee083c67983fd0bfe014a0a7c0550112131c0c7856b06660c840a7803d18ee104c10783fd03fe2ae20a7c56b064205942b8832902760e7a044c089029d05c622e8432829f01540c78249017203b4028832f0642469c21d8ce301c209741f98273036207cc8cf409588ba091458440898ae215ac19483210186087202ac6e100aa02240a7809517c605c421d84c682e3015404a86e106660ca402c824904421b8c5f885cf150207c401e82be812b02e406b814f0dc2015404486e3044209242e58bdd06660ca402c85d114fa07c40c783c7078615d41979215061e0254612834b0b4e0afc1af803d0e3502560b880d70dc2015437182210492172c0c783cb078a1e8c04a86d701fa18044fd80d908b22d04321876c88b3151417d88b8829f088402a80d7049202542ba832f242a31140a7830f8dc61b8448385cb1215022612482210f460224325864300aa035c370832f06420c3c2e5827316890c3e12482210f460224325864300aa035c37186e1065e0c841398b40811311f4110805501ae092404a80b90dc61b842ba832f0112130c240830f016222ac0848dd9242a17fc483430f9ba209746e74089812a11f422c80b901da0144070824904421e8c29e818f07960f341e280550dc21b5c2b587670ebe1e6446f86c3061e0bec17c841300de02cc04485cb15de022c41c40898dc61b844fd8089106911666028c0304bb01443708892844308840c7845904ba0e8a22cc57100b208841f580ed07de194415f8a0b01ae169c02a86e30dc227ec21d805501ae1b8c3708575065e2f7406d9215120d10ee2b8856b06520c8410e844509950afe02a856b06660c84209820f06d5097606b8575065e15c402c83eb0172015490a810904921b842ff85ed186a2124486422180aa1b8c3708bb70492052c3f1818e829f03ec66d407d81da15ac87d405588b2035c05c80ed031e0144370856b065e0c84110807d029e0afc263843b0162187413984cb234e10fc222863901c20fcc209825d0362022c02a806684bb0cbc1948251064209cc1998d53104e34d46a88a2b0c8a0972390c0111c451c6e0c7824901da02940f9871a8c8f248c06c884e88cb245c06d88448877116439082bf812a34cc15f80951ba2063c05c80ed00a2119423e843a88cb229c0c7443b81c20fcc4cc42bf812a02e40588df10c8e0254125823f1ae909761228af483fb25c44ef810f16b1053e1108601057e0ccc194805903e201f4263832f087607f412e8615029d07f602c857107de0924076818f079a2024630834f069604dc91781fd18d5097605c822100fa01642b883ef098e180421d8333065207c4124809501da1b8c3708575065e11940c1818704a218e423b834b0212220c0e7825d013602740cb835f0e56173459389e301be2eba395c9e1164a037c5d644658aea0cbc06b92150ae215ac194893714da2674448828d099e036c53384b30c86119431086230c4a11e41288a548e430ca42b8856b0642087221dc61d09960ccc194805903e21b84197843f0c72053a03ec601044201f41cf82be84bb0ccc194805903e209242b583210826083c12e8c4903c21f9212ec249031e0ff412e439f86660ca402c81f10ae20fbc12491a50d5a139421d839f0e0f1b8c383872104f309e45ad47218dc6251c2e689e1021e25ca383ca59126e043c4ce443b8492063c37483a4873f09240c783cd08750afe04a8c6f00b2063c39885710ad6143c69983ef04920ccc194832103e20afc37e81e106c6045452c407d844201f21b1c913133e044c4cd41f58c3a087203ec03d03ea01f40fa856b0ae20ca4190842b043b142c22f41f58ad6104c04a8707031d01f605c80ed00a200f42b5841301c20c843708329234e01f430a863908be15c42b580af886e142a03ec03d06660c84107856b0826180422c8249031e01f402d80af03ea014c2f7821c83eb063c0fa8c7f10fe325a057c18f0dc61c9c1fe85ed0e4231ec4d68945073e043c1b1407d86660c84107856b0826092405c818f00b215c403e874f0e560ff41f58c93021202c4057474f86660c84107856b0826063c12488ff13da17441d1472b8e4e2944390c6e30e4e1ff2328c09509dd180e03983a28c03035c2d3c56b0642) (ReplayFast.packedGroup 6 0x25e049805900a601742e28671014e15d42b584af11e612142ff876880c7014c02e85c50ce2029c02886e30dc2018c04b88f50b6e0ddc0fd872701da350440d835681db024c029805d0b8a1f2405887270082042420388ef07820d5427284468163014c02e85c5014e1d8a04bc06300a601742e280a700a21b8c37080971aa621046ec40638126014c02e85c50ce2029c2ba856b10fe35ac02a84af12120d1403140558126014c02e85c500a20ccc190802710d6083c020840700a9025e029805d0b8a19c405380930aea15ac8fb85bf08fa12bc0588d6b1a96025c2188ce70c522a62058c09300a21b8c37085b9021206cc23a8d5719be34f202cc05901da35b402e805f0c2a377c058823c81db016416b8d6c8127014c02e85c50ce203b46d080a700be18546e68dcf0126372433782490b420df461840ed80a601742e2867100be18546e680591b96029c6e780931b9219bc12485a106ee091c33d840724e607fc64940938dc21b8c02885b90366014c02e85c50ce2029c6e7887f1a8e1d440c940638dc208f4218862710ad017e029805d0b8a472a02ec0ed010201742ff820300be1d54277887f03f60ac469a405f89de016404980ed00be020402e82030d761af42e6814b06520c8415d833314c21a940f8806100c613dc0ff8045104213044b4405d80ba074c309805903e9080e02e81d30c26016410181f583ea3782101c0ed00be02042e681d483eb0ca419082bb01da024c27780590dc235b4158864d047e19245c041d386520c8415d84ef01da017c040805903a6377c2e6879703aa07ec43f8d5083a713bc076805f03a6016435a82c683a703b4277805906660c840e98ddf0f2e21fc1058d5103f62ab20e9c6e101da2e0402f8093085615d42b8862308f22daa076c09309de016402e86e106520c840768613057607d46b68ddf0562074c02c81f509de01740768d6d0562024c3098ddf06520c8415d86e1065e1a648ef91d304a22bf20fac09300ba03b430984ef03ea1ad46b786990d361b84445843483eb092c27786cf0d9a0ca4190805d01da0aec049842b00a6014437186e106662dec2f785ed0bfe2aac5b2820b041e062403784070132275c0fa865d032e09b45b685b9040507d63708b7f0c8615d42b58665162e12c414180d704c2055c38c873483a72dfc370823f04a6199411e847d0c4e10c2076c571012610ac2b584ef01da1a6419483210d960aec02c8de104420ac40e9850d11b5074e2e685ef03a503b627786cb04420ac41948321057601646f086e306662dec2f781f504162aaa049c05d09de016404980ed0c2e186c13d825d0cd109ee3658de884bb024c02e80ed0c3613bc11082b106520c8415d86e30d6a2dec12e85ff1141097619483210576024c371833316f621fc10585ef155503b604984ef00b2017402986e306660ca41908dcb0efa184c6e682bb1ace1ad415888c316f613942f785ed04920bcc5558dc9041e101c4038da081270174277805900be024c309861b1b9a1ad46e5409380be0204277805904ba024c6e585cd1ace0ac443f919303a5024e02c809310fe21da049c3290642017415d86170dc6014437085b700be02042c084ef00a601642ba83330296173435a842d1bd22984076809303e2016c1e083dd24f20e5212ec05d09de016412e8dd31b92185c3cb425d86520c8415d808100ba13bc02c86e10492185c12e8d6d1bbe3784158866f170109762ff8080849301642ff8dca84431b2c6b8421d905227da10ac11112cd03b602e84ef065e0ca419086170892030c6b78cf704e60af412d867c816301641228cce80bb016405884ef00a21b842b8856b06520c8402e855d1ada0ac40768d27042a1f84061866102ca1114430841a842b016469384ef0ae215ac6e5850d11c903b602c80b109de35b415880510dc21b2c1b48de080bb017402c80b109de014c19e833306520c846b682bb0562225c10582c5041d017602c80b109de014419483211ada0aec158805d01da07cc0ff8c9b003e43da05cc0b9155503b62ce84ee81732ab434c8aa480bb0164029833d00a20ccc190820b04f62ab455586990b0e0ed402e40b180a60cf4028858709de02c419a805306520c8405c86990102052c2e683ab057620ec0e940b989de02c419a805306660c840768215041602e41d583fb23f9085607684ef01620cd4371821503ea15745bd421589de02c419a80510dc61b8419483210cc6094c15d8aab16f6065c2ff85b9047e35aa0fac05f0bfe21fc45040ed89de017c05883350dc60ca419085ef0c9d02e64f68420816313bc058824b118502c61948321057613bc02886e10162198405c863b048203b46b8818f856208f2076c0510dc21984029833d06660cbc19086a30d96052c07682710416221c0a7c3ab0b0d03b6029833d00a2161c1d78b77056221fc6b540b18dc202c405c86390c76115412084ef031e053c15880ec829f15d42b58d711aae1a8c37c814f1ad5063e27780510dc61b8407682b11ae21a8c3658d6b0f462ca42db414f821212ba076c4ef115208f46b840b989de37a421688a881630144370866304a602c4216867881631b841948321057615c42b583330c721154058820b13d602e4286824b154902e64f5805111a2464a058c6e10c721154028866308fa0ca419082bb09de014c19e826d0b0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xba60ba8681021e05ec4018733017205ac0bb86bf05d20c34140828d138227d437289f30852106c17586430cb627c429e86c30f321cd43b342eb82ea05dc087841b02f6200c21482cb0aee05ac5e5873513ee1ab43108def0d8a1e44368876685d31a0408781750f0a0bac17489ab1382065c198831f04151e16340810f02f605d440183310f0a088c3cac60d13e51e16340810f0d7e05ec0ba880305961ccc05c857702d61d1c17383170f261bac056877913ba1e144fa82210c421cd43c4c6c513ed1e16340810f02ea1ccc0bd880302d61afc16582e70dd60c5c056877913ba1e0c4f987470f261a04165810f017205d40bb873513ee0f4c36286250b9a26dc0be83628f070cc42d986108ef300dc21387698206047c05b46bf82ea1b7c36e89f30dca27d2340c1770d02261a313c035043e189c081468182ea05dc49282ed0e660b343b48985051a133c356817702ea02e41988de308361a042cb86110ef11a060ba8177124a151436d817b0ff605ac3be8983044610a43a387450f0a1afc340477d866218323b4c1770e6602e419886ad1bc61da43088ddb0ef317fc4c1476d8c6e25fa3b4c0b902ee05ec3fd8c43006e00d44b685b512651d8e0bd81750ffe088c4e9475582ea05dc4ea811112c908560ba817704291d460ba817702f2211c088885c8e9f04a408f80fe8e73261408789f48e6b043c29289f68e6705d40bb817910d2043c42846e5866216c430840b982ea05dc20d87330e6225845ba82d913a2151417d817b103a1b64198860d16e217bc1118429017205e446c817b103a05d44e8816b06620c7c105820f00de055c5898197143200d414480b511be1b920abc0d905022b8c0ab473382ea05dc34f869b04391cc60ba81770d32085610a89d68e57345462883cd1a491c9e1ee859b077e13ac02e834a8e3714441bb8b008a5714ac13d47198a8e12c2385c37906b51c1e26e810c8dfb07fc2fc46f9853618dc34a422f845e0302376c47108e60162374c3db077d1b8e2e086b28dc3170467d46d78a520fba36ac52908411b3e1ee83ba8d9b15a4070873306dd0a1e2e286a881db1874076861d16ce0a1c22846bd88ce144235dc2030a920efa35cc58924251a9e2c5838d0b751a960e285ba8d4747ac1a5467d82f605dc033467b865a05d418f8179004a03bc41680f08cf303bc0798025095d19d60ba817910c603744f44671803a0272334cc2f06fa371a32ec17b02ea0084203809c8ca305d40bc80c30f29193e341863a8c9b1ad42ec463386b63442313c6eb05cd180616c86c48ba315dc2b685910b2612da2e7c035180d16fe1c08379184d16a614981ae852f0a5c14781ae815f07bc0c340a38a4e151c05740a18142000405145a79a86097c67744b9851e061225ac4b90ad212d22cfc4d3095d0bde03882f702ad15e627b84328aeb0f74385457189b213441b9456b8ace104a2b0c1ed03ce01520f5c1e503d601522aec40b069a01641c5837281d703ac07044ef87b6170c2f144eb8082101c1de434d86760d7c1fd834b0a5a0d32270c593004e0afc58880e08997164465844c78046099c0d84481890e10c223ac1c50306079405f44638a92105222fc58d035d11261f181ef00d1111e0d78303051e0142220c39b06e510ee0e2829b030910b626f84db069910862a3805909a613441a643fb80be15341a684d100b10f2e1a783bf069613642a4852700b10c3e2a3830e878b153c31543ab89e60e9a1cfc1dd0d890dae2798432827714c409d43698a5e04ea1aac187052e060a15fc027057d0d160c182e103090cde0e28182866b009c07043338cc619ac26a8694865f164c435432989c213aa190c50716cd0c3e269806285e70f641c5805885af08b416e8054859f13e435242c7838a16342de40f78b1e03da161c17b02ea05e447887f300e6219a160c22b0c1d0afe2c98370853f15ec30785e4850f13442a680588507141c1df427d8602152c0b2427b85ca218212ec65b1795092e26a8692849315642af85610d360bbc68f42478186129430d844e84430a7c36a40eb8146153c075830502c9080e1ed8af683eb138c150810c83a7138c26b86648327138c90a414b8296161c2d4860e8297177430640f7804a12b407040f381e6000c07b410987d20d2a076c5290a5a1142058c06b00ce08bc05f405180a2345a053c0511769025e0288ad0812701445e6408180a22e3a031c0510881017e02882ce80bb0144910405980a215e202ac051066d014e16083190585014602e805f0c2a01446b780530b8a029c6f480551baa21fc6568d5080ab0174194832108be024c029805d0b8a029c02c805f0c2a01442ff80811ade37a4272843504fa253a028c05300ba1714053832f06420154129827110fe018c0288d71047e0abc69740639ad608fc1578d2280a301642ff809300aa094c029805d0b8a029c41b848508fa19bc197832104e209cc01180510b420ddc1b98d5d047e0abc689405580b21b8c3708063012e015433785ff0cea1bb4574405580b2014c02e85c5014e49cc02a91a71aa501561f9809300a601742e280a700b2014402a8db10802328c020801f078206bc27281b3086a0d4c597409780a601742e280a700a207cc04b80b103fe06c400f8ca2812f07cc02c8051012e06ac0d985ff0ce9025e33781f300a61f2404b840706d5) (ReplayFast.packedGroup 6 0x5d44e88331063e01bc038820f154904a60bb8961008e17240988a5d0bc22dd45ac852505b20134094413182ee258402385c905aa012c5ba852502531b24389813081fb012402380b901fa1f2c17385870bb617740948a5c81fb03f469842e7808e2ddc5b887cb0b0e170c68a85ed074d01260248d0482930024002809c809334c405c80490292005465441498562011c62881ef029105462e1803f07c60efa0a4cc5102f605d40bb8a61126a266c036854505f614641e183e31a2a0e8c301841d08c1012669882b10172011c094804918a20fa41f5412983b605ec0bb806d18a2013c025895a817334c40bd81491a6205ec40e88330d3620c2023c047017205ec3568d31025205260a4869d0d3220820a4c81f0d3e20f2094c0b91a62011c0bd881d01fb0ac468240478172052402380fd1a2a04a40548c1682530f0c1df85c51a6219f4692817b02ee0c9c1988c5103e201340f083ff12721a6449d40a9807e010462880a918f103f61e1817b02ee0e74395806d03b6019c01e82e918f1011e0bb80b91a4a05240bd804703b6078462882e700c9011e05c81491a4a15cc02382eb1a2a0fbc0228c17074a180c5fd85390bb2175c28b816b02ee05e421481290de6237c46e875f02a2055407e830b05da130442343eb9a16004c60b42eb81720bac63c81d5073f01040bd817503e6026c00f81fb1a010bae0a482e980e20752023c0b902ee0524193833105d231440f88047126d0ba633e82e7807a00fc63c86031a290b4634185b685971a0c2dc424989e60e920a4c6ad017205d46988149029f053c34e869b13f1053e3ae89d0829305d405c8d3113ee275c34f89fe8287028463c41218042026a05cc249029e15f42bd814902ee04840a1811502f605d408987f70efa249c21482230dbe05e441f80b90aee0cb449586b10836145c1668de305de17fc1658ddb099e16243488928829f05240bb8121028604540bd817502261fdc3be89270852088c36f87ad02f220fc05c8577065a15cc124892b0a2e0b3420d86ad05de378c2e585ed123a247c16584c90986133426789211246246c49483470d2219540a783ea859705d40bc8177107e15dc0b587410e8a492c140828d0d86245c4948643179509260a481770242050c08a817b02ea044c3fb877d124e10a411186df02f220fc05c816b0c4224ac28b82cd0d8a1e443b384c9099e24844948637122a106c1428248829304840bb817505a5050e0bd81750662050c3ff8149085218344e9414986621834090875102921d54267816b02ea05dc0a189190a320b2c20d85370aca0a340bd87ff0ec600ac0dec709102e1da20a4c2cb02ea050c090817705a206f40a482d38a6e106a165c17502ee1b6420d41bd82ea050c0bb891902421d442bb832d0992130c26689cd139e272420d82cb0ec60b9c0de86930df2196c4d889b9042a0b4c064828505ea1dca0dec2cb0ec605d44e982d102f61ffc198831f0b2e16d44c98035051202dc37b871f037a06242f7820b13450b9e0ba817b0ffe05dc48c8573008a013437889ca85970cc416542d182ea05ec3ff83310852109c4e989c9059716bc3084149824205d40bb8143123214640bd87ff0ea205ac19887670e8615943c887232416205c384814913a6184437285af1326272410f82890ef10526090817502ee050c48c851902f61ffc3a880b90aee0cb42b985fd0446052431086950d2208542cb858907a6172c2e689cb06c60b2c4e682d113620a1429a8779008a1bc44e442d182ea05ec3ff82d1008a02dc01a817d13250b462b983f102fa0d1c2dd42cb82ea05ec3ff8629136205f44c98035051206fa0a4c17502ee246430089d6828705dc09081110efa258c0ba88850835049e0be894882430b2c19882e902f20b2c46c82e716e6133c14682eb02ee25840bd881d02ea27440b5822308521afc09182d105aa04840928afb14ba271c01a817d1431048e0a1842904461d1418b8123024e02b447c8129027e03fa0a1c2230285051611184cf051a0b640a281438292051c0a18317015a23e43a7414585b214942148223099e0a343a28565028a050440b8129023e042a173c2eb059605e446c817712c205ec40e817513a202e42bb832d02d6189c1738289050a286457d86e516e2106c2148545073e1a4411088290c862d3c29284cd08b10e7e0bc88d902ee25840ba89d102d6188431b8b691052147c264839e85d70b2c19886df05d318345b842e785961afc31382e902f223640bb896102f620740ba89d1017215dc196816b11320b9c42a871f0abe286401a82eb0d2a165c0df455f85961afc31382e90172157a35fc17513a205dc340c2fb0835189e0bb82cb12c205d44e882d91051157e0bc88d902ee25840bd881d02ea27442bb816b062e226442a8555169e0bac110455591f202b4266877885d7188441485250d890ba60bd881d043e088c50c86e516e10b2e05c817b02ea05ac0bb87330d02043c165880305d215542af85590992133426789ef13ba27d4175841b0c4e1afc3a3821f0446265c3c189f28d7f15dc0ba8289050a265c4db86370441189e2bb832d02ea1e6c3c986c30c861a44310878885d705d40bb82ef08350ba60ba8681021e05dc174899708361ccc144817b02ea043c401821f006a0b2c0b583310db20bbc3138317023e02b405b84290f29)) (q (ReplayFast.packedGroup 6 0x1884348812883fb1ab40ba81770092078c091806d026214744bf852103fa24940bd87fb008e15dc2b6857300de04fc0398cfd12f2105420980250ca20f6c23b41e38262078c091c17502ee0124098806d024625820f1c17700da258416686db024a05d449282ed02f2214402480470b9215dc196816b0d8e1e1c3c8879324961d1c14682850252253420d85450d861d9c32184c90eda1a42092c17700da25840ba892505da05e4428817b0ff6012402385c902d60cc42b1855b084610a40fe821d0bc204c408281250d8e1e4c3a38289051a24cc09481578b62183a092c04902ea05dc091c69b083501b60ba804900da043c09886ad029e0abc6b940b38b66183a036c17911b2049409484cf0dba02cc185817b103a05d44e8804902d605dc0368b710d02048a099c619244d01b60bc88d9024a04a426780b300da011c1988133028b165c30741338b921dfc5ba4125816601b4185817b103a05e446c8049008e17242bb832d02d61afc0928c010d2a165c1748b710256286401a8c3a824b012435f80b300da0c2c0bd881d02f223640ba89d1008e17240b5817708361b640928b710446048c3a385590f261b245ba412582ea05dc02480470dc2055c20d40b380da0c2c0bd881d02f223640ba89d10092011c2e4816b02ee0c54146828502522bec20d8545016618dc0988b690a4a132406586c902661e44025804d0ece29740fe84290bc22dc2059c17911b20a34094828914320c4c2bb832d02562dc4092813080db2dd40a281290c462da40bc88d9051a01b40bd881d01662974025821b0c420c2c02480470b9215dc2b9847b068e078c5a785550e590516310817b103a02cc52e821b024a2dc436d830b02f223640248577065a05ac34a86bf025616bc50c8b4f0512155418b406d8c4205ec40e80b314ba086c0928b71009605e446c8577065a05dc5ac806d028a04a409585cf143105160bd881d084602cc52e804b043618842bb85730c462da423d834124a902ce310817b103a15dc19681310166087c1118a1916e204ac094862502fa2bea059c1310a4a05ec40e817513a2011c2e4856d024a2dc42f08b59084601340a288df0ea602cc1ea806f00e60e7a0a2c17b103a011c098812516e217845ac804d02f2236419683270e2214d41288afa824b149436d817b103a05e446c817513a2012402385c90aee0cb40b58177028a10a409486950d7e165c43687750eee1dc40568125143208845a7841b099a15143af439f873a104c5b0430b85b22dd2175c6c908460772174c22308521d6a156c42910fa21b20a4c049054e011c37086210b9205d40bb841b02ea05dc48c82fb0a7205ec3fc87510aee0cb410a87310a2e1b043c3878f24961dc436186430d26165c43689630b62052449742a7808e1b8431080490b9215dc196817b02ea05dc0bc8113022a1fdc41f841b0d3e14dc177892b059a05cc3c3878f24961dc436186430d26165c43689270b620524488421d82ea05dc4c1810f13e5055e0a18156824b00d414480b7024a1d1a0abc577065a1a4c0bd881d02f223642d88a19029300d462186cb187d050e19886830c1d04a6024812916e504c6024817502ee0872094c17502ee1ce2054c04902ea05dc58989b90222254204ac03f077d0126023804918a20fac0bd817707d207bc0364049815204c402481430ae601141f681290c3a186402386e10afa0c7c193832d0662340c69685770d220254694874b0ae60fb41bb8149004e18ca0a4c37702ad0256682857307da34a4196832708fa12242428cdd1a22008c28983731a42480c65482510cde02520a1c04700921b842bb8573029218740a18479069d055e2178d21071a18ca0aac48514b5052609480488263011c02486e10b8204c41df8001000e1acc2bb856d065a05ec0ba8177064e0cc418f81790c3a18646828d031a5a05240778cdd0966096c2448b2312a6013440a4149863e0c9c19683311a0634a40ba817904e603c423e8a2f195104c602383db028504a63718046815304a4680804700921704198831f0262005c68586e9008231e410481f91a423404196817b0662305c0e781b501522012098c129008e01240988143802e342a098c5c10ada1ba41ed8041077249dc1a541299a2a04a41d181751a2a05ec198831f07e6082c1fe81428253345468083c30792342c094813106960e341fb8d1082630f0c1a58377071a0d6468841298252076c3b74129808e01241e185c10662183c2f340fd8c36128422940499a62341415880491a0a34a411e8245195102e60bd81750291012669880490172184c6828d2d05621b2c5bb40b9809202e469880fd025207cc098412982ea15b4094806f0e2a07fc5738ac90d9610542c78d2c82531884094817b02ea31e4050815702aa2b9a0abc56d03f60e7c38e8d0082ab1a6c3658d2d0b2234040fd8ae4826305dc69880b90c42012407e8129054e0ab40ab813105ce01bc0aa85530a8a26245f484c100960752173c331063e083a098c1751a6204c44fc415582aa055e198831f0c1e1634105415597f605ac198831f02f205544828be90446055c59f81a504150556698813186620c7c365820b0b2234b2094c0470b920cb40ba833102f2274446c8b770a8a0bec0948b71044610a409881550e2e237c3b880b50c1200d42f7859714322a940cd81ce8263) (q (ReplayFast.packedGroup 6 0x1d1c21184290436247449385e106c500ae0368049009604440ba8177008e00dc20d85370a3218840548751051a133c36e85c9066200ac0278215028a1dfa027c17502f61ffc0b589d30ec610a4092402b82ea05ec01587fe80970124036875102f605dc3fc802b02ea05dc0248047006e106c03689190a7205ec3fc862101521d4414684cf0dba17240b5804b009e258c0568311043624d42f0895b05d60852056c17702d61d440bd87f902ea246429c804f12c60bec05a87310245013e11184290169012e024812b00d900de054804900da1d4414684cf0dba05ec0b58177009614e408887f9006e258c1118429009e04ac05a404f82ee01b4024804b022205ec3fc802b0ea100de0bb806d0092012c088853901521d4426786dd008e17240ba816b025604a449780ad0aca1d7c3b388170ea61e440278935006e256c08281310429013e09581770b9208543b28126806f05ec0bb87f90aee086c02780b707ae00dc1a089590b660e6a082c12b0b9205dc2f081050d8e0852056c06d0092012c0888177025224bc0bd87f9084e25642d980ac8253011c024806d02ee02a43a8828d099e1b740ba8215025204c634c841a825304440bb817b0ff205ac3a88539025604a4211895b042a17840828035043e172409186c702821e3437581008257145c10a4129806a087c05ac1470aca205c05a412382f605dc3fc85c902d6156c211895b0bc2041410a87470f261b1a025c0a9009201b43a8828d008e15dc0bd817502ee15cc3ff89190246264c01a841b02561cc421184291396274c2f083630d5a0b540258c6d05e20fa423d89cc824705d40bd87ff0092011c0bb81230ec6086c1b185e11396108c095412380da05d40bb89190a3205ec3ff80a900921d4414684cf0dba011c2e4816b083614dc09489c902461cc409584230852272c4e985e105820d8c10a89a305aa1b1c17c8b3482570124036817502ee106c3988537123214640548751099e1b7402385c902d61d9c3c883d30429048e0ba817b0ffe05ac2cb85b3024504a601b8427024b06f42b24123855a274a056c3310c1d02a60368049008e17242bb832d02f605d40b5817702f2048c088851902261ffc42e89d5015a02a41108695025627242cb812513a6133436f886d0eea0b4c3b340a9815a01b40248123022205d408989d5066202a40ab876281531884091804900da044c088817513aa085416c8519008e1724364878f0ee21e1c925817708361cc429b80ad02f61ffc2bb832d01520c3436186430d26165c2d881250c12274a054c621024601240368113022205d410a82d90a32011c2e486c90f2605dc20d86d9015a05ac3a3812905ea02a2094c6d902ea05ac198831f0e8e0be41ba89a2815b01b40248123022205d408989d502f221740bd87ff0a32011c2e48177132600d405686210dc2106c10a873105b21b243c686eb0c0e273431b89b101923362056c04900da048c089817902ea044442e817b0ffe00d410f89d50f6a011c2e48577065a05dc34886950b12049405680b7009601341b189cb0bbe161c10a86570caa18640a7876b01e633f2056c17502f61ffc19685770d2a04942cb817910ba00d410f85730dee02b437587490eea181c30489cd13a616bc4e484cd03ed0496214842713a616bc4e4412380da012402385c90aee0cb40bd81770252052409286950246050c3a887f9026205cc214842712c616bc4ac417382f605dc3fc892f006a087c0b980b4826305ec0bb87f9125e00d410f828902ea246419685770d2a165c2e4806f027e01c4039893f12ba06fc0988962837f16242b68331063e16bc1088415182612b4145417382f605dc3fc892f006a087c0ba89190a720cb42bb86950b2e05ac2b986f7015a205c3a487750c12258c2d7895917f213341c485650682145423d895e82870cb42bb806d02921a542cb804902f605d40bb8179022a1fdc41f89110512087c01a8143124e16bc48d81730e4606fa0b9c17702f605d43fb842702f220fc266856d015a1d3405a838700de0d442008415123d050e0ba817902ee01240368115107e05ec3fb8035043e0a2402385c9026321b43928776824701240368129065a15dc0a486950b2e011c2e481230442050c0bd81770ea21fe44b1813112b1050e196857700da052434a85970092011c2e4817b02ea05dc0bc81150fee20fc493891b0263088c214886d099a00dc3ba80ad0e9a02dc00b8388825305d40bb8755022a24a2092c06d0aee0cb40a48690824701b42bb832d02ee048c4b281490255048e03680490aee0cb40ba8177022a24a4153812a80db01242bb832d02f605dc03689610ff6049410f8223126608740918129025616c40a18692824701b4092804902ee25840bd87fb044608740b9821f1266085c4a1831302ea24940bc8851063e133c091810101ae03643b08954824701b4092813102ee05ec3fd821b1272011c0248961044608742f089710a420c442e4870110aa048c3634147827e051c471810082e705dc0bd87fb043e24cc0bc8851066200dc059896c824b04940bb806d12c201240ba892505da05ec3fd81e30aa6048c20d81fd05d202d4379817324961e02174c17902ee21440bd802b0ff505ce091817700da258409882cd0db605d449282ed02f2214402385c90aee0cb40b586f5015a215418b8173051a) (ReplayFast.packedGroup 6 0x465a1f1c3f713310bb60a883e303de0bb405745978b2e1662311c233017d166600c85988c130ac48dd46078016294a302ca251fa517be12c91ce8bb3171443c45978032004c2cb40fb81f6038a2cbca251c5515660018bfe87eb142c01543a185ea094215ec58f0cc1086e18f8573064e0af410d43818b1e000c2ac437f84b6165a0fec2b51151064681880c31f9d022600c83a10b2602246ac8fe88113289400c83810742164c2c7858b0af607f400180071faa3f4c7ef81fb0bfe49cc0c883f309d60f041e184e5011210d41bb8bf483fb0e041d085930b1e162c0018fd51fa63f6c7ef81fb15ba1dbc1e383a50bfe2c7c0ec83f307ea076c27985f70112061c1bb837f04820dbc673847d1bda07f4218452f8a5a0f2629780b0874335641d080190bde00641e445cb85ce30421e4c0030792111c608831f0662048c10743c98b320f2400180130bfe172c0d98b2f06ee0dc41f984070dfa383a1d0c3811ab2172400180070682006430285ef0bb207142f7859900260f1c0018e3903720e845668b1e87430f1c1d084f300263902302c019002638d2301c5ff01110656377879a832306440ca81b304b2060c0ed92051ee918062e28cb0842b048c203821509d5130e3418660870300641c084c28aab004473b4381870200642aa85930b163fcc21685cf200917be0098e2c8aab00640618555002638a22aac019002638bc00980190006155460784470b9e38b22aac019070238e2267c185068a0942223cc11038a0614223818280a30a5c028438180320e04261c0131c6d0e0600c85550986164c00184cf1faa172c2ff81b30b4a0e0471544cf899e16660098e2e899f164c26744c38c02030c2618599144a3f022ccc58f144a180a261c0c30016158c2f780030bfe130c302842f1f8216647e74605800617fc26180c30016158c2f7860503662cbc1bb837107e617d43658ff90a32402a302c1850482085c301cfe92016179e0fd8aec8aab00642f385930186000c2ff84c30aaa06140d781ad052e2dba2aac59303662cbc1bb838106e2155471a45fd89f20acc09f811a8bcf030c00185e7078e17f4300c41b1faa173c7e945fd87460e941f984e509f217bc30e85ff01120ddc1b8857b0d5117be8068ffb0b9e3f422f3cfc72002173c7f745d9830a060c1a281af035a0a5c11281f1060632dc0f545cf84ae32aa2e6c63f0c72156e14d824a8617171418545598ab2012c2ad80f70aa218aa2e5c1850a2a06ba2ccc2b32375165e8268257214d159612d92648ac717144c844c38c361284261455fa086030c862455b81ee156404c804a8ab309b4256821f035e0ca4079453187fa14c22aac3f315b9154e15781388a7328b459745378816016229ac4a708160382261c4c306e514c6100927289ff10ac09b430b8616141427f80588a330abc8ca430b87820c2c1df45178cde12242cc451584a62d7a267c00309930abc26444c1878213041de44c987122b340ec44c386ee1684336866089830ea415f830f022512e624a837288eb41bc061914488c341ac061914288b30a5434a4449a162030c81f4119a006030c7e040d181a20462217cfbf01863fc2216cbc9205510a686b80c32095109e86980c3208d108e81680c31f95108686a80c32091106e7ee80c31f790ffe79380c31ded0fee157919a87e30fc400b80151f850fc677c80191db10fae1f58017002a405a1f5cf3500323bc21f0c2b123710b4612282d0847307e411c43d7a05a004475d43d58bfe1bf21e9c40106b90f2e86082af22550f260098e38873f035c0624389855e075a1c3c56708190596183816486f3121c1ad437580ca01a42988860866b152456f43179ea2004470e431588fa044a189c37708fa0442188c20f065d0c3625183728617101410e42fb85361a5217cc17702f6019213fc37904fd0bd619282e305c20bc605f806485df00647a842ed912a01aa0e3c31d0656071c30242eb85fa0152174c1b1149e06b213dc27b00d10b5617e82d485cb19bc2cc42d98572487c16ac2ff065d0b4e12d823a85a30abc11e42cd8ace15a423d42cb95ea26bc06d88ae855b0ab44da80d9116d0ab606f80dd10b10a9e03382e500d10a3622784530a4e11ea145c48f071e0442141cc0b002231c213fc37b1c41098e15882af1eed098615a919484bb00941c7849706e5088e293852d077d08861ae83f311ae0f02076c507026203b41e0421f895a00941b9421d87c2016210dc50d0055085e159823c842b0c3c1e0414b8456052a0fec5370f1500de13f803683ef00fc39340eb804203aa0f1c3390da902ee23a80ba837f0ce421041bd86720fea0c9c3cb0779042e36e810a83170a4425c417387b61aea0b5c58905a1053e2c482ca8293170c374414787221af20a2c0c31025050e01f86ce828300fc22441318b8a0a0a095c1e103a904a629283d28097008c025412789b61be2092c0250ca1048e020865c8227164c19a41118b260a2a082c339085902de26a825c816b0a840c940ad8046098a054c4e508fa114a036c33b2431013e246835a8097164413681b080930a64128404783de060a01bc2f909860374325818b0202098448086fe805705d40bb8049083602a4024806d0056044c0ba817902ee045441f828d099e05ec3fb86dd008e17240b5869f0a6e0bbc4958517059a1b1c3c887930ece)))) (q (q (ReplayFast.packedGroup 6 0x30ac016880c85930cc43078577073215b42068c8d1816325464c8c8906fa0b221fac57707320cc418f820f0012161c91385b30696082c33f871f190902e603f826f0b2205ec0ba83270662007c04e80b9007a1cc409981f085770c9c18f82b9005601fc13782770942044c1f984e5074e0aea090c61b0c320482173c02702ea05e41c084ad01e109be39882770c3a0b9c1938331063e09bc01e82b903e20ab62e086aa84df09dc30e833f00fe0b9c00f832d02f605d40bb832706620c7c0bc871d013a0ae42c9812504de0fcc015922704e6111421f81f1035e019c379817d078611ec15683a31abe33041228dbc84df007c19383310676164c8d0826e858715b420781750e4a0b0c59580d913d10c4638b8cee8417082c2df8d7885cf01fc17383110e56008c8e68276862301fc1968331063e09cc18883f488f70e8c67743f5863e0cc4107831f065a09cc03f867707ea15dc1cc856d096e0c7c196827308f631d46058c811942325412d848d06fa2c6a23dc47b07f230ac397c7411b6d19de0e2858d035511ee2b6840f0aee12dc23d831f065a09cc3a08d6919e21f646eb447b863e0cb41398c1f18261f6461f43f58ada103c18f832d04e6356c6448daf19d61c9412d81ff15190b9e03f832d064e0cc418f80010e5e0b9c60883f5182609cc63a8677065e1d0467543f584ee00040bc8175000e03c423e807f0dc2094c1738c1107ea15dc2b68125081e0e643a2847b17761d1a23dc57700023044092839902f205d400380f108fa1d1c288800102f205d400380f10dc20cb41938251030a067c23d47478aee0e64105867f192a1c2c642447b801215dc2b9847b08720d2c2d985868e8b15dc1cc8c890cfe16fc6bc851108de36ac5248cbc8e87304c0088ca687eb0cc418f820f19021cbc672807f183e00046088d690e820fd46ad47418aee15b41a8837d081e0e6433f472f865a0c7c06b82730e5e1ce660f801119651cbe3978c3f00223352397c25b00fe1cbc39c823f055e344239cc331063e0c42397c0d70aee15b40bd817506a2103c25b82830e720fe46e0825b091a1cba39cc57701ae15b41a884b70cea1f64696472d802a301a105c5bf1b160df4611407f80fe076c369820a8e4b100439a8d9c841705ec0ba856d081a0cc418f820b01420a0a2eeccbd0022309a2d9c3270662016c2ef81f08b4f030c13b45099b2e363c27f8d8485771cb4615407f863e15b403f857d0af60c9c2b982b900561aac28741218ada15cc28482ba80ff01fc198831f04160cec2b6817b02ea0c9c2b982b90056143c285861d244e07c42d3803d0241169e63e8c810a3231e2259c72519720044611407f80fe1cc2137d22703e101fe2b6806f082601fc07b832d063e09bc25984a104ed12ce30c926880ff15b40378413067615dc196832706620fd403f860f196a162c2ee85870e62185430e84b306da16cc8df43f5824a09de2b683270ae60c7c1fa407f863e15b40ff806f08260cc4105832d02ea05e413b807f113e269c54680d919f2338412c8ce480ff0cb418f827702f605d41fe807f1b82169c54d403582f605e444f880d006a281233ac13f02ea19d44de47278aee01b4393473782f605dc00380668e6b0fdc1fe8c888e671cc42b685730c3a142c38a47318ada15cc28782ba8e5b004466043f585720fd2395c0230aee15b40ba81790676002c19f86e101e209b425747278b1a0e62338c17b02ea19c2391c00f189519fe0bd81750cfd0aee0158327063e0aea38fc5bf066218441a08577072a1c7c39186fb192a10046d145bf8b7e30cc1bd8da28e4b004c00c8c0e8e470d042bb83950b7e17fc37d8ab30be62e7233fc7370cfe202c03b88008cff05ec0ba867e8e3f15b420a83410aee0e5464c8c371b4e0dec20086fa8e3b15b40bd8175003e103404e4717a45631d238ac327063e1c4e15c802a8e2308b40e74709871a073a37fc52d08f11bf608286928df31bd40d8830700a91bde0c282d7030d17ee20085fa8deb06bc11381b0846708cc06046f382fa18fa378c5af0c1d1bbe18280f524f91ba61168a3488db11b436e42eb851e0baa372c01f0b221b8e1028a44859709b401181ae855b0ab416544b58b22164c25a46e1804603ba286c2550a1908de1928860817b08dc05e46df8c2e000c35f844e8dbb185c22846d58d06184c2c881a30cc508ae181822b00a91b460e281848d9f137c34746c98c2a18fc31c84df05361a4a363c61708de113a362c52709a2151c02c46bf8d7e1442187c30f07b2017c1e046bf869e0c3c22846bb87ba0d2a359c2b11cd91ac600b8013003237d22aec0210ab9071e2c681c68ac70cf42b1421580820852076c5c501d9078e0f1834e8c6716443194535804214d20b9c5c302e509762c5825c843f163c10f469f867a0084526469d8b26132234dc33b14851a665af81868c030cf430046818c2a1704036467d8ad2142a16ec2dd057119b626983948cbb0cf42c685d88c4f001431342c5867a0b12109c4070425193e309864e8caf171400580030cae1562176c00705d9195e31381c50b1a02b4193818510f2094232acb5f0c7d111e62184468ca30ac450b445f838a117a325c185030e070c0f5463384d2081c0d845bd8b7a08d43064447888e3afa314c0192041189e2c684468c4b184c34186388ab316342ac4599890e) (ReplayFast.packedGroup 6 0x33c079871301461442067c0d3018e00d409280c30ada0cb40bd8175064e15cc18f817904e2129430d84530d8e03c4287801d019e04240268374821315cc21240cf866215b42078577065a170408486b90d2a183c06740d3818e00d4061817502f2034c252861b08a61b1c078801d024208061ed834a82430cb430d817702f613c42bb833106960ea41d786b90c221a5406740d3818e00d41968175064e0c7c0bc827101e61c4c21b8510819f0b2416c8331063e084420082bb00221c8a063c03501860cfc429403584de033c0698035018e0d442bb832d064e15cc198859708f2094421f85890c1e080422e824506222c1c6858d210bfe0d3c0908d24840315cc2bb8479013632e2090c3db04ed042e2788276819f031c01a85770ae6165c23c8cd11b260d3c1e180cf16a236f2067c17b02ee13c406740d3806a031c1a885770ada05d42b98179095e03cc129847901a60fcc13785970216379c6c98485161e1442085c5730aee11e42b6823f14920a8c65c802b24920d3a069c0c706a20b9c069817902ea15dc2b684af01e60fd410d8657018e0d440bc81750aee15b425780f30ae6094c285835281a7031c01a80d7064e0cb412885730aee11e4348835102f605d40bb831f02f20ae40908393041608044e48b4d1696256440c8b53119e2be42a1841d0a3e034c08542018b2e0abc68541218ae615dc23c835101370e642884035818e086c04d817902ea00d4079847d043e03bc1ad81210b12001c0bd817506ca0df41ae83f3013a08021b2c47b1865087e0bc8175006a03cc23e809b018e0d442bb856d00460074222841507320b241ae85090403100460540358136087c06383510aee15b4198831f04da080400e84450746084420a83990c1e0b2401a82d885930cc4307832d039e0c7c23b42018136087c0ba81790402001c078865f0745080619882010c1e026c164821e8403026c10f80c706a215dc1648399040219c412983510ada10341a583a906a70e0c0154201843e026c10082c9843616241644201865a026c1368331039e15dc0638351073215b418f8211082a116c063820105b3302c1be8c948403031c33483510ada1054198831f013609b4108821f0aee0e6410d803502420b642884035865a09b419881cf0aee0d441cc865907a60d4c15d837d006a08046a442bb865a0cc40e78c331836080450288251595026e10f821b0c2a031c1a885770ada05ec0ba833102f212bc17380f300460fd41d18007057615ec0d2860f01361c9c1b286690a1230fc4ca8c0a8a130df423dc01119950d961a8856d082a15dc257867f1922328424286fb172217b45ca421f8436031c1a885770ada05d40bc821f06ca0fd433c4365818e0d442bb856d065a0cc418f844507260d94011801d0416073c307841508ef084422dc67f18fa302c64a81b5144e280c2f88a2086cb05d40bc821b043e03bc078865f06c911162c4843f84360d963008276843f031c1a8821f05760b9c2c4812085cf15dc2b6832d02ea0c7c0bc84af04e203ca15dc65d0b4d087e2bb80c70c2a0d442b6832d02ea05e410f84af0d2603cc28a863a843f0d440bc85770726082c2b98477065a05dc19881210b22165c0e78cb91b16308c69c81b5126221ec0658a22818f031c17385970436177415d858f043e12b4164860706ee363c1b281b3087e2cbc6c5443f8d06224a1b2c58f000615dc19884410c1a053a15dc5dd04de031c1968175063e05e415d827101e611f421f83a306ca295a21fc5970576365c68591d51a710aee10d8615057601b21fac5770ada0cb40ba831f02f212bc138802301e10b9e2ee80c70676009433d859305ce0fd410d8681087e17642848d7e887f00940ba817901de094c00c91d919510fd62c983a285b3115416c43a38592086a16cc17502f2232407840c78aee0cb4193857308f209440638cbd19a20cb41988597197214440c2812306ee06cc0e78ccb05ce33fc66a4123871a1442067c01518cd0326129823a818f0c9c19682510ae615dc23c826f02ee05e40648d29048a11744a580c7116903262b9857708f209bc0ba8327063e05e41d182451b56033c06480d310ca043c15c88d4819f09142b9857708f205dc0bc80cf019a2132067c327065a09442b9857708f215b40bd817502ee0cc40bc845b019e364c3f4883f069e14440c2870905b2214428583a90246212c0398c9c85b305e40bb8175107e0c9c08a82d90ea10e8e193832d04a215cc2bb8479062211740088c3a862305d40bb894b1366043c11e426f84de331a164ca290577171413b421b8ada086a137c011185d048630085a6817305d40bc80ef00020be4008872c80ff0f340f0864c809b0aec03f826f0b2215b40bd8177064e0cc418f840d0172083c18880010006001402681c50cee04843988277244e07c430680670b721a9432d89fd089d0136198831f0ada0aec20680b9041e15dc1cc804d0cfe082c1a583c3245630ac3978d9c809b15dc15d83990ada103405c817b02ee32346058c9519120b2439a837d03de0e8c411896b009a311a188c331063e15b415d840d0172083c03f8c1107ea0c4439843f58662183c2bb83990672082c3e687bd0be21f4a188c07f04de164415d856d081a02e4198831f041e304409083f500960c9c913800d03e21cdc1e1831105921c940bd922b03fe)) (q (ReplayFast.packedGroup 6 0x3464829444389b6110a334c37d009d199e01387048c2309cc02a8231029d149601184e68247162c1c685b709b6048a291c18d069d14861c6861082cb48cc0ba85e2813f02740b2809e8a3f001c175451d919a037c438451ba01628947f244e389c6146c28e851f12e9146e271896f0a4a2ea2271c51b0a42148c4c04039807200ec3ce441f8f661e7c03887b88687107c28d83428543138c15086928be717cc41740ff819603fa32fc3f71421197636786bd0d1d0dd635d837523c9196e30a863e8cb318542e086a88caf11bc36e464b827e086a14bc6f503620a5c1d14647808203b2319c45308a218ae24d862788d60162295c3d9080a06342c784b900b1019e033852b00d10aa62c782a88957184c3418667093212ac02c461186e614241b8448186f20ddc55784808c0f007450545f78afa06bc0c281ad0346060a2f8c01f0c65131e10384c68bd30fe48d545dd8562075a2e8c591038609940d545cb8382060a2dfce2b099238ba2d9c6b10b6638c40078ee08b6700540088dfe8b5b09cc2d3c31904a115de00b85739be60044763456da1b2435409b90d08ac30d94070407d808201f22aec58f0942114c140c44f01c21524293857100b103fe14080dd01fd150e105829e843f00fc10f42bb85b60aea29ec4df0d2114de2c5860d0b7114262a6809689e30e342c584a10c360dcc1b6800302460c3c22944e984e24902148c03f01d906fe17e8187030a0a440df44c38b12130a248c4a9080a0dba1bac5c504360d1c28283be834b186c228844f09f6124402c41a3834606941ba44dd8b261e92262c26504d207aa113c18706aa089c1d144c184b22eca15fc2bf04120442259c26d009618ac07c447ba18600fc785414d8466053223bc4c704ce0c1c370445b8a0e1142222c14307ba0fcc35144378a7a10da0abc23502ad0d7e269835f0731089618c8325041d077694182250632083a0cac549082505be0ca83531f7d04a60b7852503ba04a2059c23501650d0e26283430e51110e1c88510887f0e5420586cc886f191436144258a96059a20ec10d00b20a4c2a680f8882f14b402c440f8c36127422943f5837603e21d1c2db05fe01521c1c0270b2606b43d2818503060dd618180508407080c0a4805d04010d968f282c302850d861ee817a859311bc164435d89be01621a9c25b24dd0d368d6905c8553129c070419584ae09647e741538552151415782b102a606543614335855e0ac487643318dde059a196c32d1e620abc789432d856a0ac478443278a921b3218fc1130623152402c430f8a92149c186c46700b10c2e003800101c215f4227412181e203e426e812085f3009418642f38bfe17da178c44f066a114a175c61708de00aa173c33f0c3a489a16cc4d1095d0b5e86d82b1216109e613c8a588057113c01586be80a300ac028422b805608aa164c02b0dbd0b0e01586c4857700ac17542b780561bda141c02b061d09de01586f884e300ac313426f8056192a123c02b098108be0158536843f00ac18540ed805603b210ec02b0439086e01586ec83ef00ac0fb4211805615720f5c02b03d5082e015856083c700ac0f1420980560d320dfc02b05ad06f601581be832700ac0de418d80560bca0bdc02b0325029e01580a6812f00ac04b40938056024a040c02b0101018e015806280bf00ac02f41798056105a02ec02b00b90166015805880ab00ac02a417787b60004001820324f20d2a0bac2310c1d05ce030822e827f01040b9412581e20486149810c82171704265410986c20d2a067c64712a5031e2e283210a0e001c1e040b98c3a112a026c3f7114900d6250811280570424259817702f613c402682f9007a0a0c08484b302ee05ec278804d05f200f42b68331063e042c015820908260482015c10902f605dc25984f1009a0be40008007007a031c08580350306033c015856d082604940cf85d10b261c94161867501723442092c109096605dc0bd84f1009a0be4000803d000e031c085803500560c7c198820f03620cb41394035896605ec0bb84f10e6600d42b6832d064e0cc418f8413041e04842c881b104a211bc363865b0c71048606781751a8634041fe813f03fe269a085c109096605dc0bd84f1009a060c0d99200818f12cc06381098212003c00a8c0e8213312c0088c0681a7170c2f440cf80561d0a01ac17702f613c401a40c782f605dc08540b9805633742468d2c81470ff44cc4035809a061a015c739006a04942ee84b3006a030c05181250aee0cb40ba831f02f20e64063828300561c5421b80f301e200040118271087a15dc1cc86b9068e05ec0bb8067064e0cb423782510ada0cc405c8adf0b8613a205cc3770a0e1c941ac402b806a030c01580350186091c2bb812501460e64063833f0ada0cb40ba81770ae60cc418f8179019e09c41a780f301de063422180010172143c02682f107de17042d68182817305d40bc80ef000205ec0bb8327066213c410181f101721c8c60740cf8aee00d409280a30732008c2e580c7806a030c19f856d065a05d42b9831f02f2007407880ef094a09c42c68a0b019e00ac22180c700820d3c287922707dd00ae193831f00560adc22840cf82ea00d40bc80c3003a03c418f8327086e1c4a051c0350186028c0bc8175000203c407782530a2210dc1a940a382ea0c9c18f817901a6) (q (ReplayFast.packedGroup 6 0x14e630b85cc842b2e8c02c416d8b8a0084020807d080e08542a3859b02da077a039c4a700e514d62c5838d05ed14ce1c68bba8507147c5bc82831775077e04f80c103be0c7468d452787b20162290c58b05cd14762a3854d0771146e5d58058892f13ac294807c82db0094203816d092e0dba285c38b004a016411784a902b601d40784497892e016227dc62f156a33fa002c46f0009138e76e80111bf513561f28baa8987187402c8081093e114a25fc145094615f40b1438f88020d62161c58b071e0dca0f1c2c303c50c061808f4c897b165c72480111f850e6e2b4854707360db225dc0171de50b7628082dc87970f2c15a82b1215512e60078ed2896738640078ecc8963165c750412f9fca006485f410f86c6043c09741f99c2e07e473744af82c612a402c438f871e016217ac00700aa0bd413744ab8382070c02a44958382070c04e826e829301041ed867902920d3c12a864b08f10a5605b82950a7a0dca189ccff062620da248c6150c75119628886ff06950e8e1d190b9216213cc857445b8306076c2ee42238446136402c42a1804e0a821dac01d014907de26984b0829715ec0e4868b0b72160c2c083370ba2052c1634109867a1c3a043c003000e0f748f281f7010e04242b88407080a0f2402c41f7800607dc2bd83b50ac110fe00391e50d7610d62cd822309b2107e20480588553000c1e6800706e20aa40c6805904aa0eea20bc2b502710fc62e28a2887db0e2c247837287d30ad446143df802239921e6c38b09710ea614e85a887470e8c8a484f922710e8e27a84f722810e4e80280151e510dfe11d825306eb06c40d781f3036614e4939434380223a52188c1e107990c060088e1885ef16f42db42dd89f601620e6c0db039a072c02a42c18002001c07a4169860a05a2080c101068e27f4010843e855b09b42ab42a18a4e15c418f4289838a1e9213ec48f025a195a118c023096505e62c98a30807705e401d42298b1212aa0fac03f06e907a614785ac82f3035c1bf41738c26130a0b6c0250921055e30e845a826b007c371412d8a520c42080c4d9082d03fe2c7853481bf16240d786d50355036e127864e81b30fa40f780ca819f0b0433340cb83060d2c05985ea818f000c05ec58b0a4101de2c4816b0d0616f203ac003000e115a039c49500b101c67f2902709ea40c2031d06f04b2425201dd03d04b2413201cc25f22ad00de7ff80111d0900260408b66800b00240ab86150c72001411886f08013055c00285e1069207bc2d9400582ae17042f18659000a002409686150c721a3402c85050b0e16ac0f785110071002630a86390cb60a6c01b86930ade1b242e085e302ae19640f78009075204a45dd83ec801318540ab85c10d56002403186150cb618e414d81570b82178c01b855b0d261aac32c86c903de268427282a105c2172434b805505760c0407985110076031c1f884bb019e01c403984351e4e047c80140739a6e42c2038c25b0ca9018e30a865b0c720a6c0ab85c10bc600dc2ad86ab13420a8417081db00c6002402a82bb060203cc826838920e1018e2e086150d5618e432d80370ab60a842f181570012170430a86ab0cb2035c13e865b02ae0aec06781ef02e6170430a86ab0cb618e414d83a30cb209f4050851b00e23b5c08f8f74806f17042f186150c721a1432c80630cb6185431c85c10bc61a1403a80730cb2140c3558547006e163c0ab86150cb214a4379804701360fb203ac3df00b2141432c407180ee032c038407383ce055a004c31d05b9001632d81570c2a18e42bf833d06760ce419f800900e60ab4002847d006e07a42d9403b8ade0fb201bc29b0c2a0aec32c866b0d2615bc33e400582ae001418082dc800b185432d863902ae0b842e081ef007604d42f18231057607d4002800b0c2a18e431080ef00ea00dc3ed87b101961ea201dc1ef06720cf411440398a520fb201bc7b70fae1f743ed87d10fbe05b42a286db0685002630a85c10d56055c1c985e10cb60b8430a86390b62011c09a84e3053608c402a85af0d1a189419f800b067a1724310869706020aec17f865909ca02f428585330a8e15240bc81f5001202fc01b86c10f0e1e3446e86eb00721edc3df87c50f4200ec3d440bd867e002c19d833d0536159c1c384af001205e405e80b5006e1b043c3878d11ba1bac01c87b70f7e1f143d087df0f52151401dc0d905ed00e601c87cf0f5e1f0c3d384bd01fd00e619d833d097e036c06f8077083e00ec1448100806f1f543f387c10f761f1c3ee87ab007200da1c9c61502ae0ce419e85c10bc61bcc023822987da04b62948658813b093c02a4009800a0024052809d04520e8a03ac33f0676135438c865880e7137c1c94071825a01cc4f38071158901ce0398075135104b641585f3101d01de09687f10fd601dc3f740df9eca46a47b140cf819e119406f80dd107d12ee25d84df01b504a629485492491036e06d80df01ba218c42f883f0a7621ba06dc4650d4614fc06d851d117622fc46586d9083204a2351c9bd1376271429dc53b08321b6c09441578c2a18e42e085e502ae060a33fc2db243d19ee2c784a106d919e61ed820109b20d3a284c3fd178a498226dc0030a120dca1aec4a1080a163c02c835d09b60dcc00181a4879b0f340dc459d83fe16722e9c5ff0ba519d630d84528ce3) (ReplayFast.packedGroup 6 0xddc1c986e90b260e0467f8e8f001e3cb2374c6c11d211b8e737800f1e291b86741800f1e4517f62b28e0d002a39022b2c00f00223bc2236c5cf08da15942fe80d90d8a1b542c98383070206cc36f8ec5002240ea36fc6df00223afc1878ec28dbf40dc18790388dab3a040088ffa8bfb17f42c9865707060afc1c081b306ee1afc3608ec48bfb3a040078f208acb11b42b280d90d8a1b541c182bf03660ddc2fe86dd8db600447338b2f1cc91b6e7f08b2f1fbd1b5636a86d99cfe00447fc46d584b6234c367cfd30d9b004472c46c5817a0b2422145658aca164c32b8383057e0e040d983770d7e1b0e3608e0b002a38fa360c00f00223bba35fc6bf0d8200547038cff1c111b0671c8cff1c791afe00780111dda0c3c77445658aca1af673f800f1e3d1ae672c800f1e0d15ae27180150a73003c716446d88da13062cb85388963441c00c8ff888db11b4258801100264052236c25b11a6107620e85971cb9107600880131fad0c3e12d831285373d847b58f69098238420e8c46f092e11b40e8829a84bf3e3412f8bb2832b0614388818682ff0e7493084e502fe15f40a2417f81860652083c0250186128c083857d08a60c3c0154107804a030c251817f020e0fb42b58551083907e60c286e9030d027e12f80d703122bb404f8bb303f1125e2368380820f009406184a307da0cc408384970219110e2218122858715bc2b4848f058514e67518011202d0d361a68f5e85e314e4178464983c21b4a316c0270b2606c40d6825303660c4a187c30f08ce12fc092451d888215a4209421f8186087a256c6490c590dd6233851c8553009c1ba411d8b1e12b2087c11d021d09f62c782a8839309f43634179804e05e20b6c1c90d1d024e063809280fb01f40b646918b261ae2315c59706011826233862a8203136408043278a8e0c9a2aec61b0ab9034e1ed80d286cf0cec1b3453587b20d3a150c59305410f362c783cc8513163414442cb8b220b2a0b2c5c102c911b6164846c8247162c09185350c1a0cac3484195894606540b141fd89f207f22bace9b0022404a244c5c700d907263488bcb03921372236c5130d5e126c20940d58912035421844258c3a051427e82a6878344bc061906486db005479b40a78b1611b40538280864b004480042a788ce121a10fc61d004a05142518503089e0cc4090870706361092049c58b0c3a0e34049846706d904c684284f120e9027e8358af32299017e30e85070b8a001c09883c1013e0f64225805f0a21017602e86ba82db0f7401f816d064a02fc153416d807e05b410f45058b1e1802110c485044113ae0f081b8892f0c6c0b34237816208dc05f409f8a5a0f6c283860880c3018404f416d8ade0f7443080b080fb171403e8505092e101c275802102da06341b7443586ee33fa04ac4350aea0f742cd805d012910d601f8575086a4792141c2830a89181e79d80152039130e0618606890f030c261437f804e0dfa10cc487043111fe158926508fe076235cc02709e212b2359c64d1ccd1ac67f386a9802239b2353ce5b00223f52352c01f14151a8e24482188a6714cc1c046939cd600447f243ab8c3a08c218ac3ab062a0862048c33b04da0242336c4a50cd91a361fb83aa8cfb086c31c464d87ee467a2f0c5e10d0a22c229cc3810942186c1cdc39b089d12b61c084a10c360fb422c445186fa120a1cdc46708b10bc6250861b01fa0bc4227839b15bd0f16250817286d70924541836a82471a9c8ee812317410e0629c812c86e30ce4913428180420dc41b94231804a128c0a280c3050107de07783c501e903de10585e481230cbc013838101ee12b4228800d01221544118409783ee025a18ac3f3062913b60d9866709ba07cc12984ec8c6311542c241cd8c9a1ad41e18630829f121455040db81b6073402a860b029d052e2c8861b067e161c0e284e7029606141a282c904a119b62c8861b04da19aa32dc66d058d1786237809a825b0b242a28b7907da04b40704539894211bc29c43718bc20dc232bc02709cd195673080111fb5192e242883688db13f423646278e7e2de2304c61d050e0fba2f9c4a3018611322f5c6830731178e0088fce8bc3123c11745bd855e1aca20ec41d01e116de304908686630cc407845b1860a10922a5c54b0b5b0ac415790e88a97455415a90b4859b06e45078b2e832b104c0ca82cc88b3198422c866a897f030c251817f097e15f42a58627089d0a4e25180c3004a0492083c10d020e0a4c2d6450188e24792228c4ad01f1069630d81a50a0211422d7c34b069e139c28dc4d907310eee28d83ba893f030c24f801d02b604822d6c0c323e116ae01f82028acf159c2b484788a3b11ac16e8059077e1474003845286db18ac00482f106d9146e233838b06910eee2d583bb080a146a2d5c53b0af616041a7846708d6158402c8453080a000c07045578aae13aa092c12501f116a6061801d0241160e04080b8853715f42bf8693053618fa2bfc57d0c71158623382dc8ab701f42abc57b042515262a482af056a44da2a4d0ad0562433a170cd7d05c207c22a2c46f0c2e112a166c453089a185c166435d8b1e186c1ae86608887110c29a453fa44a173229dc49b091e149c315834e87770b741dc4367807e021c00683670d7508b61168a1c843b021c08441df80820b741dd821d03bd))))) (q (q (q (ReplayFast.packedGroup 6 0x5148358ac31c8d051601a812f0dde179c375412f825e32b42e78519209904be01a812f0263289481e412f806a1b645df86ce824735648284093812600d46764093812600d4091904d0a32417a091c035195a19c2049c035012503f636582ce8127024c2588519025d024e2f38092814f08d414f4093977e323a01ac0a7028a00d2044c3e5024500d604480350d4d02260448593014e0e0401a8093208e4134827904b056203f2049c0890b26029c1c08025004200d41c181b30d26164c23f90e3061e43aa044c0350b261874049813101120dc41c0904b207e411c7de81df2091022609880350c3a164c01280210676410491390490112468425d4131806a024c30e8593014e0dc40988383057e42cc85a816d83662f82098c59307020e0c15f81b306ee1b6c09890e1165e439a098c25b0262292486f4131965e0c3c8724093804a00840e3828b0a42024c01240a7806a1072049c1c50ab214dc053816c806b04c4049803503a2419c83881fd20e5074601280210d39024e09880350b260094010861d03a2024c1b88381099241c4835906d20de18b415481970705077e122837e83a304c401a84bc8263164c0128021080e084c247849b03bd00d62c98025004200d40988533028a074434e86ea83a32efc1c182bf03660ddc0e88cff229e07f489d41d1a2b207f489e41458b26009401083ed0a6605b41c6828109aa0bda098c035004a0084049869d053500d60988597004a00842c9803482632efc3704035899244a2012c025006a08c41dd83dd0ae504b60dc8fb8804b04b41188035028a0eec29d821f004a04c485b909915e640fa098c12d006a08c40a2853b07760f7410f80250076473c35c412d846200d429d83bb07ba087c096813104c21b8a098c2b3027104b601a82310a760eec1ee812d0bf9041e0078e4681c303843fa916d24e645c2070d16f24e645ca01ac035062e00d41a9810701c2419c0708353020e0d0401a81d1026242142c783811f8e1954168908283a303841a98107006a07442db90570b26195c1c182bf070241fc0d9837719fe420a0e8c0e106a6041c01a81d10bde415a0e8c03501c20d4c083809320fe187419d859307060afc91381b306ee2cbc840417f9d6e004481440e186a60d740bf803501c22bcc01a835303a243cc2c9865707060afc24b913b03660ddc67f913c83a30d740e8803504b608fc15882f883a30d4c0bf81d086bb00d411c835306ba173c01a839b21e61a4489f439b806a0e16512865486bb2bcc1ae803506a6190c049829b21e50d7612d823b84760904055818686a700d42cb8e9700224042186c0171e810be68c68a49205108e61928e86834b44840098e86828b14ec1dd83d906ba09f433d83470349038675a8011204d00961dd853b018600942be81450ac2113a012c0250186038417c83ad24f1087e0888113080a0632096c05f064103f643a862c813f14f42dc408189f20fa201ac0810942163c04f861d073a00d43708093023a04b4001839a806b0e7404f80810942187401a8093023a000c07e844f0a0613f41864035813e02042c783ab073a12f431583850942163c01386570a3a00d2040c0810de6020404f821f047211b21a6c0111c8d08e61ce809f0462024c040829b01b208e40088e8d1d1639bc2988e168537164c1c182bf0dd630e41c086f084733d2c8058af31fd1020604f821f01020e4c04f8231043e020411c839d012603641a6919d053508e61ce80930c3a164c1c182bf06e206cc1bb8a250db9020604f8231073a024c04086c306a615cc27880150472138a278c5cf098314e476e43538b260e0c15f838103660ddc35f40818462020406c835309e2004426044f19c2a1464709435386a600442e791ad1cf5020604f82310c3a164c01383ed070607040e180810c660bd416a86ac89833d247ac91d51e8d0d4e1a98553239e3f4a118c62b0dc2154c20e409f873a027c0bf858f0c3608c425e84c10dc2107446988a504ae0fcc01a82f0870b08e4178c597070905fe30d84a10b1e13c409682f100060f3422c409f813e0e74083862b013e0e74083817f013d1b7e2cb86c59ce2003c78b425f855e076204fc09f04be178e70880111e89097e2f1809f0dbe15cc06c86c50b9e3e4412f8e168ae715cc00a800f1c1d1b7e2f1809f073a1bdc06c8ba30d8a07443828593004e0e0c15f83ed03660ddc02c849b02260fcc36e86df0e13385c0088f4a8dbf229436f8fba8e0b027c70a8f831f023de4008825b11a63f4a37bc5e3013e1bdc36087051d9600547a54705857e0ddc1c181b30b26195c1c086be8d831b0471246f79c2a003c76445e3813e18aa2bbcf850026385a259c577096511b672380111f81027e8ce846d013e0e7425e80d90d8a074437b85e31ca91bde37a8383057e06cc1bb8fc919fe394c0088fcc8deb39140088fbe88db027c1c9c393002200546fb43939c52003c76c41b59c8a003c77a409f88da0e4c37a86f701b21b1404f8e91229a06d490046f788da1bdc37c46fb8b2e3a0a37cd12900263a4237bcaf307251bd623686f3a41e37f400a8e2e872711b41ce83930dc2036436281d118721bac3778383057e1bc60d9837719fe3a3c00890088ddf39bc376c0111fd11bae748801120151ba600890048dc3165c74180111ff90e4e2cb86e10dc6195c1c182bf0366) (ReplayFast.packedGroup 6 0xfd214ec299053a061220fc24105a50d26525849507990b6e1ed846706910ae600a8f1883f3007c0fc822705b619fc15c81a9029b05640a643bf8316099c10540098c3a002422743bd9496082c0c18187049e12aa1dac4790dfe09541dc42279402089c0c143659cf2003c78e4309861203646fd80151c590c2606c82758022130212bc3c5036909361df8463077907d62c7833b0ead074e78d800f1ced057e27984a48287074c0864083849a072c01f81f507ba479428084730e0e086c20f815f02860d9402980670106095c1da408384ea031418480830211140e0088e8880d300fc1ee862300d113f601f83dd23ca11cc05844698c261a142348638861b3e340dc8f8e84d70c0c33141eb83d605ca0cac61309fa06520f5c49d0619072e12681eb079a061c0e5809c814f1704173804703de029c2f2422984d608a227ec6870c7513e60078e3889e30a740c044df9bfa114479444db80223a32109c0250425097612e838d08c913568f2846706ea107c2b08142899f0cfc267440b88163032267c0c3097f00748d044bb9f8e0044726440b865635f40ca4367830e06140ca83231a7d0bb624b8eea85bf102c16f42d980220d9a0a0c59f05b21442031c2ed00c60504023869b0c4512de337918489630cf42e18586879338cc1b3c00f1dc508d611a834a85f7041417d4213807e47941b3809507ba1aec91782130791129627b865489473a94250c01120310da61b4849b9c0600447724497802a003c71d422d802a3d420fcc187045a061209dc1f905c604ea1b4c015001e38d209dc36902760d3a22cc459091f0054247445988b23bb203fce4100fe38ea207c015002238020a8c151081d123e0078e3c88db005422cc0111c11115e2b28e0c846f08dc74b4199856a13e40cc87028687165c1a1900e887f3eec3178fb6886b3ce400a901a884b3b8c00c8f3286db0db480c415b9e9e46b480f40e78482063a03ac69f00ea056c073850d0ab5102e008800f1dcd0fb600283ec850f1874143440988d600aa0b8c4f302e101de1c68076880f0f94239834e87db185423782eb16f21444061805f079e1b5c1f785450ade18e42f584b68083056c02043e993fa18e21ecc56909a6143c2a242df9c0a005471b4257860603ca0a8c5690a8e1162042c4550af1018e0a882ed02120b7c04281408073018c12b8038879b07ac0c1415185be118c0a843c5807e0d821ddcea9001e3cf21b0c5c506c103fe732800f1e19008607f8021079a01621d6c36b1f110eae76a800f1c410ea6158919a873712144534381820a1a521bfc185030609040ed81cc86a7008c1a942a98b260aa210ec159043901d6001807484b315a412c40d584b6035202ec43f00b90dd6235853485bb0f6c5c180d285070cfc30b846f0506161c16e857f09be2eea10bc245042d0dce2e183db06ea0d3a1b8ce1f06df00447a9435d88a23eb2143c507050d02a61fc888d01520e9a13dd197015246a211bc37d22c902c611b827b016102562bd809486a7012c13681f6864f11bc8f24247836610d202ec0070b360f7402e83be8447164c00385c5048e101426d82230a450c3e0128036861b051c10a430b9d1a004480342f98b82185435542cf9d5a0044811417587ee276a069c0d302ea13ba161c13d02990ab60088ebc843f0cf410f409f813e16ea14fc48d01f50a6e127863e843b099c103830880830104204845680eb101c10e8074838f030c0e342938c8e171421f805e85170f6c0b24235a45e0d3a067c0cf046a183a140c26d050107ee19f80c303f50a062c88023055a03d41d4827684c315a42a68551024909761c885890d120bda12cc6130d0a19f2118c4f7056622a210fc5c30ead07f619e81fb8082468a0efc47d161d071e2528674834b10040ff865282c30d64017807882931ad42ea412f88020f52080c0070292080a07ec3db16f10026233800881330534333403588ba09143174025806a030c25180250042026420382130aae0dbc2be8101089d026607e8655006a030c01280210676058407e81a5004a008401a80c30aba03f404c81c703be0cec8d086df025e0c348b3412f84b204bc8dd40fd9ab203f20b0c161001a00d42518025011e12fc233830a82c300d406184a3004a008419d80f1052616a40b085f2828b003c19640fd8b2e0e740e38025004200d4061855d09460cec07e86c7001a07ec0a28a2521523f4c1f090a483f700d425180250042164c08983ed011e0a4a07ec39d038e009401080350186157404c9109220e43bc84d82b301f9077e0e380350186128c01280210c2e1b9c227832715bd026601a84a3004a008408981df04ba304404c829283bf00d406184a3004a00842c981130882102c2b785710e75071e01280350186128c30e844f084a00840e3411d89be077c22c4035804a008401a858f09420dcc30d811d0cc20f140efc68b0b6a133a08ec025004200d42c784a106e6186c08e844109be0af20e4c0112049071e19d91a10b6504be15982f8812739d40088fee81133fd40088e7a806b02240978035038e1be2044c12f011200d40e390630026391a044c5e7006a00940108093071a031c28986af011218240e4834883a30ac4157904e838f162c2998089804a0084161858b071a144c304834901120a020a2d0fd213243cc0fe90fe806b04bc01a86ef03f6)) (q (ReplayFast.packedGroup 6 0xafc82142eb81b20e4a172d23f03610b6e0f0870c85930054783429983b648fa14acd5905e10a4e36186f305a60e4a145c4811c8d0a0e0e08d9884ff007c0c2820f0636094213bc6190b2209a419942719ab20c22130c40f0791097689991350c5e44c2126c24b178e28e4756424b978e3ad211ccf2f19fe3ca2116c319060a09da115c569043f0e642324219891a0b920f7c28702d2289432f865483d710ec2dc41cf8c3a030c204848682d30a1c187865f0471045600f802516a20f0c2d740fb8332136a05cc0250cbe43c2002cb790786055c08a847d000a11bc16480251ab20bac28880c309a602e41cc80930c4a1c0c07d415796f20c9c08a861708de0b240128bbb09a6149c24e80b91ab214fc0c181db0d720e24379411588de15141a781ef1776001434b846f069e151429483d9059200946ac80b9012611bc1a783c30a8a13941d24061a0fe0df4726400580c211bc16480250a22001405cc4e7073100162378511017200142b783d88173018430b846f05920dd4141851116f20ebc22584d300b2127427385cc80c3356436a80059ab22de41e1800480bf02ac0c1400580be11bc1648061000a024c27386c90a210016002922b0769018602f802500c2024c3138a1480c311bc16480250672132c27385e080bf11bc0ab832700bd0016002846f0a3e0b24012829304320bac2888377039e07ac03084e7040e0e642b4840d014a05a40d481b3017230e4597830a81730a4c10c82eb09862de41e1846f0a220ddc16481cf00c2139c012861703d60c6c37e839909a602e4272851f040e15a420680a502d206a40d981150c7a0904002821f05a608ac59783a520fd08ae00286272101087e10f8b2f074a462a10fc3a52311045601283a50945018623785110526009404980610722160c23e871b1429043e0878363126a045449c40fba13240f401d8fd301f63962030c29308de08642888b79004a073c0f584c30a3e0b2403041eb8a22072c36441cf88de144401281eb08d20e62030c31d06360e640e78569030610340304219804a0fb20f7c3af050504fe6ac90f081fb009409b91ad17b1036e7fb80111cf9015e2e183db01fa009406d8111049a0dcc00080070c3619e41a7830707e61054130800f1ce639fc02b8e4482230dd409f805905320b6a06dc4e309aa16aa03bc07704b902b61258a070221011e02380ad01b609c2056c0ad08f1011e2cb80ad087a009402380cf02ca3e640128047019e02b421e868102ca3e840f783151f2d07be03181ee82cb0e0c013802506760afc06c83bd080e13bc1c5832900b2010c00681650189078e0f1831e83df009402380cf09de12ca0b2c15d0952099c079404781b60714023838304fd036e1a880ad087a292c0f78591043e036c0b282191c3e3eb42288fa4843307bc056843d0432164410f80d9149608ac06dc1c501b609a406f4219815a10f40f78591043e165c7d0868d1f2d07be0f780d90c5507be0f7835709660f6c0aa86c283df08b40f3c2df04861b0a056c1ef076a02b47138e17056208f41228e0e815b079c056862b01b2034c177837d001e120c76840ad83de0ed431081c5008e02b410c814b030a060c12081db052a0d0414585dd1ed90d060078eca85170b4c14542959c2e38441698e248433071402384b2815b07142c680230cda02b20f7c1e706a205940f780d9052a139c2928001040608b41a08f931f1608647b04341866e076c1a88165068217747d943418a4a16641b58f6c852b0364069822b845a08ac1ae8e1e84570dac24941ef83ce12cc03181ef066e165c70c8f9708a23e6a056c77b015a117c112822b013d079e14a81e700c612ca0f3c621052a09c41a081c503ce13721a0c0270b261384209854d0ad2110214ac271052a009c27380d3004a0d047c983ad1f150d0606c834086af12e470f4341804e164c23f8492852b18842e0833b09960a54067834103e60eda1a0c6210b820cec2658295065e094c1a080d9015e2d7c2bb4341875618b436043038386170407b41e78cce0c0c10781e71b310a560138593038a0a24608829506060fd2180cf5900323e7a123c2bf048e0e0a177c00f1da905960b2827184e23e5406c827f9d9e003c70d4271868218aa0b2c2710b2e05947cc8fb104fe071429281851f16107c7b3427f9f5a09fc0698fa484ff114470f416582ca09fc7cf428b801e3b5a13fc0d90d8105962428165038a0c0427381850a4a0004120820304fe0b4c8cb8f6484ff465c7c44165890a05947cd8aa11c31059606c827f087a05941458659078613941d2822c84ff1214318834f0a220f6c1bb827f0e363e9a13fc66f06ae19cc2f685a084e3170426585910c0209c419c8397082209fc70c8f9706f60fdc3e6427f86720e5c208827f0f9a0fdc1774495871a080422144638e120ed4328846289271594713447987d210f2231ce2700223d6a116c22d1da10fa66ac8bd70c2e0094231800309ce18ac2378b790a220e6408283e886f70dec1be8f9a88c70bac315443d8e423d5a126c2dd07b609321fac20f0c1616e2004c0c30c3a00ac2358008876b0ed40128bda8773004470d43b5876a197c31543b5850e0c5a0f6c185030e07b425540098186121c2498008853b0a740864307877210f41da42998722034a0ddc0ef01f206ec14c84f083ef083c0fb831b060e) (q (ReplayFast.packedGroup 6 0xd140d9824f030e12440ed82cd218e122c8c1406b80720d140cb819b036607cc2e4808b018a000c2b781050b5e0fbc1ce806b01fe093c238864081ff000c273800b00de03140bf80ff0bfe2cbc93982cd0b460bcc1bb841903b615042888403030e11543ac824104ba10c42bc879903b20aac21b40ff80061324898408b80de002c06280390006139c07f8113069209bc17d80e900a2064c136806500d7126433240658186087a028c26f0006001c2c982bf070601441c584ab05c601ac03283e7011612ba074c03904de0d2406280070096064c2c98383065e12ac0be80e905c6058c03583e70421064e00580c50006139c101817f153e45ec8ba912d203200d48bc417f8016000c2738fd9218e42b486680352195044e00180070636099c263820702b2164c04a80a5081a0e1c0c98569021a03ca07fc00309ce03fc043816d1ee205e47d340ff84063dbc54f8fa280df03fc03780c50072000c00381130b260afc1c1838b03860704194817b85ea099c11680f3095201642978a3e822703fc00580c50406044c7528a9f1cbd044e8d6800b094103fe00580c5022606cc07f8377057e0b643248e008227060c1c181db05b2397c1c48e8481ff002c00184e701fe2cbc30340ff8006139c59780ff0b26031400184e70226088c0b7800f02f23cfa0b7c1791d5d044e00184e70226003c20b84468227105c7a140819d1a003c795400b801603141a881130406050a005c03901860314089810106a2080c005825702de0acc16f823101021b0a0b7c0c506a2044c10186f282af0d2c28d834e823343a40dc90e2801703141a881130406050c01c80c3018a044c080800b06a2080c2b28e93055e3b048cd8e0c8227002c08986b10ca200e400580c30226195406283a315221122089c1130072030c0ab85030231055e08980c502ae2a7c74341578072030c0058113074603140088a912001044e01c80c5001619440618113055a40ca089ca9f02fd002e08980c5000e002c32a83610287050c71580151bf1050e0088123801e3b6a089ca250225002e08980390186002c0918a251cc5048e22880390186000c2738eb90859002e00184e707c6002c1ef8fde8017002c1f183f70226000c2288e2b09fe00d473383a71cd2047627286588017002c1f1800309ce43842288e6a8227031401c80c30226047472d8a9f1d1104760898e870226031401c80c30006139c003810106c23a2c746811d03c237f208ec0c5000e046e2e2817b078606e2089c00b0226046c00880c51472402a08dc0c50072030c003811922720d8400a83fe8227000c27384510dd1002e01c80c30006139c2c886010226002c8a1913908a23a22005c00b02261644300811b07c63a1a08dc5910c02044c19284f515220312089ca25001700e402581f30b22002c08586010caa1acc32680111fc103163708a250839020613684f71146046c23e813d028603ca01cc4bd00720314215800502260474833844908ea02040b49072823b00e40628d59000a00942158a250caa40f4214841b0abe46e45e381d1022a0ed2089c0c508560bac8368a250841044612085f104dd041e72b80111fa1031e127849080bb15442a7811280770afc1c5825503c500e6088812300ba031c01c81110076041c6ac906080773ef401d8a48820f0acc46991b902dd00e608884bd00ba041c2158157018e036c23a90970072234c2144111897a041c2158157022211d451284288223031c083805d097a055c088800309ce19742158209023a41cc838906b06fe1ad433785ff19a62fc208ec05d023a3f44168904e823b031c083805d097a055c088842b04121ad410b82b10239085e15991b90d421b2c7e74209a12641b42108423042e423a083c05d097a0444063810702e6082484890932116088410182311e0200547f04221897a021c110420982e6041c02e820904fa000c27384bd20f2021c727800f1dfd09f625e816d20fa080c1d48efa82db0afc0b6838284af0cac19181f106a9082625e817306a2080c06382091e0628e477e4209808a0e4a083c0c700ba12f4088907320da41c409186cb20d2000c273906b1472419415f84ed17c1017608384bd000e04442e2817b078601740b98223041241ec83c84eb1df5082625e8111020e171402e820904433c040078e50841312f400385c502f60f0c02e828704123bf42759088841312f400385c502f60f0c02e80c70412088484642098372180c0f0837d1bed05ce6ac86f4820f12f46ac800309ce095a063c4bd0222031c25e8157050e10ac08381d1144a047620d91b90851041e1a68118818f356425e800b018e17142658256818f356425e80c70b220254828906120ba0ea477a40c79ab212f408380c7041209f40b99051023a3bda13ecd59097a418408e8f048413356425e905d1e02047608e820282e7356425e8173023a080c77f8df70bfe3bec001837d0b4a29bc932420380060f742d74173897a3bd482d86bb06ee0c2a063cd59097a000c06384e720aa416482890611dea0ac48f283dd08aa15e452d8fd308fa46e40b980da820f3564083820320c20ea482e42038406041a08ec003000e0afc13e852b041210141a7817b0436160408e82bc8407000c23f800f1cad044600381010222080a185c18f0e7a2cba184d069004a4192183ca391ff10bbe67f814f06ee) (ReplayFast.packedGroup 6 0x3fa09fc025027d0646120823d0de505fe15d81be82f7079c130404f8c7219042be804e82f33d8c7b38a391ed5057e727816d1ca101c62198a4702be01c40088ec482e300142d9416f84c226543614163887a00d40b18fb11ea63e2c7d78fad1f6619bc1228a490d6a12b435b416382c611740b8843f048a3e4a0b1cf5b1eaa0dac346831504920f1c7ca40359f523e9c7c48f51006a3e920abc339001905468338e87227644fc334912c829b3abc1548eb08107020c0e2858d196a027a041ccb50105000e00181ba8287000c0fb413b800612fa096c00302a10496001827a8153000c054412180060d4a08fc00303f9046e0018280822f000c352411380060cc2088c0030249043e00186468213000c1484101800611da07fc003024103ee00188808057000c01540f98006468207ac0030d3503ce001869e81e3000c16240ed800603b2077c003051903a6001832081cb000c07a40d18006113a065c0030899030e0018452815b000c0784099800603ba043c00301f10036001800c810b1b2c3504083838616340f54075825a3ed2037cf1907a2443a01dc6b909ea074a01cc0030211006618d8276801735640494007a03e004475440039ab2002c51280030076002c003801100320f847344019800a1072003c03b006e000c3548011003207bc72e400380de00ec01b8039000e3f94715800309ce3f7c00580831fce003c76d859d031e04447a340078072000c01d803709ce01bc7ef800b000e123410c870b00ea3f8a041c5910ac638ac228865480eb00147eb406f944a002a01cc00b0c0a002c01d80111cb20abc00c8e71000a00e2005c03b001601ae84c8fe9003200548778f150172024c14384d521fe105c5eb400b8006139c01d800b0de600443708fd5200a00140b4900900a6403406c82b5200e075c0cc837f03b629948008cd307ba09e2005c03b1cb638bc37980150dc200140b48e8f1d26036415a80fb1d1a075c743800b06fe076c0344037804a00dc0358025144a3f62035ca25004a004472f4051a05605b4816404f82fa06bc0d181ac80830ddc027403b873e001a01cd1b901b5002e6fe84d51d0d001e6ac80390186001c0058e77002210ba003cd59000e00ec005808b010e024c54f8d5900161b3a01dcd5900160bc2003c03b1ab2165c00580390186001c020805121363f4c08090a300d642a403791e507ba0f84852847300ea02c40e58229010501d61ee815680df0ac40058d5923363c1a035c00b1ab201442cb909b1fa6001c1b082c880a32894020cd59001600e40618ced2132040487c804121fe15e422a91e505b63c52020cd59001633b47f4800706c2005478a403b8016356401d80930016356484c8a9f19d900ee01d8d590016024c2cb80410cbe426a020cd590b2e002c15784f5153e3fac068843280773564020800b0b2e00ec8858a9f22010106005803b1ab23fb415c85971ab24404003836123ca0214889403b8016356484e400b80720314005804100760144061843500d600e406180c50202002c01d804100a2050c54f836c80d700e4062800b008200ec1dd80518186036410190c922fa2a7c8bb403b8082031401c80c30006139c00380910b260afc1c1803b0652070c056809900de131c072807500a207e4035407581b2082c28583e5019501be061800309ce033c1c181c103660afc1bb809101fe03a4080816501e6083c181832f04a6043c0378075062639a454f8eb2821f003c196823f04723cb2079c5930706070c15f83290716000c133822d01e611f4254805907ca29ea07fc3830382070c15f83290716000c2c9800702f503a607f82ed0022399c074841704463b0207fcf73144a3e3a074ceb102f2399a04cc0990072030c00184e70b2603a4264914281d303a404c80390122030c07f9191228e0b440c840ff8072030c07480c5070606cc15f8377008233fc8c7902f01b211b2074c0390186000c27380cf012203141c181c3015a0afc194804101ca05941eb40e587060afc2c980e8813300e406180c5070606cc15f832906ee0244020800309ce109c86c90d519fe10a406780d9080e142c0b24041818a000c2738041013203940b6842681cb0264001859309920392074c4c709560d2412781130a15039606280990082000c273816d08c10266020800b0abe28941e040518b26031401c84c700a203a2045c0e5028501d675a81791cd501be0b78e648083172400580c50072000c273800700de022c09d825700820c6418e81f1030601d404c859300760b54116816d1ee23b540f0810e80eb081c0a640418072022c037800b018a000c2738007008201d404c80ff2262431c80e8f3b055e047c08b82c315c103fe01c800b00de022c062804100ea001c07f8f0b215a0c441d481e10caa046c86740ff8116039651286f281333b3c7b783fb1f0d01d600184e7000e0cbc12980e5013205b47b891d91f19010601c80c30b92022c12b80c50006139c1138065040a010402a8091057e0e0c01d80ad0652142c07f86ad00ea171c036861f022711cc32040ff80760244061824f00d71ab430f80750911019610781dd0b9501060f980390b92022c12b80c50006139c1028055068a066c03580ff00ca184c14d84730b5e0fbc020821a81ff0d140d980c5022603fc54f817e8227002c00184e7018a172404582570dfa)))) (q (q (ReplayFast.packedGroup 6 0x943149162803b006c2cb801d0056185c30d861d00ce00c400e802b0afa187402480290046055c2fb81c308fe014c288834f005e0ddc1e1835916a210047d540538052187430b84390e0e014c160843d1eb6094c5244049803a00ac30e861b03320124379402f804a14441a783b101960e62015c02b00ae007401583b50802165c05483d308fa0d640748236805700c400e8597005619b40148063000a00bc37940638cda00a400d8f85224e04bc892402b803a165c00d802b000a018c1f4402b803a165c03c802b07ee46a45a884e50786030c0ef834a80f3006c033c0631f0a10f41808f9d009a3e82031c1ff08020382015c031003a006c01584670092095c379810d0d860494014802302ae014c031843d08fa19bc55086b71c4d0126018801d0092008c01c8655144a3e2420b9140809302c4024406381fe030c2d882c080a707fc20083d300f611f409e401d8062014c08b806301e2019c00e80290de500760188053030e09040c181b3000a018c06b866d003a28940c790eb21da13ec871401d8062014c0c38241030606cc08b800500c6006c078818900f201fc0f0914b003a13ec8a8407f89be3c9203cc01b00f1019e002801b03b60b840c281b300ce01e60eb854b065a0b340ba913a80cf006c0eb82af056216b416690e280c7014c02bc61d005611ac0b482a70051014e018833f01f216ca018cd5905e2006c02980311ab2015c31090f90172024c09884d506fe102c1b34053806235642cb8bd7080207fc00d85f906b21b4c1bb90f90bd207842ff8093220a1aec78e40319ab2165c00d802901ae00c45eb813903fe1004157807b0bf6054c84d90a300a6428202bcd5901b60014178405388020e3c1e985ff0bea0ddc322834b0b460f0c0d981b70371013635a82b10109007600d915321f219b4836401b803a01342cb801b0b6602bc12083cb04790136370801d803a0364379401d84e2036401480230a4a055c069801d008500ce26b829c803700cc1388033067e042c026801b02d1013600480328093009400d81508067170430e829509d2029c2d9401d8052007400281570066060c0c28345077e01240d4808d013100ce01481c3038200cc029804d0056183c2c0821d01ed01362358467093e0162019c1c10386007430e82e700561c1c0cf854302b20262018c0291ab20cfc09d80310ca204c4271817502e500c60168031004a16546ac82e70ca21b52018cd59005219b40e384e503f646a4049402d805200c40a381cf005a356436a80330b3a2f5a020c40103fe0582019c02d1ab21b5401481fb012600cc0268e5880673564014833f027609d2018c295005b1494014c0290082006c01681c5066e139c1a281e5098a19dc06f827e805b00a400d8041005a00c4002802e8063165c2ba402d805a00a419f8107008203e401980050b2e00c2019c02d00360cfc0148107008203e42cb802f006318ac2008c5907aa3a72017c61b0b2204b40158467042900b60338029067e041c02080f9008e036400d85910c36489c2cb802f005a018c018916907f207fc03c40318082039c057402f8b3a3a8a00dc597020e01040228067005e123412d819b06b6038c0188285019a133400d8701020500be0148597067e041c02080f9005e3a8471280b1049500be014833f020e010407c801100ae0ddc1be8031005e00cc81a81c501760b1c05a87ec80af00a42cb833f020e010407c90150162409c91a8f588083041c02b804102e2019c361845904b6086403f8a491dd1049651e807f802a13e2020c1250052041c2d980050082186c01580570b2204b4233807f06d203c4293834b06ee04cc00a800f092e0ea4720413382660e3c6f94133802215942ce8ec680ff01fc328845680ff0054007807f091d04962d9828706d2197c0834057808200a408a85b2808300a419f80410b2204cc02b814b03260faa02bc029020e010419f85910c36068c0998057035a00540928e34835b194470641a382e2003c0088eed020e00a402080570b22003c0088ee9067e04cc30d8621025a2a8423e80c315be0342020c02900ce010436181c5083e0612020c1070d86068c02085b304020d2c1e18b51093501060338041020d068e0d1800f002e019c0838e9b043205c474f41a3801e00540338107000a123c10c8e3883370b4c0334107804a09840838029067e03e40d180b1807e0f741ba80b0820f041c014833f01f2118c0cd81a301b206b2065c4d301950456002814b022906b601291ad000d068e0128342833700942514055840a081c02a411581060cda083c02504c1015e30d8591096100a66ac8029020e04540cd8057002e1b1208ac029020e04540b983a9033728947834173944a428a08ac2870da900a60838025007200a426a82f0820f041c01281099ab22852083cd590126041c033812517a6186c73f41078016197c00880131ab23faa033c067022a12ea05fc0111f8d019e0338173004a00a401c839280cf019c143810680cf12f4158810902e62b840e08393007e0f7422280bf00cd05ce07881731ab23914829800f09aa3bd20b9cd591a3104260b98025022a41dc0cd8efb021203c483e859d1ec5066e012800f1c9504c6049810f0da903e600f80f8822b04546ac8130822b045425e4193838a116a08ac193022a06665e3846283270094634413d827a) (ReplayFast.packedGroup 6 0xa2419780270b263b9c76f8ee91dda11fc00b85650d8600ce00c820c805f00140328021800a00241c982df004614940ab812508b2005c36185910596012c01981f3095607540ed8003011a089200bca39048e004a004c339005e03e400b85910042002400f8253009a0044512812280a7132436d404d944a16fc5248e6880730014032839280430ce401780f90de5002601780170be20ce407c86e501e2007c3098053077a096431f84730042002402c4017867200bc07c801f09ce00e400b804900ae094c64f8005007200bc00f84e7002e01240098267009a094c0e084ab00a6031c320823f08aa0abc19a858505ad005e017833901f200e40c5825304e60c6418e82fd002e015c035805b05f2019a035c00523b2390c7158e6301aa39aa02dc145047d015e907802c802f0ce401780f90de60afc01c802f003e0e0c19c80f9031609cc1828b6f002e0e2c117840704a6015a01cc005005e007c27380f100b600e40098593070606cc035806f144a390c8259045209a0bbc823406f8026419c81f8a31061101ae15f802f003e139c2c98383032e04d419c80f9018203ac1af8157011e0e2c0884039805e007c273833901e203e4129835100d600b401c800f000a0a92035c253047e0ce4017801f09ce016c07c80f104a60abc32a80c90482061c03583bf00de003c0028e691cc639ac3258e6480df00141968f0f026e3c42035ce43001e3bca02dc00500b601ac19c802f01f2062c06b827305fa0c145b7801f03d206140c3819f046602842d785df02521ab430f858680b701ac017818b01ae09cc17e830516de007c2738253057e0e0c1bb838b0366005c11783e504aa0d3c22a86ad00de016c2de823e80df001401780f104a60044038900324ca40ca035c339005e03e40c580d704e60c7418c81f103d2061a032c48105bd015e01383830382164c035402f80ca00bc129823a805f01940178057144a0044709406b85d20c64033c1f10d310196384802f008e00140318e871d12028c72d4063864a00141fe8011200626647ea405b9d163a3c67f8e90808f0e0c0d982bf06ee009c273804f007e02cc27780470da602040f08b2f1e51011e1c182bf016613bc01384e71f1e05b47c64043800a3e2c2408f608073001489e913b2272192c89f402f800a010c009802f004609b43798709007209345e38324805f010c0098005005e004480184811f8100be145802e8087004c02d8043008e2f1c002834904d2018c008806509ce00e48129027029e408a032c253033a327a031c34904ce094c5e38c9f000a067401c8ead00bb1204726404780b6010c1a4826704d2094c002801302f212047d88e1f053e3d4a021c253193e010c009800506960ddc16f815506f21b0c13683928087001402d8a4b0a2a061c0218047041609a40b782de8087067c129805b038a14540c381db00ba0674021815680bb0f0c1f8823f055e0ac408c405b84a62d7c1298185030e07140ce823f055e0ac42d7805d0a220ca41cc856f0ad2134c02d405d800a06740e185670dfe14b438384d100b7044c0ce815700b60f0c0ed81c50386070419c805d03e20fbc18c83b304e6132c08c405d87b6010a02bc0270b263d2c2648f4680670c6408080330235014e525809c809f0cec013800c809b1bf40828a4b0d1d01261c182bf0652070c01385930122040437e84ab049e061c027821b00ba12a4056403d8706070c0e080270b260b540bf8297056d00de0bb800500ee110a018cef5088a490c8f2401384c20d0c00984a30212045c06c815b00223aa48d68e1a802700c47428011002500c60098d59142603c400983b90686004c0088261078a167475540139ffe3564719801301e23fb2009c00f1dc63d3c009900f078a1674810402d9d0a00b4743802f1d220e6c72d402f800a3a22016cd5901e239ba015c0050c320ce4085802b04d2006413582ff0cd61a1438c86ac80570894255820f00ca0cac1e64029867a1762012c1f5071a1a0c1a5816b0bb60bda00dc1c50596037c13282690da2093c308833680130f3c2d74007803e117a002c0051ab2001c01b802d003639bc08a86fa800b004c6ac8005000e00dc016800921de117c19b801f03b61b4c7c24009800e006c08a8008803b35642b540059ab200140038037005a01aa004c037000e00b46ac86ec800b001c00d8025000a002430d814b00520b1c32d801d09b20342014c61b016e1a24077401d872a0b1a002c007006e00b400286e0801307142c68083050606041478008802f0284052803d04650026306809e800f006c00e8025000e009400e8009027e3564512909c8013009400e8017000a00ac898917f005219b48c0804d0012460a015c5ff005600a40048005004a00a4336802f03b6060c0c381b30482168c0c784b7230d00be012854903ad00ae2ff8005004a44cc0b491370d6a052453285d2802f00740128017223e009469d4017803a006c012802f067e00ac07c80170062458200bc01d005e0cfc01580f9009200948af80171e750126012833f01f210942ff802503c20c441d485d707a2458c087915a805f00ac014801d003600946ac910d221e44042ff84cf1e3201bc0f085d68057007401583b503fe097c1da801b004a00bc8644031802e3cf2017c1ff235a04ac32a802508f603b2015c01d005600942ce8c208057)) (q (ReplayFast.packedGroup 6 0xddc6ac800106f21554003400f800a03146ac8001008a047c018905880130314000811f1ab206d400280650189000e0018013018a00046ac800901e6003c06d8495002a01f41b28d5900022f5c36981db030e060c12081b309f61af200ac001092a356406d80f30daa0b746ac800117ae1b4c0ed8187030601a412081b30022446427d911c8023356400086b503c243d42e98f1c801f3564009800101e6003627e856a801303140018d590002002c00486ef002600340008d59153e0dac36a8a1705460be43668ff901fa3fd2006c005000235646834009818a000400580030026356406d800906960d3c5c1837708aa003c0068a9f214100366ac800101b62e0c1a58377069e1154007800b001a2a7c853400f800a35640009117222a0036317873d19fd0026062800300260f0c0028d590002002c1d2800917ae03d401d4009800248ac0054007800a35640008ff08007001406280011ab2341c6ac8001000628e473f40039ab20004008830680030054000800d000603c40c18069030e090414940038006001c00a80d90011000e00380d906d1000600681830002061c12784ab149600cc08085910005001e00a8003000d0026002800f02f5000e002800f001a060c0008187049e12ac52580330012008c00180e502ba0502003c00f00260ce400380f90071001e0078013002e001c5e38655034a393200bc00f002600340c181b3066e005c00c835906ee0df41a583c300362d447d3401b83fe076415786550bd2437200cc00f002610041fb8316802f004c61c837d165e00ba00ac0010b22184c007800d030e002419b8663020a049c04d400f802a00040068187049e292c004832f00aa0cdc0678165007a003c239863500da171c35681bd054100560008009001a061c1278a4b065e01540f985930052005a007c009001a0cdc0008a4b001e0afc0c3824f065e01540f986c9002a005e02381d9002e16f200ac0010012003419b8049030e093c525832f001e01540678165057e0ddc0f98183036600540268006802b002419781f3002a005c0ec4015800200340c3824f14960024197805500c61c22007c001001a061c1278a4b00120cbc02a8337019e05940c184ab057e00f42c983390c261d5c335826b094e01cc0938255069e1ab40c685c6801b0034009800905320cba006c0ab001a003c00c859103b6006c00a8e0e803700141a8802d00360e24731401b86a200b40788385000a007c000836b153e39b4735813707ee399c08e83a6801b0014007800d015638146f980f10096380a007c0050032164400682df001e0044361899504863b1c0788ee480330024006801903b60b9401183928033120400282df001b076c00080090672045c06c800d048205f41c1801906ee0d2c28886bb01f618dc163801b247e06aa00dc0050002008c52583770a221c1c1a583c3002600242c884b5034e006c03086d31ece090c7b5401b8822004c00d81ff08022a3444f80dd158d006e18682d300e900660ed86d300360064006817d0706004c0ed8379022e3d841c48f5c803700340be81e5022e0024011814303510066006817d0482045c0ed86d3000a00041c180091f163d9c1698fb10b22006c0d5802b031e3eca006c005022e076c00c80210da60dc41a5837706720034011804f00261b4c08b83790bc500860ed8027004100be0088f551fc2154c8034027801248fc1974021800200fc00c834b06ee292c0c28033022e076c00986d3000e00841bc8c1500223d140908f58804300141b7401980320ce41e1834707ba03ec15f80230026008408b8b51062d008600986d10042297c02e802706fa0722013c379017d00860098a5f000a0b3a00cc0010da20ce41a7851101f6009c1cc81050c81005e15882af00223f9a003c0051c3e387454f8e1280030014000804f00260ce40068023000e005c08b83a1030a061c13781c503b600841e2801903aa07fc21e8179006a2f4c2cc8fb08043001c08b8001009e005c1d08185038a00bc0c381db067200340118021000a004c28684450082075c5e380428043001400380170672000400683810012013c011802f012e1992000c021000e045c00480010362005c0f981d503b6061c1128250809b001400481d9009a0144008815f0a1239b473586a31cc5014600286db153e0142026c14d0caa004415a90288087098c0214041870a0542019c3290e0e1442010c005000e002419c85930b1a16440178141006606140c381a101f60d2c19480e5004100ce0038017022e0e8400380170b4e001400380010b22164c08b858d005e05040048167010e0082017c0050455008600285910b26004c0038095004201041264021800a16442c98013000e02542c680d9022e010c0b18179144a12042b64017800a036408b800903860d540ed80170cee06ac2e8857b0afa02540ea81d705461aac0ff8162802f0a641aa40078012005c00f80f1000e0084017801309ba0cbc067820700660c0c196819103d900ce00282bf06ee002426e81b30b2600cc008814d1c0a012e54f8df88067014c76f4021804200bc0094021802e007c2c9800f002a16fa00bc005001200840178013065e07cc1448593002e0b7c22c86f3024a145c02586c3002a076415880331c19012e144832f004e164c23f8e3f0066390200bc00f000a00bc00980110012) (q (ReplayFast.packedGroup 2 0xda004c0c50002356400280f3001a00240628213000900266ac80c50002001400185050daa034c1b382411ab2031400080db000e00440e640079ab203140008088800b022c0028d59018a00040038bd7000600fc1ee91e50a5e08d4004805f018a05f403440098c9e0652003c0050026002400780c50d76) (ReplayFast.packedGroup 1 0x6280051ab203140008009002603d45eb80d90006002c8d680068013031400080030cbe002a002c0010039000e00480050006163c06280bd004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36191 : (runProg 6 (evenMask 217) (s36191,get4 s36191 0) p36191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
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
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 60] [15] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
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
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h55 h57 h68 h74 h77 h82 h85 h89 h104 h114 h119 h126 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s36191 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z4774,(R (R Z7240 u74 74) u89 89),(R u65 Z24 65)⟩,⟨(R u55 Z1167 55),Z5329,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u55 Z1996 55),Z5943,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u55 Z2843 55),(R Z6722 u68 68),(R u55 Z2843 55),(R u55 Z2843 55)⟩⟩,⟨⟨Z331,Z4945,Z7372,Z331⟩,⟨(R u32 Z1419 32),(R Z5506 u126 126),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2193,(R Z6126 u89 89),Z2193,Z2193⟩,⟨Z3078,(R Z6817 u68 68),Z3078,Z3078⟩⟩,⟨⟨Z590,Z5044,Z7588,Z590⟩,⟨(R u96 Z1601 96),(R Z5624 u127 127),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2332,(R Z6298 u77 77),Z2332,Z2332⟩,⟨Z3433,Z6927,Z3433,Z3433⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),(R Z5176 u126 126),Z7785,(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z1834,(R Z5751 u127 127),Z1834,Z1834⟩,⟨(R u113 Z2515 113),Z6540,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3862,Z7105,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4858 u127 127),(R Z7264 u74 74),(R u65 Z127 65)⟩,⟨(R u32 Z1219 32),Z5374,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2044 48),(R (R Z5988 u68 68) u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2946,(R Z6742 u68 68),Z2946,Z2946⟩⟩,⟨⟨Z350,Z4972,(R Z7417 u77 77),Z350⟩,⟨(R u96 Z1458 96),Z5534,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2229,Z6162,Z2229,Z2229⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R Z6846 u68 68),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z677,Z5066,(R Z7689 u89 89),Z677⟩,⟨(R u96 Z1647 96),(R Z5671 u127 127),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2362 48),(R Z6326 u77 77),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3512,Z6970,Z3512,Z3512⟩⟩,⟨⟨Z972,(R Z5221 u127 127),Z972,Z972⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R Z5788 u126 126) u127 127),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z6576,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z4028,Z7136,Z4028,Z4028⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4905,(R Z7297 u77 77),(R u65 Z233 65)⟩,⟨Z1307,(R Z5415 u126 126),Z1307,Z1307⟩,⟨Z2119,(R Z6024 u68 68),Z2119,Z2119⟩,⟨(R (R Z2998 u114 114) u126 126),(R (R Z6763 u68 68) u74 74),(R (R Z2998 u114 114) u126 126),(R (R Z2998 u114 114) u126 126)⟩⟩,⟨⟨(R (R Z405 u68 68) u104 104),Z4995,(R Z7452 u77 77),(R (R Z405 u68 68) u104 104)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R Z5557 u126 126),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2248 48),(R Z6202 u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3179,(R Z6877 u68 68),Z3179,Z3179⟩⟩,⟨⟨Z736,Z5107,(R Z7711 u89 89),Z736⟩,⟨Z1712,Z5702,Z1712,Z1712⟩,⟨(R u48 Z2409 48),Z6416,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3617,Z7014,Z3617,Z3617⟩⟩,⟨⟨(R u82 Z1016 82),Z5253,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1923,(R (R Z5816 u126 126) u127 127),Z1923,Z1923⟩,⟨(R u113 Z2712 113),Z6622,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨(R Z4416 u126 126),(R (R Z7177 u74 74) u89 89),(R Z4416 u126 126),(R Z4416 u126 126)⟩⟩⟩,⟨⟨⟨Z289,Z4928,Z7331,Z289⟩,⟨Z1385,(R Z5463 u127 127),Z1385,Z1385⟩,⟨Z2158,Z6076,Z2158,Z2158⟩,⟨(R Z3046 u127 127),(R (R Z6785 u68 68) u77 77),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5015,(R Z7477 u77 77),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1556 96),(R Z5576 u127 127),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2286 112),Z6242,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6907 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z771 u77 77),Z5143,Z7736,(R Z771 u77 77)⟩,⟨Z1797,Z5727,Z1797,Z1797⟩,⟨(R u48 Z2467 48),(R Z6504 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3759,(R Z7057 u89 89),Z3759,Z3759⟩⟩,⟨⟨(R u21 Z1105 21),Z5281,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1959,(R Z5859 u127 127),Z1959,Z1959⟩,⟨Z2776,Z6684,Z2776,Z2776⟩,⟨(R Z4716 u126 126),(R (R Z7197 u74 74) u77 77),(R Z4716 u126 126),(R Z4716 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4815,(R (R Z7245 u74 74) u89 89),(R u65 Z30 65)⟩,⟨(R Z1195 u85 85),Z5336,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2018,(R Z5956 u68 68),Z2018,Z2018⟩,⟨Z2866,(R Z6728 u68 68),Z2866,Z2866⟩⟩,⟨⟨Z335,Z4949,Z7377,Z335⟩,⟨(R u32 Z1430 32),(R Z5520 u127 127),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2205,Z6134,Z2205,Z2205⟩,⟨Z3086,(R (R Z6832 u68 68) u89 89),Z3086,Z3086⟩⟩,⟨⟨(R Z614 u74 74),(R Z5053 u127 127),Z7596,(R Z614 u74 74)⟩,⟨(R Z1624 u127 127),Z5635,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨Z2342,(R Z6309 u77 77),Z2342,Z2342⟩,⟨Z3439,(R (R Z6935 u77 77) u89 89),Z3439,Z3439⟩⟩,⟨⟨Z936,(R Z5186 u127 127),Z7806,Z936⟩,⟨Z1844,(R Z5759 u126 126),Z1844,Z1844⟩,⟨(R u113 Z2603 113),Z6544,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3874,(R Z7120 u89 89),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4875 u127 127),(R Z7271 u74 74),(R Z139 u68 68)⟩,⟨(R u96 Z1235 96),Z5379,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2050 48),(R Z5996 u68 68),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2965,(R (R Z6748 u68 68) u74 74),Z2965,Z2965⟩⟩,⟨⟨Z354,Z4976,(R Z7422 u77 77),Z354⟩,⟨(R u21 Z1477 21),Z5539,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2233,(R (R Z6174 u74 74) u77 77),Z2233,Z2233⟩,⟨(R (R Z3152 u126 126) u127 127),(R Z6851 u68 68),(R (R Z3152 u126 126) u127 127),(R (R Z3152 u126 126) u127 127)⟩⟩,⟨⟨Z689,Z5070,(R Z7695 u89 89),Z689⟩,⟨(R u96 Z1651 96),(R Z5679 u127 127),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2376 112),(R Z6338 u77 77),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3530,(R Z6986 u89 89),Z3530,Z3530⟩⟩,⟨⟨(R Z983 u81 81),Z5228,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1899,(R Z5800 u126 126),Z1899,Z1899⟩,⟨Z2660,Z6584,Z2660,Z2660⟩,⟨Z4100,Z7150,Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u2 Z259 2),Z4911,(R Z7302 u77 77),(R u2 Z259 2)⟩,⟨(R Z1332 u18 18),Z5422,(R Z1332 u18 18),(R Z1332 u18 18)⟩,⟨Z2128,Z6032,Z2128,Z2128⟩,⟨Z3009,(R Z6769 u68 68),Z3009,Z3009⟩⟩,⟨⟨Z471,Z4999,(R Z7456 u77 77),Z471⟩,⟨(R u32 Z1521 32),Z5561,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2255 48),(R Z6208 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3184,Z6888,Z3184,Z3184⟩⟩,⟨⟨Z740,Z5116,(R Z7717 u89 89),Z740⟩,⟨(R Z1759 u114 114),(R (R Z5707 u126 126) u127 127),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2429 112),Z6426,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3654,(R Z7040 u74 74),Z3654,Z3654⟩⟩,⟨⟨Z1024,Z5258,Z1024,Z1024⟩,⟨Z1931,(R Z5827 u127 127),Z1931,Z1931⟩,⟨Z2734,Z6632,Z2734,Z2734⟩,⟨(R Z4512 u127 127),(R Z7182 u74 74),(R Z4512 u127 127),(R Z4512 u127 127)⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4932,(R Z7346 u89 89),(R Z296 u66 66)⟩,⟨Z1404,Z5476,Z1404,Z1404⟩,⟨Z2165,Z6092,Z2165,Z2165⟩,⟨(R Z3050 u127 127),(R (R Z6790 u68 68) u77 77),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z554,(R Z5020 u127 127),(R Z7482 u77 77),Z554⟩,⟨(R u32 Z1573 32),Z5581,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2303,Z6256,Z2303,Z2303⟩,⟨Z3333,(R Z6911 u74 74),Z3333,Z3333⟩⟩,⟨⟨Z775,(R Z5147 u127 127),Z7747,Z775⟩,⟨Z1808,Z5733,Z1808,Z1808⟩,⟨(R u112 Z2473 112),(R Z6510 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3763,Z7062,Z3763,Z3763⟩⟩,⟨⟨Z1137,Z5286,Z1137,Z1137⟩,⟨Z1969,(R Z5865 u127 127),Z1969,Z1969⟩,⟨(R (R Z2785 u114 114) u126 126),Z6704,(R (R Z2785 u114 114) u126 126),(R (R Z2785 u114 114) u126 126)⟩,⟨Z4733,(R (R Z7216 u74 74) u89 89),Z4733,Z4733⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z4822,(R Z7249 u74 74),(R u2 (R u1 Z37 1) 2)⟩,⟨(R Z1199 u119 119),Z5353,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R Z2026 u104 104) u119 119),(R (R Z5964 u68 68) u74 74),(R (R Z2026 u104 104) u119 119),(R (R Z2026 u104 104) u119 119)⟩,⟨(R Z2892 u104 104),(R Z6732 u68 68),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨Z342,Z4957,Z7390,Z342⟩,⟨(R u96 Z1444 96),Z5526,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2218,Z6142,Z2218,Z2218⟩,⟨Z3101,(R (R Z6837 u68 68) u89 89),Z3101,Z3101⟩⟩,⟨⟨Z622,Z5057,Z7602,Z622⟩,⟨(R u32 Z1633 32),(R (R Z5652 u126 126) u127 127),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R Z2346 u77 77),(R Z6314 u77 77),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3455,(R Z6944 u77 77),Z3455,Z3455⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5196,Z7830,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1858,Z5775,Z1858,Z1858⟩,⟨(R u113 Z2616 113),Z6552,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3878,(R Z7126 u89 89),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u2 Z156 2),(R Z4896 u126 126),(R Z7276 u74 74),(R u2 Z156 2)⟩,⟨(R u96 Z1242 96),Z5394,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z6004 u68 68),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R Z6754 u68 68) u74 74),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z374,Z4981,(R (R Z7437 u77 77) u89 89),Z374⟩,⟨(R u21 Z1484 21),Z5544,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2237,(R Z6184 u74 74),Z2237,Z2237⟩,⟨(R Z3156 u126 126),(R Z6858 u68 68),(R Z3156 u126 126),(R Z3156 u126 126)⟩⟩,⟨⟨Z695,Z5078,(R Z7699 u89 89),Z695⟩,⟨(R u96 Z1655 96),(R Z5686 u127 127),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2389 112),(R Z6346 u77 77),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3566,(R Z6991 u89 89),Z3566,Z3566⟩⟩,⟨⟨(R Z988 u81 81),Z5236,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1906,Z5807,Z1906,Z1906⟩,⟨Z2672,Z6596,Z2672,Z2672⟩,⟨Z4168,Z7156,Z4168,Z4168⟩⟩⟩,⟨⟨⟨Z267,Z4916,(R Z7321 u89 89),Z267⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z5429 u126 126),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2134,(R Z6042 u77 77),Z2134,Z2134⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z6774 u68 68),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u2 Z477 2),Z5003,(R Z7461 u77 77),(R u2 Z477 2)⟩,⟨(R u32 Z1531 32),(R Z5565 u127 127),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2269 112),(R Z6222 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u55 Z3228 55),Z6893,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z746,Z5127,(R Z7724 u89 89),Z746⟩,⟨Z1765,Z5713,Z1765,Z1765⟩,⟨(R u112 Z2436 112),Z6440,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3672,(R Z7045 u74 74),Z3672,Z3672⟩⟩,⟨⟨(R u21 Z1044 21),Z5263,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1943,(R Z5833 u126 126),Z1943,Z1943⟩,⟨Z2754,Z6652,Z2754,Z2754⟩,⟨Z4568,(R Z7187 u74 74),Z4568,Z4568⟩⟩⟩,⟨⟨⟨Z308,(R Z4936 u127 127),(R Z7351 u89 89),Z308⟩,⟨(R Z1408 u89 89),Z5482,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2176,(R Z6102 u74 74),Z2176,Z2176⟩,⟨Z3055,(R Z6808 u68 68),Z3055,Z3055⟩⟩,⟨⟨Z560,Z5030,(R Z7579 u89 89),Z560⟩,⟨(R u32 Z1577 32),(R Z5585 u127 127),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2310,Z6270,Z2310,Z2310⟩,⟨Z3341,(R Z6916 u74 74),Z3341,Z3341⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5160,Z7761,(R u48 (R u32 Z796 32) 48)⟩,⟨Z1814,Z5743,Z1814,Z1814⟩,⟨(R u112 Z2479 112),(R Z6528 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3829,(R Z7076 u77 77),Z3829,Z3829⟩⟩,⟨⟨(R Z1145 u85 85),Z5298,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z1976 u104 104),(R Z5869 u126 126),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u55 Z2797 55),Z6712,(R u55 Z2797 55),(R u55 Z2797 55)⟩,⟨Z4743,(R Z7220 u74 74),Z4743,Z4743⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4849,(R Z7257 u74 74),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u32 Z1210 32),Z5368,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2035 48),(R Z5977 u68 68),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2930 113),(R Z6738 u68 68),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z346,Z4968,(R (R Z7412 u77 77) u89 89),Z346⟩,⟨(R u96 Z1451 96),(R Z5530 u126 126),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2225,Z6150,Z2225,Z2225⟩,⟨Z3108,(R Z6841 u68 68),Z3108,Z3108⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5062,Z7618,(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1643 96),(R Z5662 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2352 48),(R Z6321 u77 77),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3465,Z6962,Z3465,Z3465⟩⟩,⟨⟨Z968,Z5208,Z968,Z968⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5782 u127 127),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2645,Z6564,Z2645,Z2645⟩,⟨Z3885,Z7130,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z160,(R Z4901 u126 126),(R Z7291 u74 74),Z160⟩,⟨Z1255,(R Z5411 u127 127),Z1255,Z1255⟩,⟨Z2112,(R Z6012 u68 68),Z2112,Z2112⟩,⟨(R (R Z2993 u114 114) u126 126),(R (R Z6758 u68 68) u74 74),(R (R Z2993 u114 114) u126 126),(R (R Z2993 u114 114) u126 126)⟩⟩,⟨⟨Z382,Z4991,(R (R Z7443 u77 77) u89 89),Z382⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5551,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2241,(R Z6194 u74 74),Z2241,Z2241⟩,⟨Z3165,(R Z6863 u68 68),Z3165,Z3165⟩⟩,⟨⟨(R Z721 u77 77),Z5097,(R Z7705 u89 89),(R Z721 u77 77)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5696 u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2405 48),Z6410,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3595,Z7002,Z3595,Z3595⟩⟩,⟨⟨Z1009,Z5247,Z1009,Z1009⟩,⟨Z1918,(R Z5812 u126 126),Z1918,Z1918⟩,⟨(R Z2676 u114 114),Z6608,(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨Z4260,Z7165,Z4260,Z4260⟩⟩⟩,⟨⟨⟨Z282,Z4924,Z7325,Z282⟩,⟨Z1375,Z5455,Z1375,Z1375⟩,⟨Z2144,Z6064,Z2144,Z2144⟩,⟨Z3034,(R (R Z6780 u68 68) u77 77),Z3034,Z3034⟩⟩,⟨⟨Z518,Z5007,(R Z7472 u77 77),Z518⟩,⟨(R u32 Z1535 32),(R Z5570 u126 126),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2279 112),(R Z6230 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6901 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z767,Z5138,(R Z7731 u89 89),Z767⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z5720,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2461 48),(R Z6497 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3686,(R Z7051 u74 74),Z3686,Z3686⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R Z5267 u127 127),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1955,(R Z5849 u127 127),Z1955,Z1955⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z6668,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,⟨(R Z4620 u127 127),(R (R Z7193 u74 74) u77 77),(R Z4620 u127 127),(R Z4620 u127 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z4941,Z7364,(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R Z1412 u89 89),(R Z5501 u126 126),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R Z2185 u74 74),(R Z6110 u77 77),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3066,(R Z6812 u68 68),Z3066,Z3066⟩⟩,⟨⟨Z564,(R Z5034 u126 126),(R Z7583 u89 89),Z564⟩,⟨(R u32 Z1581 32),Z5598,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2315,Z6286,Z2315,Z2315⟩,⟨Z3395,Z6922,Z3395,Z3395⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5167,Z7773,(R u112 (R u96 Z822 96) 112)⟩,⟨Z1821,Z5747,Z1821,Z1821⟩,⟨(R u112 (R Z2487 u104 104) 112),Z6534,(R u112 (R Z2487 u104 104) 112),(R u112 (R Z2487 u104 104) 112)⟩,⟨Z3858,(R Z7096 u89 89),Z3858,Z3858⟩⟩,⟨⟨(R u21 Z1160 21),(R Z5306 u127 127),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1990,(R Z5875 u68 68),Z1990,Z1990⟩,⟨(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),(R (R Z6716 u68 68) u77 77),(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183)⟩,⟨Z4757,(R Z7225 u74 74),Z4757,Z4757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4779,(R (R Z7241 u74 74) u89 89),(R u65 Z25 65)⟩,⟨(R u55 Z1168 55),Z5330,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨Z1999,Z5946,Z1999,Z1999⟩,⟨(R u55 Z2846 55),(R Z6723 u68 68),(R u55 Z2846 55),(R u55 Z2846 55)⟩⟩,⟨⟨Z332,Z4946,Z7374,Z332⟩,⟨(R u32 Z1420 32),(R (R Z5508 u126 126) u127 127),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2201,(R Z6128 u89 89),Z2201,Z2201⟩,⟨Z3080,(R (R Z6829 u68 68) u89 89),Z3080,Z3080⟩⟩,⟨⟨Z591,(R Z5046 u127 127),Z7590,Z591⟩,⟨(R u96 Z1603 96),Z5628,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2333,(R Z6300 u77 77),Z2333,Z2333⟩,⟨Z3434,Z6930,Z3434,Z3434⟩⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z5183,Z7786,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z1837,(R (R Z5752 u126 126) u127 127),Z1837,Z1837⟩,⟨(R u113 Z2516 113),Z6541,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3863,Z7106,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4860,(R Z7265 u74 74),(R u65 Z128 65)⟩,⟨(R u32 Z1221 32),Z5375,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2045 48),(R Z5990 u68 68),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2958,(R Z6745 u68 68),Z2958,Z2958⟩⟩,⟨⟨Z351,Z4973,(R Z7418 u77 77),Z351⟩,⟨Z1466,Z5535,Z1466,Z1466⟩,⟨Z2230,Z6164,Z2230,Z2230⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z6847 u68 68),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z678,Z5067,(R Z7690 u89 89),Z678⟩,⟨(R u96 Z1648 96),Z5674,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2363 48),(R Z6328 u77 77),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3514,(R Z6982 u89 89),Z3514,Z3514⟩⟩,⟨⟨Z979,Z5224,Z979,Z979⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z5791,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z6578,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z4056,Z7137,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z4907,(R Z7298 u77 77),(R (R Z244 u77 77) u85 85)⟩,⟨Z1310,(R Z5416 u127 127),Z1310,Z1310⟩,⟨Z2121,(R Z6026 u68 68),Z2121,Z2121⟩,⟨Z2999,(R (R Z6764 u68 68) u77 77),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z447 65),Z4996,(R Z7453 u77 77),(R u65 Z447 65)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R Z5558 u127 127),(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2249 48),(R Z6204 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3180,(R Z6882 u68 68),Z3180,Z3180⟩⟩,⟨⟨Z737,Z5110,(R Z7712 u89 89),Z737⟩,⟨Z1723,(R Z5704 u127 127),Z1723,Z1723⟩,⟨(R u48 Z2410 48),Z6418,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3618,Z7026,Z3618,Z3618⟩⟩,⟨⟨(R u82 Z1017 82),Z5254,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1924,Z5824,Z1924,Z1924⟩,⟨(R u113 Z2713 113),Z6624,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z4476,(R Z7178 u74 74),Z4476,Z4476⟩⟩⟩,⟨⟨⟨Z293,Z4929,(R Z7343 u89 89),Z293⟩,⟨Z1394,Z5464,Z1394,Z1394⟩,⟨Z2161,Z6080,Z2161,Z2161⟩,⟨(R Z3047 u127 127),(R (R Z6786 u68 68) u77 77),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5016,(R Z7478 u77 77),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1557 96),Z5577,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2287 112),Z6244,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6908 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z772 u77 77),Z5144,Z7740,(R Z772 u77 77)⟩,⟨Z1798,Z5728,Z1798,Z1798⟩,⟨(R u48 Z2468 48),(R Z6505 u89 89),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3760,Z7059,Z3760,Z3760⟩⟩,⟨⟨(R Z1121 u18 18),(R Z5283 u126 126),(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1960,(R Z5860 u126 126),Z1960,Z1960⟩,⟨(R (R Z2781 u114 114) u126 126),Z6686,(R (R Z2781 u114 114) u126 126),(R (R Z2781 u114 114) u126 126)⟩,⟨(R Z4720 u127 127),(R (R Z7199 u74 74) u77 77),(R Z4720 u127 127),(R Z4720 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4816,(R (R Z7246 u74 74) u89 89),(R u65 Z32 65)⟩,⟨(R (R Z1196 u85 85) u119 119),Z5337,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2021,(R Z5958 u68 68),Z2021,Z2021⟩,⟨Z2879,(R Z6729 u68 68),Z2879,Z2879⟩⟩,⟨⟨Z336,(R Z4950 u126 126),Z7378,Z336⟩,⟨(R u32 Z1431 32),Z5521,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2208,Z6136,Z2208,Z2208⟩,⟨Z3087,(R (R Z6833 u68 68) u89 89),Z3087,Z3087⟩⟩,⟨⟨(R Z616 u68 68),(R Z5054 u126 126),Z7597,(R Z616 u68 68)⟩,⟨(R u32 Z1627 32),Z5643,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R Z2343 u77 77),(R Z6310 u77 77),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3451,(R Z6937 u77 77),Z3451,Z3451⟩⟩,⟨⟨Z941,(R Z5189 u127 127),Z7810,Z941⟩,⟨Z1846,Z5764,Z1846,Z1846⟩,⟨(R u113 Z2604 113),Z6546,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3875,(R Z7121 u89 89),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u2 Z152 2),Z4876,(R Z7272 u74 74),(R u2 Z152 2)⟩,⟨(R u96 Z1236 96),(R Z5380 u126 126),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2083,(R Z5998 u68 68),Z2083,Z2083⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z6749 u68 68) u74 74) u77 77),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z359,(R Z4977 u126 126),(R (R Z7434 u77 77) u89 89),Z359⟩,⟨Z1478,(R Z5540 u126 126),Z1478,Z1478⟩,⟨Z2234,(R (R Z6175 u74 74) u77 77),Z2234,Z2234⟩,⟨(R (R Z3153 u126 126) u127 127),(R Z6855 u68 68),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨Z692,(R Z5071 u126 126),(R Z7696 u89 89),Z692⟩,⟨(R u96 Z1652 96),Z5681,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2378 112),(R Z6340 u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3531,(R Z6987 u89 89),Z3531,Z3531⟩⟩,⟨⟨(R Z984 u81 81),Z5230,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1900,(R Z5801 u127 127),Z1900,Z1900⟩,⟨Z2662,Z6590,Z2662,Z2662⟩,⟨(R Z4116 u126 126),Z7151,(R Z4116 u126 126),(R Z4116 u126 126)⟩⟩⟩,⟨⟨⟨Z261,Z4913,(R Z7304 u77 77),Z261⟩,⟨(R Z1333 u18 18),Z5423,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2130,(R Z6034 u74 74),Z2130,Z2130⟩,⟨Z3018,(R Z6770 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z472,(R Z5000 u126 126),(R Z7458 u77 77),Z472⟩,⟨(R u32 Z1522 32),Z5562,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2259 48),(R Z6210 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u55 Z3222 55),(R Z6890 u89 89),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z741,Z5120,(R Z7718 u89 89),Z741⟩,⟨(R (R Z1761 u66 66) u114 114),Z5709,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2431 112),Z6428,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3656,(R (R Z7042 u74 74) u89 89),Z3656,Z3656⟩⟩,⟨⟨(R u82 Z1028 82),Z5259,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1932,(R Z5830 u126 126),Z1932,Z1932⟩,⟨Z2748,Z6636,Z2748,Z2748⟩,⟨Z4536,(R Z7183 u74 74),Z4536,Z4536⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4933,(R Z7347 u89 89),(R Z298 u66 66)⟩,⟨Z1405,Z5477,Z1405,Z1405⟩,⟨Z2167,Z6096,Z2167,Z2167⟩,⟨(R Z3051 u127 127),(R (R Z6791 u68 68) u77 77),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z557,Z5024,(R Z7487 u77 77),Z557⟩,⟨(R u32 Z1574 32),(R Z5582 u126 126),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2306,Z6258,Z2306,Z2306⟩,⟨Z3335,(R Z6912 u74 74),Z3335,Z3335⟩⟩,⟨⟨Z777,Z5149,Z7748,Z777⟩,⟨Z1809,(R Z5737 u127 127),Z1809,Z1809⟩,⟨(R u112 Z2475 112),(R Z6512 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3764,Z7066,Z3764,Z3764⟩⟩,⟨⟨(R u82 Z1138 82),Z5288,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R Z1971 u104 104),(R Z5866 u126 126),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2786 u114 114) u126 126),Z6708,(R (R Z2786 u114 114) u126 126),(R (R Z2786 u114 114) u126 126)⟩,⟨Z4734,(R Z7217 u74 74),Z4734,Z4734⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),(R Z4825 u127 127),(R Z7251 u74 74),(R u2 (R u1 Z39 1) 2)⟩,⟨(R (R Z1200 u85 85) u119 119),Z5359,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R (R Z2027 u104 104) u119 119),(R Z5966 u68 68),(R (R Z2027 u104 104) u119 119),(R (R Z2027 u104 104) u119 119)⟩,⟨(R u113 Z2921 113),(R (R Z6733 u68 68) u77 77),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z343,Z4958,Z7391,Z343⟩,⟨(R u96 Z1445 96),Z5527,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2219,Z6144,Z2219,Z2219⟩,⟨Z3103,(R (R Z6838 u68 68) u89 89),Z3103,Z3103⟩⟩,⟨⟨Z628,Z5058,Z7604,Z628⟩,⟨(R u32 Z1636 32),Z5658,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2348,(R Z6316 u77 77),Z2348,Z2348⟩,⟨Z3456,(R Z6945 u77 77),Z3456,Z3456⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5197,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R Z1865 u104 104),Z5776,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2617 113),Z6558,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3879,(R Z7127 u89 89),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u2 Z157 2),(R Z4897 u127 127),(R Z7277 u74 74),(R u2 Z157 2)⟩,⟨(R u96 Z1244 96),Z5404,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z6006 u68 68),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2976,(R (R Z6755 u68 68) u74 74),Z2976,Z2976⟩⟩,⟨⟨Z377,Z4983,(R (R Z7438 u77 77) u89 89),Z377⟩,⟨Z1485,Z5547,Z1485,Z1485⟩,⟨Z2238,(R (R Z6190 u74 74) u89 89),Z2238,Z2238⟩,⟨(R Z3157 u127 127),(R Z6860 u68 68),(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨Z697,Z5083,(R Z7702 u89 89),Z697⟩,⟨(R u96 Z1656 96),Z5689,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2401,(R Z6348 u77 77),Z2401,Z2401⟩,⟨Z3572,Z6992,Z3572,Z3572⟩⟩,⟨⟨Z989,Z5240,Z989,Z989⟩,⟨Z1907,(R Z5809 u126 126),Z1907,Z1907⟩,⟨Z2673,Z6600,Z2673,Z2673⟩,⟨Z4192,Z7157,Z4192,Z4192⟩⟩⟩,⟨⟨⟨Z276,Z4921,Z7322,Z276⟩,⟨Z1360,(R Z5430 u127 127),Z1360,Z1360⟩,⟨Z2135,(R Z6044 u77 77),Z2135,Z2135⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z6776 u68 68),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z478,Z5004,(R Z7468 u77 77),Z478⟩,⟨(R u32 Z1532 32),Z5567,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2273 112),(R Z6224 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u55 Z3229 55),Z6894,(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨Z747,Z5132,(R Z7725 u89 89),Z747⟩,⟨Z1770,Z5714,Z1770,Z1770⟩,⟨(R u48 Z2456 48),Z6444,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3675,(R Z7046 u74 74),Z3675,Z3675⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5264,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z1946,(R Z5834 u127 127),Z1946,Z1946⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),Z6656,(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,⟨Z4576,(R (R Z7189 u74 74) u77 77),Z4576,Z4576⟩⟩⟩,⟨⟨⟨Z309,Z4938,(R Z7352 u89 89),Z309⟩,⟨(R Z1409 u89 89),Z5484,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2179,(R Z6104 u74 74),Z2179,Z2179⟩,⟨Z3056,(R Z6809 u68 68),Z3056,Z3056⟩⟩,⟨⟨Z561,Z5031,(R Z7580 u89 89),Z561⟩,⟨(R u32 Z1578 32),(R (R Z5586 u126 126) u127 127),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2312,Z6272,Z2312,Z2312⟩,⟨Z3392,(R Z6917 u77 77),Z3392,Z3392⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5161,Z7762,(R u48 (R u32 Z797 32) 48)⟩,⟨Z1815,Z5744,Z1815,Z1815⟩,⟨(R u112 Z2480 112),(R Z6530 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3830,(R Z7077 u77 77),Z3830,Z3830⟩⟩,⟨⟨Z1148,Z5303,Z1148,Z1148⟩,⟨Z1977,(R Z5870 u127 127),Z1977,Z1977⟩,⟨(R u55 Z2807 55),(R Z6713 u68 68),(R u55 Z2807 55),(R u55 Z2807 55)⟩,⟨Z4745,(R Z7221 u74 74),Z4745,Z4745⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u2 Z61 2) u18 18),Z4850,(R Z7258 u74 74),(R (R u2 Z61 2) u18 18)⟩,⟨(R u32 Z1215 32),(R Z5371 u126 126),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2038 48),(R Z5978 u68 68),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2933 113),(R Z6739 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z347,Z4969,(R Z7413 u77 77),Z347⟩,⟨(R u96 Z1452 96),(R Z5531 u127 127),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2226,Z6152,Z2226,Z2226⟩,⟨Z3109,(R Z6842 u68 68),Z3109,Z3109⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5063,Z7620,(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1644 96),Z5666,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2359 48),(R Z6322 u77 77),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3467,Z6964,Z3467,Z3467⟩⟩,⟨⟨Z969,Z5211,Z969,Z969⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z5784 u126 126),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2646,Z6568,Z2646,Z2646⟩,⟨Z3886,Z7131,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z161,(R Z4902 u127 127),(R Z7292 u74 74),Z161⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5412,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2113,(R Z6018 u68 68),Z2113,Z2113⟩,⟨(R (R Z2994 u114 114) u126 126),(R (R Z6759 u68 68) u74 74),(R (R Z2994 u114 114) u126 126),(R (R Z2994 u114 114) u126 126)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4992,(R Z7444 u77 77),(R (R Z401 u68 68) u104 104)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5553,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2242,(R Z6196 u74 74),Z2242,Z2242⟩,⟨Z3166,(R Z6864 u68 68),Z3166,Z3166⟩⟩,⟨⟨(R Z723 u74 74),(R Z5100 u126 126),(R Z7706 u89 89),(R Z723 u74 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5697 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2406 48),Z6411,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3614,Z7003,Z3614,Z3614⟩⟩,⟨⟨(R Z1010 u18 18),Z5248,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1919,(R Z5813 u127 127),Z1919,Z1919⟩,⟨(R Z2677 u114 114),Z6612,(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨(R Z4308 u126 126),Z7172,(R Z4308 u126 126),(R Z4308 u126 126)⟩⟩⟩,⟨⟨⟨Z283,Z4925,Z7326,Z283⟩,⟨Z1376,Z5456,Z1376,Z1376⟩,⟨Z2145,Z6068,Z2145,Z2145⟩,⟨Z3035,(R (R (R Z6782 u68 68) u77 77) u89 89),Z3035,Z3035⟩⟩,⟨⟨Z519,(R Z5011 u127 127),(R Z7473 u77 77),Z519⟩,⟨(R u96 Z1546 96),(R Z5571 u127 127),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2280 112),(R Z6232 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6902 u74 74) u77 77),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z768,Z5139,Z7733,Z768⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z5721,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2462 48),(R Z6498 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3708,(R Z7052 u74 74),Z3708,Z3708⟩⟩,⟨⟨Z1095,Z5269,Z1095,Z1095⟩,⟨Z1956,(R (R Z5852 u126 126) u127 127),Z1956,Z1956⟩,⟨Z2763,Z6670,Z2763,Z2763⟩,⟨Z4652,(R (R Z7194 u74 74) u77 77),Z4652,Z4652⟩⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z4942,Z7365,(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1413,(R Z5502 u127 127),Z1413,Z1413⟩,⟨(R Z2188 u74 74),(R Z6112 u77 77),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3067,(R Z6813 u68 68),Z3067,Z3067⟩⟩,⟨⟨Z567,(R Z5035 u127 127),(R Z7585 u89 89),Z567⟩,⟨(R u32 Z1582 32),Z5603,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2326,Z6288,Z2326,Z2326⟩,⟨Z3397,Z6923,Z3397,Z3397⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5168,Z7774,(R u112 (R u96 Z823 96) 112)⟩,⟨Z1822,(R Z5748 u126 126),Z1822,Z1822⟩,⟨(R u113 Z2511 113),Z6535,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3859,Z7097,Z3859,Z3859⟩⟩,⟨⟨(R u55 (R u21 Z1161 21) 55),Z5307,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R u55 Z1991 55),(R Z5895 u77 77),(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),(R Z6718 u68 68),(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183)⟩,⟨Z4763,(R Z7226 u74 74),Z4763,Z4763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4785,(R (R Z7242 u74 74) u89 89),(R u65 Z27 65)⟩,⟨Z1180,Z5332,Z1180,Z1180⟩,⟨Z2014,Z5950,Z2014,Z2014⟩,⟨(R u55 Z2847 55),(R Z6724 u68 68),(R u55 Z2847 55),(R u55 Z2847 55)⟩⟩,⟨⟨Z333,Z4947,Z7375,Z333⟩,⟨(R u32 Z1425 32),Z5510,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2203,Z6130,Z2203,Z2203⟩,⟨Z3081,(R (R Z6830 u68 68) u89 89),Z3081,Z3081⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),(R Z5050 u127 127),Z7591,(R (R Z612 u68 68) u74 74)⟩,⟨(R u96 Z1604 96),(R Z5631 u127 127),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2335,(R (R Z6306 u77 77) u89 89),Z2335,Z2335⟩,⟨Z3436,Z6931,Z3436,Z3436⟩⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z5184,Z7795,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨Z1840,Z5757,Z1840,Z1840⟩,⟨(R u113 Z2518 113),Z6542,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3864,(R Z7118 u89 89),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4867 u127 127),(R Z7266 u74 74),(R u65 Z129 65)⟩,⟨(R u96 Z1229 96),Z5376,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2047 48),(R Z5992 u68 68),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2959,(R Z6746 u68 68),Z2959,Z2959⟩⟩,⟨⟨Z352,Z4974,(R Z7420 u77 77),Z352⟩,⟨(R u21 Z1471 21),Z5537,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2231,Z6168,Z2231,Z2231⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z6848 u68 68),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z679,Z5068,(R Z7691 u89 89),Z679⟩,⟨(R u96 Z1649 96),Z5676,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2364 48),(R Z6330 u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3515,(R Z6984 u89 89),Z3515,Z3515⟩⟩,⟨⟨Z980,Z5225,Z980,Z980⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z5792,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z6580,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z4060,Z7145,Z4060,Z4060⟩⟩⟩,⟨⟨⟨Z247,Z4909,(R Z7300 u77 77),Z247⟩,⟨Z1317,(R (R Z5417 u126 126) u127 127),Z1317,Z1317⟩,⟨Z2122,(R Z6028 u68 68),Z2122,Z2122⟩,⟨Z3005,(R Z6766 u68 68),Z3005,Z3005⟩⟩,⟨⟨(R (R (R Z455 u74 74) u77 77) u89 89),Z4997,(R Z7454 u77 77),(R (R (R Z455 u74 74) u77 77) u89 89)⟩,⟨Z1519,Z5559,Z1519,Z1519⟩,⟨(R u48 Z2253 48),(R Z6205 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3181,(R Z6883 u68 68),Z3181,Z3181⟩⟩,⟨⟨Z738,Z5111,(R Z7715 u89 89),Z738⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R Z5705 u126 126),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2411 48),Z6420,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3619,(R Z7037 u74 74),Z3619,Z3619⟩⟩,⟨⟨(R u82 Z1019 82),(R Z5256 u126 126),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1927,Z5825,Z1927,Z1927⟩,⟨(R u113 Z2724 113),Z6628,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z4492,(R Z7179 u74 74),Z4492,Z4492⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4930,(R Z7344 u89 89),(R Z294 u66 66)⟩,⟨Z1395,Z5473,Z1395,Z1395⟩,⟨Z2162,Z6084,Z2162,Z2162⟩,⟨(R Z3048 u127 127),(R (R Z6787 u68 68) u77 77),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z550,Z5018,(R Z7480 u77 77),Z550⟩,⟨(R u96 Z1559 96),(R Z5579 u126 126),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2295,(R Z6250 u89 89),Z2295,Z2295⟩,⟨Z3330,(R Z6909 u74 74),Z3330,Z3330⟩⟩,⟨⟨(R Z773 u77 77),Z5145,Z7742,(R Z773 u77 77)⟩,⟨Z1799,(R Z5730 u126 126),Z1799,Z1799⟩,⟨(R u48 Z2471 48),(R Z6507 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3761,Z7060,Z3761,Z3761⟩⟩,⟨⟨(R u82 Z1133 82),(R Z5284 u127 127),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1967,(R (R Z5862 u126 126) u127 127),Z1967,Z1967⟩,⟨(R (R Z2782 u114 114) u126 126),Z6688,(R (R Z2782 u114 114) u126 126),(R (R Z2782 u114 114) u126 126)⟩,⟨(R Z4724 u126 126),(R (R Z7200 u74 74) u77 77),(R Z4724 u126 126),(R Z4724 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4818,(R (R Z7247 u74 74) u89 89),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R (R Z1197 u85 85) u119 119),(R Z5339 u127 127),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R (R Z2024 u104 104) u119 119),(R Z5960 u68 68),(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨(R (R Z2890 u104 104) u119 119),(R Z6730 u68 68),(R (R Z2890 u104 104) u119 119),(R (R Z2890 u104 104) u119 119)⟩⟩,⟨⟨Z340,(R Z4951 u127 127),Z7386,Z340⟩,⟨(R u32 Z1432 32),Z5524,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2209,Z6138,Z2209,Z2209⟩,⟨Z3092,(R (R Z6834 u68 68) u89 89),Z3092,Z3092⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),(R Z5055 u127 127),Z7599,(R (R Z617 u68 68) u74 74)⟩,⟨(R u32 Z1628 32),(R Z5645 u126 126),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R Z2344 u77 77),(R Z6311 u77 77),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3452,(R Z6940 u77 77),Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),(R (R Z5192 u126 126) u127 127),Z7816,(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨Z1847,Z5765,Z1847,Z1847⟩,⟨(R u113 Z2605 113),Z6548,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3876,(R Z7122 u89 89),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u2 Z153 2),Z4879,(R Z7273 u74 74),(R u2 Z153 2)⟩,⟨(R u96 Z1238 96),(R Z5389 u127 127),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2084,(R Z6000 u68 68),Z2084,Z2084⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R Z6751 u68 68) u74 74),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z360,(R Z4978 u127 127),(R (R Z7435 u77 77) u89 89),Z360⟩,⟨(R u21 Z1481 21),(R Z5541 u127 127),(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2235,(R (R Z6176 u74 74) u77 77),Z2235,Z2235⟩,⟨(R (R Z3154 u126 126) u127 127),(R Z6856 u68 68),(R (R Z3154 u126 126) u127 127),(R (R Z3154 u126 126) u127 127)⟩⟩,⟨⟨Z693,(R Z5072 u127 127),(R Z7697 u89 89),Z693⟩,⟨(R u96 Z1653 96),Z5683,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2385 112),(R Z6342 u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3533,(R Z6989 u89 89),Z3533,Z3533⟩⟩,⟨⟨(R Z985 u81 81),Z5231,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1901,Z5803,Z1901,Z1901⟩,⟨Z2664,Z6592,Z2664,Z2664⟩,⟨Z4124,Z7152,Z4124,Z4124⟩⟩⟩,⟨⟨⟨Z262,Z4914,(R Z7305 u77 77),Z262⟩,⟨(R u82 Z1348 82),Z5426,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2131,(R Z6036 u74 74),Z2131,Z2131⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z6771 u68 68),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u2 Z473 2),(R Z5001 u127 127),(R Z7459 u77 77),(R u2 Z473 2)⟩,⟨(R u32 Z1523 32),Z5563,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2260 48),(R Z6212 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u55 Z3225 55),Z6891,(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨Z742,Z5122,(R Z7721 u89 89),Z742⟩,⟨(R (R Z1762 u66 66) u114 114),Z5710,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2432 112),Z6432,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3658,(R Z7043 u74 74),Z3658,Z3658⟩⟩,⟨⟨(R u82 Z1030 82),Z5261,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1934,(R Z5831 u127 127),Z1934,Z1934⟩,⟨Z2749,Z6644,Z2749,Z2749⟩,⟨Z4560,(R Z7185 u74 74),Z4560,Z4560⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4934,(R Z7348 u89 89),(R Z299 u66 66)⟩,⟨Z1406,(R Z5479 u126 126),Z1406,Z1406⟩,⟨Z2168,Z6098,Z2168,Z2168⟩,⟨Z3052,(R (R Z6792 u68 68) u77 77),Z3052,Z3052⟩⟩,⟨⟨Z558,(R Z5028 u127 127),(R Z7488 u77 77),Z558⟩,⟨(R u32 Z1575 32),(R Z5583 u127 127),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2308,Z6260,Z2308,Z2308⟩,⟨Z3337,(R Z6914 u74 74),Z3337,Z3337⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5152,Z7757,(R u48 (R u32 Z787 32) 48)⟩,⟨Z1812,(R Z5741 u126 126),Z1812,Z1812⟩,⟨(R u112 Z2476 112),(R Z6516 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3827,Z7067,Z3827,Z3827⟩⟩,⟨⟨(R u82 Z1139 82),(R Z5291 u127 127),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R Z1972 u104 104),(R Z5867 u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u55 Z2795 55),Z6709,(R u55 Z2795 55),(R u55 Z2795 55)⟩,⟨Z4735,(R Z7218 u74 74),Z4735,Z4735⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4843,(R Z7255 u74 74),(R u2 (R u1 Z40 1) 2)⟩,⟨(R u32 Z1203 32),Z5360,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2028 u104 104) u119 119),(R Z5968 u68 68),(R (R Z2028 u104 104) u119 119),(R (R Z2028 u104 104) u119 119)⟩,⟨(R u113 Z2924 113),(R Z6735 u68 68),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z344,Z4966,Z7395,Z344⟩,⟨(R u96 Z1446 96),Z5528,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2223,Z6146,Z2223,Z2223⟩,⟨Z3104,(R Z6839 u68 68),Z3104,Z3104⟩⟩,⟨⟨Z634,Z5060,Z7612,Z634⟩,⟨(R u32 Z1638 32),Z5659,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2349 48),(R Z6318 u77 77),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3460,(R Z6960 u89 89),Z3460,Z3460⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5198,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5778 u127 127),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R Z2626 u119 119),Z6560,(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3880,Z7128,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z158,Z4898,(R Z7281 u74 74),Z158⟩,⟨(R u96 Z1245 96),Z5405,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z6008 u68 68),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2982,(R (R Z6756 u68 68) u74 74),Z2982,Z2982⟩⟩,⟨⟨Z378,Z4984,(R (R Z7439 u77 77) u89 89),Z378⟩,⟨(R u21 Z1486 21),Z5548,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2239,(R (R Z6191 u74 74) u89 89),Z2239,Z2239⟩,⟨Z3163,(R Z6861 u68 68),Z3163,Z3163⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5091,(R Z7703 u89 89),(R (R Z718 u74 74) u77 77)⟩,⟨(R u96 Z1657 96),(R Z5692 u127 127),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2402 48),(R Z6408 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3578,Z7000,Z3578,Z3578⟩⟩,⟨⟨Z999,Z5241,Z999,Z999⟩,⟨Z1911,(R Z5810 u127 127),Z1911,Z1911⟩,⟨Z2674,Z6604,Z2674,Z2674⟩,⟨Z4212,Z7161,Z4212,Z4212⟩⟩⟩,⟨⟨⟨Z277,Z4922,Z7323,Z277⟩,⟨Z1363,Z5436,Z1363,Z1363⟩,⟨Z2136,Z6052,Z2136,Z2136⟩,⟨Z3028,(R Z6777 u68 68),Z3028,Z3028⟩⟩,⟨⟨(R u2 Z479 2),Z5005,(R Z7469 u77 77),(R u2 Z479 2)⟩,⟨(R u32 Z1533 32),Z5568,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2274 112),(R Z6226 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3234,Z6895,Z3234,Z3234⟩⟩,⟨⟨Z748,Z5133,(R Z7726 u89 89),Z748⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R Z5715 u126 126),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2457 48),Z6448,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3677,(R Z7048 u74 74),Z3677,Z3677⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5265,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1948,(R Z5836 u127 127),Z1948,Z1948⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z6664,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,⟨(R Z4584 u126 126),(R (R (R Z7191 u74 74) u77 77) u89 89),(R Z4584 u126 126),(R Z4584 u126 126)⟩⟩⟩,⟨⟨⟨Z310,Z4939,Z7354,Z310⟩,⟨(R Z1410 u89 89),(R Z5487 u127 127),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2183,Z6106,Z2183,Z2183⟩,⟨Z3060,(R Z6810 u68 68),Z3060,Z3060⟩⟩,⟨⟨Z562,Z5032,(R Z7581 u89 89),Z562⟩,⟨(R u32 Z1579 32),Z5592,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2313,Z6276,Z2313,Z2313⟩,⟨Z3393,Z6919,Z3393,Z3393⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z5163 u126 126),Z7770,(R u112 (R u96 Z813 96) 112)⟩,⟨Z1817,(R Z5745 u126 126),Z1817,Z1817⟩,⟨(R u112 Z2482 112),(R Z6532 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3831,(R Z7080 u77 77),Z3831,Z3831⟩⟩,⟨⟨(R u55 (R u21 Z1152 21) 55),Z5304,(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R u55 Z1980 55),(R (R Z5871 u126 126) u127 127),(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),(R (R Z6714 u68 68) u74 74),(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183)⟩,⟨(R Z4750 u127 127),(R Z7222 u74 74),(R Z4750 u127 127),(R Z4750 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4854,(R Z7259 u74 74),(R u65 Z125 65)⟩,⟨(R u32 Z1216 32),(R Z5372 u127 127),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2039 48),(R Z5980 u68 68),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2936 113),(R Z6740 u68 68),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z348,Z4970,(R Z7414 u77 77),Z348⟩,⟨(R u96 Z1456 96),Z5532,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2227,Z6158,Z2227,Z2227⟩,⟨Z3115,(R Z6843 u68 68),Z3115,Z3115⟩⟩,⟨⟨Z671,Z5064,Z7625,Z671⟩,⟨(R u96 Z1645 96),Z5668,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2360 48),(R Z6324 u77 77),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3509,Z6965,Z3509,Z3509⟩⟩,⟨⟨Z970,Z5213,Z970,Z970⟩,⟨Z1871,(R Z5785 u127 127),Z1871,Z1871⟩,⟨Z2647,Z6570,Z2647,Z2647⟩,⟨Z3976,Z7132,Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4903 u126 126) u127 127),(R Z7294 u77 77),(R u65 Z221 65)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z5413 u126 126),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2115,(R Z6020 u68 68),Z2115,Z2115⟩,⟨(R Z2996 u114 114),(R (R Z6761 u68 68) u74 74),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z403 u104 104),Z4993,(R Z7447 u77 77),(R Z403 u104 104)⟩,⟨(R (R Z1515 u77 77) u89 89),Z5554,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2243 48),(R Z6198 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3167,(R Z6868 u68 68),Z3167,Z3167⟩⟩,⟨⟨Z724,(R Z5101 u127 127),(R Z7709 u89 89),Z724⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5700 u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2407 48),Z6412,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3615,Z7004,Z3615,Z3615⟩⟩,⟨⟨Z1014,Z5250,Z1014,Z1014⟩,⟨Z1920,(R Z5814 u126 126),Z1920,Z1920⟩,⟨(R Z2678 u114 114),Z6618,(R Z2678 u114 114),(R Z2678 u114 114)⟩,⟨Z4384,(R (R Z7173 u74 74) u77 77),Z4384,Z4384⟩⟩⟩,⟨⟨⟨Z287,Z4926,Z7327,Z287⟩,⟨Z1379,Z5459,Z1379,Z1379⟩,⟨Z2146,Z6072,Z2146,Z2146⟩,⟨Z3041,(R (R Z6783 u68 68) u77 77),Z3041,Z3041⟩⟩,⟨⟨Z522,Z5013,(R Z7474 u77 77),Z522⟩,⟨(R u96 Z1547 96),Z5573,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2281 112),(R Z6234 u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6904 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z769,Z5140,Z7734,Z769⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R Z5723 u126 126),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2463 48),(R Z6500 u89 89),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3710,(R Z7053 u77 77),Z3710,Z3710⟩⟩,⟨⟨(R u21 Z1099 21),Z5272,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1957,Z5857,Z1957,Z1957⟩,⟨Z2764,Z6672,Z2764,Z2764⟩,⟨(R Z4688 u126 126),(R (R Z7195 u74 74) u77 77),(R Z4688 u126 126),(R Z4688 u126 126)⟩⟩⟩,⟨⟨⟨Z329,Z4943,Z7369,Z329⟩,⟨(R u32 Z1414 32),Z5503,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2189,Z6118,Z2189,Z2189⟩,⟨Z3075,(R Z6815 u68 68),Z3075,Z3075⟩⟩,⟨⟨Z574,Z5036,(R Z7586 u89 89),Z574⟩,⟨(R u96 Z1599 96),Z5605,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2327,Z6290,Z2327,Z2327⟩,⟨Z3399,Z6925,Z3399,Z3399⟩⟩,⟨⟨(R u82 Z920 82),(R Z5171 u127 127),Z7777,(R u82 Z920 82)⟩,⟨Z1828,(R Z5749 u127 127),Z1828,Z1828⟩,⟨(R u113 Z2512 113),Z6536,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3860,Z7101,Z3860,Z3860⟩⟩,⟨⟨(R u55 (R u21 Z1163 21) 55),(R Z5309 u127 127),(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨(R u55 Z1993 55),Z5930,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2840,(R (R Z6720 u68 68) u89 89),Z2840,Z2840⟩,⟨(R Z4767 u127 127),(R (R Z7238 u74 74) u89 89),(R Z4767 u127 127),(R Z4767 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z4812 u127 127),(R (R Z7243 u74 74) u89 89),(R u65 Z28 65)⟩,⟨Z1191,Z5334,Z1191,Z1191⟩,⟨Z2016,(R Z5954 u68 68),Z2016,Z2016⟩,⟨Z2853,(R Z6725 u68 68),Z2853,Z2853⟩⟩,⟨⟨Z334,Z4948,Z7376,Z334⟩,⟨(R u32 Z1426 32),Z5517,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2204,Z6132,Z2204,Z2204⟩,⟨Z3082,(R (R Z6831 u68 68) u89 89),Z3082,Z3082⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z5051,Z7595,(R (R Z613 u68 68) u74 74)⟩,⟨(R u96 Z1606 96),Z5634,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2338,(R (R Z6308 u77 77) u89 89),Z2338,Z2338⟩,⟨Z3437,(R Z6933 u77 77),Z3437,Z3437⟩⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R Z5185 u126 126),Z7796,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨Z1843,Z5758,Z1843,Z1843⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),Z6543,(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩,⟨Z3873,(R Z7119 u89 89),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4871,(R Z7270 u74 74),(R u65 Z130 65)⟩,⟨(R u96 Z1232 96),Z5378,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2048 48),(R Z5994 u68 68),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2962,(R Z6747 u68 68),Z2962,Z2962⟩⟩,⟨⟨Z353,Z4975,(R Z7421 u77 77),Z353⟩,⟨(R u21 Z1475 21),Z5538,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2232,(R Z6170 u74 74),Z2232,Z2232⟩,⟨Z3151,(R Z6849 u68 68),Z3151,Z3151⟩⟩,⟨⟨Z680,Z5069,(R Z7692 u89 89),Z680⟩,⟨(R u96 Z1650 96),(R Z5678 u126 126),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2375 112),(R Z6332 u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3528,(R Z6985 u89 89),Z3528,Z3528⟩⟩,⟨⟨Z981,Z5227,Z981,Z981⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z5794 u126 126),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z6582,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z4084,Z7146,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u2 Z258 2),Z4910,(R Z7301 u77 77),(R u2 Z258 2)⟩,⟨(R Z1328 u18 18),Z5420,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2125,Z6030,Z2125,Z2125⟩,⟨Z3006,(R (R Z6768 u68 68) u89 89),Z3006,Z3006⟩⟩,⟨⟨(R u2 Z470 2),Z4998,(R Z7455 u77 77),(R u2 Z470 2)⟩,⟨(R u32 Z1520 32),Z5560,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2254 48),(R Z6206 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3182,(R Z6884 u74 74),Z3182,Z3182⟩⟩,⟨⟨Z739,(R Z5114 u127 127),(R Z7716 u89 89),Z739⟩,⟨Z1749,(R Z5706 u127 127),Z1749,Z1749⟩,⟨(R u112 Z2428 112),Z6424,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3620,(R (R Z7038 u74 74) u77 77),Z3620,Z3620⟩⟩,⟨⟨Z1022,(R Z5257 u127 127),Z1022,Z1022⟩,⟨Z1930,(R Z5826 u126 126),Z1930,Z1930⟩,⟨(R (R Z2731 u85 85) u119 119),Z6630,(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,⟨(R Z4508 u126 126),(R Z7180 u74 74),(R Z4508 u126 126),(R Z4508 u126 126)⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4931,(R Z7345 u89 89),(R Z295 u66 66)⟩,⟨Z1403,Z5475,Z1403,Z1403⟩,⟨Z2164,Z6090,Z2164,Z2164⟩,⟨Z3049,(R (R Z6788 u68 68) u77 77),Z3049,Z3049⟩⟩,⟨⟨Z551,(R Z5019 u126 126),(R Z7481 u77 77),Z551⟩,⟨Z1572,(R Z5580 u127 127),Z1572,Z1572⟩,⟨Z2300,(R Z6252 u89 89),Z2300,Z2300⟩,⟨Z3331,(R Z6910 u74 74),Z3331,Z3331⟩⟩,⟨⟨(R Z774 u77 77),(R Z5146 u126 126),Z7746,(R Z774 u77 77)⟩,⟨Z1800,(R Z5731 u127 127),Z1800,Z1800⟩,⟨(R u112 Z2472 112),(R Z6508 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3762,Z7061,Z3762,Z3762⟩⟩,⟨⟨(R u82 Z1134 82),Z5285,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1968,(R Z5864 u126 126),Z1968,Z1968⟩,⟨(R Z2783 u114 114),Z6702,(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨(R (R Z4732 u126 126) u127 127),(R (R Z7201 u74 74) u77 77),(R (R Z4732 u126 126) u127 127),(R (R Z4732 u126 126) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4819,(R Z7248 u74 74),(R u2 (R u1 Z36 1) 2)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5342,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R Z2025 u104 104),(R (R Z5962 u68 68) u74 74),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2891 u104 104) u119 119),(R (R Z6731 u68 68) u74 74),(R (R Z2891 u104 104) u119 119),(R (R Z2891 u104 104) u119 119)⟩⟩,⟨⟨Z341,Z4952,Z7389,Z341⟩,⟨(R u96 Z1440 96),Z5525,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2217,Z6140,Z2217,Z2217⟩,⟨Z3099,(R (R Z6836 u68 68) u89 89),Z3099,Z3099⟩⟩,⟨⟨Z621,(R (R Z5056 u126 126) u127 127),Z7600,Z621⟩,⟨(R u32 Z1629 32),(R Z5649 u127 127),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2345 u77 77),(R Z6313 u77 77),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3454,(R Z6941 u77 77),Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5195,Z7824,(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1852,(R Z5767 u127 127),Z1852,Z1852⟩,⟨(R u113 Z2615 113),Z6550,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3877,(R Z7123 u89 89),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u2 Z154 2),(R Z4888 u127 127),(R Z7275 u74 74),(R u2 Z154 2)⟩,⟨(R u96 Z1241 96),Z5393,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z6002 u68 68),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z6753 u68 68) u74 74) u89 89),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z366,Z4979,(R (R Z7436 u77 77) u89 89),Z366⟩,⟨(R u21 Z1483 21),Z5543,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2236,(R Z6182 u74 74),Z2236,Z2236⟩,⟨(R (R Z3155 u126 126) u127 127),(R Z6857 u68 68),(R (R Z3155 u126 126) u127 127),(R (R Z3155 u126 126) u127 127)⟩⟩,⟨⟨Z694,Z5077,(R Z7698 u89 89),Z694⟩,⟨(R u96 Z1654 96),Z5684,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2387 112),(R Z6344 u77 77),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3564,(R Z6990 u89 89),Z3564,Z3564⟩⟩,⟨⟨(R Z986 u81 81),Z5235,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1905,(R Z5805 u126 126),Z1905,Z1905⟩,⟨Z2671,Z6594,Z2671,Z2671⟩,⟨Z4152,Z7153,Z4152,Z4152⟩⟩⟩,⟨⟨⟨Z263,Z4915,(R Z7306 u77 77),Z263⟩,⟨(R u82 Z1351 82),Z5427,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2133,Z6040,Z2133,Z2133⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z6773 u68 68),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z475,Z5002,(R Z7460 u77 77),Z475⟩,⟨(R u32 Z1530 32),(R Z5564 u126 126),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2261 48),(R Z6216 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u55 Z3226 55),Z6892,(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨Z743,(R Z5126 u127 127),(R Z7722 u89 89),Z743⟩,⟨(R (R Z1763 u66 66) u114 114),Z5712,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2434 112),Z6437,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3660,(R Z7044 u74 74),Z3660,Z3660⟩⟩,⟨⟨(R Z1040 u68 68),Z5262,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1937,Z5832,Z1937,Z1937⟩,⟨Z2750,Z6648,Z2750,Z2750⟩,⟨Z4564,(R Z7186 u74 74),Z4564,Z4564⟩⟩⟩,⟨⟨⟨Z300,(R Z4935 u126 126),(R Z7350 u89 89),Z300⟩,⟨(R Z1407 u89 89),(R Z5480 u127 127),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2170,Z6100,Z2170,Z2170⟩,⟨Z3054,(R (R Z6807 u68 68) u89 89),Z3054,Z3054⟩⟩,⟨⟨Z559,Z5029,(R Z7578 u89 89),Z559⟩,⟨(R u32 Z1576 32),(R Z5584 u126 126),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2309,Z6262,Z2309,Z2309⟩,⟨Z3339,(R Z6915 u74 74),Z3339,Z3339⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5158,Z7758,(R u48 (R u32 Z793 32) 48)⟩,⟨Z1813,(R Z5742 u127 127),Z1813,Z1813⟩,⟨(R u112 Z2477 112),(R Z6524 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3828,(R Z7073 u77 77),Z3828,Z3828⟩⟩,⟨⟨(R u82 Z1140 82),Z5293,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R Z1974 u104 104),(R (R Z5868 u126 126) u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u55 Z2796 55),Z6710,(R u55 Z2796 55),(R u55 Z2796 55)⟩,⟨Z4737,(R Z7219 u74 74),Z4737,Z4737⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),(R Z4848 u127 127),(R Z7256 u74 74),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u32 Z1209 32),(R Z5362 u127 127),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2032 48),(R (R Z5970 u68 68) u77 77),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2927 113),(R (R Z6737 u68 68) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z345,Z4967,Z7396,Z345⟩,⟨(R u96 Z1450 96),Z5529,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2224,Z6148,Z2224,Z2224⟩,⟨Z3105,(R Z6840 u68 68),Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5061,Z7616,(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1642 32),(R Z5661 u126 126),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2351 48),(R Z6320 u77 77),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3464,Z6961,Z3464,Z3464⟩⟩,⟨⟨Z967,Z5203,Z967,Z967⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5781 u126 126),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2628,Z6562,Z2628,Z2628⟩,⟨Z3881,Z7129,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z159,(R Z4900 u127 127),(R Z7282 u74 74),Z159⟩,⟨(R u96 Z1247 96),(R Z5410 u126 126),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2110,(R Z6010 u68 68),Z2110,Z2110⟩,⟨Z2988,(R (R Z6757 u68 68) u74 74),Z2988,Z2988⟩⟩,⟨⟨Z379,Z4985,(R (R Z7442 u77 77) u89 89),Z379⟩,⟨Z1489,(R Z5550 u127 127),Z1489,Z1489⟩,⟨Z2240,(R (R Z6192 u74 74) u89 89),Z2240,Z2240⟩,⟨Z3164,(R Z6862 u68 68),Z3164,Z3164⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5093,(R Z7704 u89 89),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1658 96),Z5694,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2404 48),Z6409,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3589,Z7001,Z3589,Z3589⟩⟩,⟨⟨Z1008,Z5242,Z1008,Z1008⟩,⟨Z1912,Z5811,Z1912,Z1912⟩,⟨(R Z2675 u114 114),Z6606,(R Z2675 u114 114),(R Z2675 u114 114)⟩,⟨Z4232,Z7162,Z4232,Z4232⟩⟩⟩,⟨⟨⟨Z281,Z4923,Z7324,Z281⟩,⟨Z1374,(R Z5453 u127 127),Z1374,Z1374⟩,⟨Z2138,Z6062,Z2138,Z2138⟩,⟨Z3029,(R Z6778 u68 68),Z3029,Z3029⟩⟩,⟨⟨Z512,Z5006,(R Z7471 u77 77),Z512⟩,⟨(R u32 Z1534 32),Z5569,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2275 112),(R Z6228 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3264,Z6899,Z3264,Z3264⟩⟩,⟨⟨Z749,(R Z5137 u127 127),(R Z7730 u89 89),Z749⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),(R Z5716 u127 127),(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u48 Z2458 48),(R Z6496 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3680,(R Z7050 u74 74),Z3680,Z3680⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R Z5266 u126 126),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1950,(R (R Z5837 u126 126) u127 127),Z1950,Z1950⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z6666,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,⟨Z4600,(R (R Z7192 u74 74) u77 77),Z4600,Z4600⟩⟩⟩,⟨⟨⟨Z320,Z4940,Z7362,Z320⟩,⟨Z1411,Z5499,Z1411,Z1411⟩,⟨(R Z2184 u74 74),Z6108,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3061,(R Z6811 u68 68),Z3061,Z3061⟩⟩,⟨⟨Z563,Z5033,(R Z7582 u89 89),Z563⟩,⟨(R u32 Z1580 32),(R Z5597 u127 127),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2314,Z6284,Z2314,Z2314⟩,⟨Z3394,(R Z6921 u89 89),Z3394,Z3394⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z5164 u127 127),Z7771,(R u112 (R u96 Z819 96) 112)⟩,⟨Z1818,(R Z5746 u127 127),Z1818,Z1818⟩,⟨(R u112 Z2483 112),Z6533,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3832,(R Z7081 u77 77),Z3832,Z3832⟩⟩,⟨⟨(R u55 Z1155 55),(R Z5305 u126 126),(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u55 Z1989 55),(R (R Z5872 u126 126) u127 127),(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),(R Z6715 u68 68),(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183)⟩,⟨Z4751,(R Z7224 u74 74),Z4751,Z4751⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R Z4857 u126 126),(R Z7260 u74 74),(R u65 Z126 65)⟩,⟨(R u32 Z1218 32),Z5373,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2041 48),(R (R Z5986 u68 68) u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2942 u89 89),(R Z6741 u68 68),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z349,Z4971,(R Z7416 u77 77),Z349⟩,⟨(R u96 Z1457 96),Z5533,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2228,Z6160,Z2228,Z2228⟩,⟨Z3121,(R Z6845 u68 68),Z3121,Z3121⟩⟩,⟨⟨Z676,Z5065,(R Z7688 u89 89),Z676⟩,⟨(R u96 Z1646 96),Z5669,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2361 48),(R Z6325 u77 77),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3510,Z6969,Z3510,Z3510⟩⟩,⟨⟨Z971,Z5217,Z971,Z971⟩,⟨Z1873,(R Z5787 u127 127),Z1873,Z1873⟩,⟨Z2648,Z6572,Z2648,Z2648⟩,⟨Z3988,Z7135,Z3988,Z3988⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4904,(R (R Z7296 u77 77) u89 89),(R u65 Z227 65)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R Z5414 u127 127),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2116,(R Z6022 u68 68),Z2116,Z2116⟩,⟨(R (R Z2997 u114 114) u126 126),(R (R Z6762 u68 68) u74 74),(R (R Z2997 u114 114) u126 126),(R (R Z2997 u114 114) u126 126)⟩⟩,⟨⟨(R (R Z404 u68 68) u104 104),Z4994,(R Z7451 u77 77),(R (R Z404 u68 68) u104 104)⟩,⟨(R (R Z1516 u77 77) u85 85),Z5555,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2247 48),(R Z6200 u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3175,(R Z6873 u68 68),Z3175,Z3175⟩⟩,⟨⟨Z735,Z5104,(R Z7710 u89 89),Z735⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5701 u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2408 48),Z6415,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3616,Z7010,Z3616,Z3616⟩⟩,⟨⟨(R Z1015 u18 18),Z5252,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1922,(R Z5815 u127 127),Z1922,Z1922⟩,⟨(R Z2680 u114 114),Z6620,(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z4400,(R Z7175 u74 74),Z4400,Z4400⟩⟩⟩,⟨⟨⟨Z288,Z4927,Z7330,Z288⟩,⟨Z1380,(R Z5462 u126 126),Z1380,Z1380⟩,⟨Z2156,Z6074,Z2156,Z2156⟩,⟨Z3045,(R (R Z6784 u68 68) u77 77),Z3045,Z3045⟩⟩,⟨⟨Z531,Z5014,(R Z7476 u77 77),Z531⟩,⟨(R u96 Z1548 96),Z5574,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2285 112),(R Z6236 u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z6906 u74 74) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z770,Z5141,Z7735,Z770⟩,⟨Z1796,(R Z5724 u127 127),Z1796,Z1796⟩,⟨(R u48 Z2466 48),(R Z6502 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3758,Z7055,Z3758,Z3758⟩⟩,⟨⟨(R u21 Z1104 21),Z5280,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1958,(R Z5858 u126 126),Z1958,Z1958⟩,⟨Z2770,Z6680,Z2770,Z2770⟩,⟨(R Z4692 u127 127),(R (R Z7196 u74 74) u77 77),(R Z4692 u127 127),(R Z4692 u127 127)⟩⟩⟩,⟨⟨⟨Z330,Z4944,Z7371,Z330⟩,⟨(R u32 Z1418 32),(R Z5505 u127 127),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2192,Z6120,Z2192,Z2192⟩,⟨Z3077,(R Z6816 u68 68),Z3077,Z3077⟩⟩,⟨⟨Z588,Z5042,(R Z7587 u89 89),Z588⟩,⟨(R u96 Z1600 96),Z5608,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2329,Z6292,Z2329,Z2329⟩,⟨Z3432,Z6926,Z3432,Z3432⟩⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z5173,Z7784,(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1832,(R Z5750 u126 126),Z1832,Z1832⟩,⟨(R u113 Z2513 113),Z6538,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3861,Z7104,Z3861,Z3861⟩⟩,⟨⟨(R u55 (R u21 Z1164 21) 55),(R (R Z5312 u126 126) u127 127),(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R u55 Z1994 55),Z5934,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R u55 Z2841 55),(R Z6721 u68 68),(R u55 Z2841 55),(R u55 Z2841 55)⟩,⟨Z4773,(R (R Z7239 u74 74) u89 89),Z4773,Z4773⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36191 ok36191)
