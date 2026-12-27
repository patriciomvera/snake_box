import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s28841 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 927853684363739212) (lf 1204363) (lf 1204363)) (node (lf 7583703081) (lf 8855355984270085161004) (lf 7583703081) (lf 7583703081)) (node (lf 16174948497) (lf 141303753916438) (lf 16174948497) (lf 16174948497)) (node (lf 9445854497302812229816) (lf 9224281845351552991252) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 26939175854093) (lf 6346382606463792283672) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416639145) (lf 8855364996966898057270) (lf 12416639145) (lf 12416639145)) (node (lf 8120901657) (lf 141301337702450) (lf 8120901657) (lf 8120901657)) (node (lf 3490073) (lf 1044919782924910618) (lf 3490073) (lf 3490073))) (node (node (lf 87421711769747) (lf 7896026204447548293148) (lf 87421711769747) (lf 87421711769747)) (node (lf 516145) (lf 9150666041026793046100) (lf 516145) (lf 516145)) (node (lf 1990885) (lf 909804095509135372) (lf 1990885) (lf 1990885)) (node (lf 3441021) (lf 107756703334438) (lf 3441021) (lf 3441021))) (node (node (lf 29140078370853) (lf 9150422816960100646942) (lf 29140078370853) (lf 29140078370853)) (node (lf 6040436811) (lf 141296773922830) (lf 6040436811) (lf 6040436811)) (node (lf 1153054011731804368) (lf 1107963581577871374) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 900812295390167080))) (node (node (node (lf 109962438312080) (lf 1135039058432458864) (lf 109962438312080) (lf 109962438312080)) (node (lf 1482805) (lf 9298239971626505338924) (lf 1482805) (lf 1482805)) (node (lf 981902380739747986) (lf 1157555956453589018) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9298289549712696230074) (lf 111055640756246) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161240211) (lf 9297870665461944008728) (lf 14161240211) (lf 14161240211)) (node (lf 67623924949019) (lf 8855355991966666555450) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626341195859) (lf 1157560357318737988) (lf 67626341195859) (lf 67626341195859)) (node (lf 3506485) (lf 945840589646479386) (lf 3506485) (lf 3506485))) (node (node (lf 8043618171440365453450) (lf 8043735265026314502172) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1515681) (lf 9298276037806919712880) (lf 1515681) (lf 1515681)) (node (lf 65978214719528) (lf 666610811652964366) (lf 65978214719528) (lf 65978214719528)) (node (lf 810737552788455440) (lf 1071967769371164710) (lf 810737552788455440) (lf 810737552788455440))) (node (node (lf 15637881001) (lf 9298140884738121613342) (lf 15637881001) (lf 15637881001)) (node (lf 42336231399437) (lf 1157559254183215118) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727329169461) (lf 9002956941965119864846) (lf 68727329169461) (lf 68727329169461)) (lf 819750800632234030))) (node (node (node (lf 112709673787531) (lf 7822122127965194256400) (lf 112709673787531) (lf 112709673787531)) (node (lf 134153036538004) (lf 8043708253324154880046) (lf 134153036538004) (lf 134153036538004)) (node (lf 134704470319301) (lf 141300398063652) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826975227999) (lf 107756703334422) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 117108525703317) (lf 9150666008041444212760) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094074925) (lf 1080966173606936634) (lf 4094074925) (lf 4094074925)) (node (lf 6241869901) (lf 1157559260223012968) (lf 6241869901) (lf 6241869901)) (node (lf 3359055) (lf 107756703236132) (lf 3359055) (lf 3359055))) (node (node (lf 720662262378037388) (lf 6641602572536254922782) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 116561924391109) (lf 76968028717068) (lf 116561924391109) (lf 116561924391109)) (node (lf 8389533773) (lf 882783596853772302) (lf 8389533773) (lf 8389533773)) (node (lf 981874339165716504) (lf 1044946171204288562) (lf 981874339165716504) (lf 981874339165716504))) (node (node (lf 4094009357) (lf 9298239969427482083368) (lf 4094009357) (lf 4094009357)) (node (lf 61029271330891) (lf 1157532866306408468) (lf 61029271330891) (lf 61029271330891)) (node (lf 9298276040563618382004) (lf 693635709025861652) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 954862087988478004))) (node (node (node (lf 43432789811215) (lf 9297933711458680799248) (lf 43432789811215) (lf 43432789811215)) (node (lf 135252682408119) (lf 8043618184630142189620) (lf 135252682408119) (lf 135252682408119)) (node (lf 12618104422856315822102) (lf 107762944606246) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 3449251) (lf 1107996566926999574) (lf 3449251) (lf 3449251))) (node (node (lf 1253401) (lf 8043492070646436053020) (lf 1253401) (lf 1253401)) (node (lf 4228341807) (lf 9298122895628379537484) (lf 4228341807) (lf 4228341807)) (node (lf 8523603999) (lf 639588115450806284) (lf 8523603999) (lf 8523603999)) (node (lf 3408241) (lf 1044942872669356068) (lf 3408241) (lf 3408241))) (node (node (lf 86441664369572614550765582) (lf 783713205037154334) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 15638012101) (lf 1157552656979132428) (lf 15638012101) (lf 15638012101)) (node (lf 69276682272814) (lf 9224065669270903930894) (lf 69276682272814) (lf 69276682272814)) (node (lf 774708756708950046) (lf 9224471026222716846154) (lf 774708756708950046) (lf 774708756708950046))) (node (node (lf 91277957943850287122137102) (lf 9150395803058917769260) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436465225) (lf 2550407190) (lf 5436465225) (lf 5436465225)) (node (lf 136356019716310) (lf 1098959680723795988) (lf 136356019716310) (lf 136356019716310)) (lf 100066497904694)))) (node (node (node (node (lf 188431) (lf 1135019267223158860) (lf 188431) (lf 188431)) (node (lf 11879702673) (lf 8855364991469339918380) (lf 11879702673) (lf 11879702673)) (node (lf 49483795300435) (lf 88521021095962) (lf 49483795300435) (lf 49483795300435)) (node (lf 69827377979483) (lf 84665750994966) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 10035389090458612408334) (lf 7895909108658213191704) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12416622745) (lf 963870384271835190) (lf 12416622745) (lf 12416622745)) (node (lf 14564384921) (lf 134151224066098) (lf 14564384921) (lf 14564384921)) (node (lf 3440925) (lf 1125984577425539098) (lf 3440925) (lf 3440925))) (node (node (lf 120407060603027) (lf 7600896313666168111132) (lf 120407060603027) (lf 120407060603027)) (node (lf 401441) (lf 1135023662786642004) (lf 401441) (lf 401441)) (node (lf 1990819) (lf 1098955282677268492) (lf 1990819) (lf 1990819)) (node (lf 3359103) (lf 130849266090022) (lf 3359103) (lf 3359103))) (node (node (lf 3490021413) (lf 8855355976573503766558) (lf 3490021413) (lf 3490021413)) (node (lf 129207314784459) (lf 78073983025166) (lf 129207314784459) (lf 129207314784459)) (node (lf 1153054011328954544) (lf 945833992576712718) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 810742501865848876))) (node (node (node (lf 10403045515) (lf 138549404876924) (lf 10403045515) (lf 10403045515)) (node (lf 64324987412517) (lf 1135001672554086444) (lf 64324987412517) (lf 64324987412517)) (node (lf 1744981) (lf 1125988427864424474) (lf 1744981) (lf 1744981)) (node (lf 8389615709) (lf 134148203511830) (lf 8389615709) (lf 8389615709))) (node (node (lf 46731190542357) (lf 774702707247513624) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001528610971) (lf 8855364999165921312826) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626072629275) (lf 1044946175029739594) (lf 67626072629275) (lf 67626072629275)) (node (lf 3375425) (lf 7453367395972985421850) (lf 3375425) (lf 3375425))) (node (node (lf 33537051025429) (lf 8855419025868775440412) (lf 33537051025429) (lf 33537051025429)) (node (lf 2105505) (lf 88520619204628) (lf 2105505) (lf 2105505)) (node (lf 136905372803273) (lf 666610813532012558) (lf 136905372803273) (lf 136905372803273)) (node (lf 927831143100301328) (lf 1044950569250865190) (lf 927831143100301328) (lf 927831143100301328))) (node (node (lf 376876) (lf 1080950780444147742) (lf 376876) (lf 376876)) (node (lf 44535388872717) (lf 88520618328084) (lf 44535388872717) (lf 44535388872717)) (node (lf 68177573347380) (lf 9224480000436622770190) (lf 68177573347380) (lf 68177573347380)) (lf 927837191689322542))) (node (node (node (lf 95118293082253) (lf 6346391609265000529936) (lf 95118293082253) (lf 95118293082253)) (node (lf 31339772796951) (lf 927837189206294574) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311307415701) (lf 141301337702436) (lf 119311307415701) (lf 119311307415701)) (node (lf 115457138711704186634616894) (lf 134148203626518) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 954862087250813074) (lf 1134990677437808664) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8389107741) (lf 9298077857433082495048) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 1157559260625666158) (lf 8389369941) (lf 8389369941)) (node (lf 3424597) (lf 130849265991716) (lf 3424597) (lf 3424597))) (node (node (lf 1302559) (lf 7822194193255813709854) (lf 1302559) (lf 1302559)) (node (lf 14430101705) (lf 1157509776025010188) (lf 14430101705) (lf 14430101705)) (node (lf 8322416716) (lf 1098956382188781582) (lf 8322416716) (lf 8322416716)) (node (lf 783715955829489692) (lf 1044950569250865202) (lf 783715955829489692) (lf 783715955829489692))) (node (node (lf 103365905588364) (lf 6862972516317008347180) (lf 103365905588364) (lf 103365905588364)) (node (lf 131405666967755) (lf 1157536164841340948) (lf 131405666967755) (lf 131405666967755)) (node (lf 2023543) (lf 81367216193556) (lf 2023543) (lf 2023543)) (lf 1135006073083625524))) (node (node (node (lf 87420906365067) (lf 7527109330774125920272) (lf 87420906365067) (lf 87420906365067)) (node (lf 16510337207) (lf 8855392017465150701620) (lf 16510337207) (lf 16510337207)) (node (lf 16577650899) (lf 141301337702438) (lf 16577650899) (lf 16577650899)) (node (lf 3358983) (lf 1108000964973576214) (lf 3358983) (lf 3358983))) (node (node (lf 10330573028833030774806) (lf 711654511487467548) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4228309023) (lf 9298239989218691383372) (lf 4228309023) (lf 4228309023)) (node (lf 761945) (lf 666609712141336588) (lf 761945) (lf 761945)) (node (lf 3506545) (lf 1098989367538040868) (lf 3506545) (lf 3506545))) (node (node (lf 104464343359642) (lf 6863008537417445982238) (lf 104464343359642) (lf 104464343359642)) (node (lf 1777865) (lf 1125988426924900364) (lf 1777865) (lf 1777865)) (node (lf 131957436268750) (lf 909805195020763150) (lf 131957436268750) (lf 131957436268750)) (lf 837759151492251678)) (node (node (lf 130853696299150) (lf 7527109346167288709164) (lf 130853696299150) (lf 130853696299150)) (node (lf 7583965257) (lf 17247387670) (lf 7583965257) (lf 7583965257)) (node (lf 135805928128694) (lf 945837291111596052) (lf 135805928128694) (lf 135805928128694)) (lf 954865386523361338)))) (node (node (node (node (lf 11342651537) (lf 113260637438030) (lf 11342651537) (lf 11342651537)) (node (lf 16174686381) (lf 9298113870836938735660) (lf 16174686381) (lf 16174686381)) (node (lf 120410953392339) (lf 882794047985975322) (lf 120410953392339) (lf 120410953392339)) (node (lf 69277555056730) (lf 1044919782924828694) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 11879456911) (lf 6346391613663047041048) (lf 11879456911) (lf 11879456911)) (node (lf 16711622809) (lf 1080963974583681078) (lf 16711622809) (lf 16711622809)) (node (lf 16711885001) (lf 141304022384690) (lf 16711885001) (lf 16711885001)) (node (lf 3359007) (lf 945840589646381082) (lf 3359007) (lf 3359007))) (node (node (lf 102815008776339) (lf 9150422815860589019164) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564849) (lf 9298276023513268551766) (lf 1564849) (lf 1564849)) (node (lf 16443547845) (lf 945832893064986636) (lf 16443547845) (lf 16443547845)) (node (lf 3473791) (lf 909834881834975270) (lf 3473791) (lf 3473791))) (node (node (lf 3691372583) (lf 9298086841542593069086) (lf 3691372583) (lf 3691372583)) (node (lf 1053962173398221003) (lf 909815644944941070) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16846348531) (lf 1125977980355887118) (lf 16846348531) (lf 16846348531)) (lf 918828892922937388))) (node (node (node (lf 1155085) (lf 6420151563962208682000) (lf 1155085) (lf 1155085)) (node (lf 64325524299813) (lf 7600896323561772761134) (lf 64325524299813) (lf 64325524299813)) (node (lf 46734814781461) (lf 8657354788) (lf 46734814781461) (lf 46734814781461)) (node (lf 114852675792889672658288700) (lf 107756703236118) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 46182978224149) (lf 819738703521300504) (lf 46182978224149) (lf 46182978224149)) (node (lf 1126004373065261210) (lf 8043744288718243676218) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138003407855771) (lf 1157560357721391178) (lf 138003407855771) (lf 138003407855771)) (node (lf 3506497) (lf 7748542322750639390746) (lf 3506497) (lf 3506497))) (node (node (lf 85837127537679366701088780) (lf 9298239962830412316700) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 46184589230149) (lf 141302814277665) (lf 46184589230149) (lf 46184589230149)) (node (lf 1117024664621449416) (lf 8781316789903305113614) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 734173610880778264) (lf 1071984262045827110) (lf 734173610880778264) (lf 734173610880778264))) (node (node (lf 3288703013) (lf 8043618178033072422952) (lf 3288703013) (lf 3288703013)) (node (lf 114912724082829) (lf 81366276644884) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104933028021) (lf 882786895388655636) (lf 139104933028021) (lf 139104933028021)) (lf 1080959579020197934))) (node (node (node (lf 774704907479523466) (lf 7526983229984559317008) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 34638307680279) (lf 9298276001523035996206) (lf 34638307680279) (lf 34638307680279)) (node (lf 972894631594852500) (lf 141303619682340) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1056895) (lf 945863679390810134) (lf 1056895) (lf 1056895))) (node (node (lf 30238650343447) (lf 6641539521041959993372) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091067) (lf 1080973870188331080) (lf 16980091067) (lf 16980091067)) (node (lf 8389369885) (lf 1157560360539963508) (lf 8389369885) (lf 8389369885)) (node (lf 3539291) (lf 107756703334436) (lf 3539291) (lf 3539291))) (node (node (lf 34636696870927) (lf 774706005782396958) (lf 34636696870927) (lf 34636696870927)) (node (lf 1753294) (lf 88520081588236) (lf 1753294) (lf 1753294)) (node (lf 1957999) (lf 693632410490978318) (lf 1957999) (lf 1957999)) (node (lf 900809546141335580) (lf 1099005860212703282) (lf 900809546141335580) (lf 900809546141335580))) (node (node (lf 3288719399) (lf 8855220876281263800364) (lf 3288719399) (lf 3288719399)) (node (lf 131405666967695) (lf 1098966829697499156) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826975031351) (lf 1107966880112738324) (lf 69826975031351) (lf 69826975031351)) (lf 918834390481076278))) (node (node (node (lf 113811198713999) (lf 8855364976076177129488) (lf 113811198713999) (lf 113811198713999)) (node (lf 8120639543) (lf 9150666023434607001652) (lf 8120639543) (lf 8120639543)) (node (lf 5973401673) (lf 141303619682342) (lf 5973401673) (lf 5973401673)) (node (lf 3440913) (lf 1108016358136594454) (lf 3440913) (lf 3440913))) (node (node (lf 972878685320454292) (lf 9297933718055750565916) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12819325111) (lf 8855419053356566134862) (lf 12819325111) (lf 12819325111)) (node (lf 106390194915959185433296928) (lf 9002677717688710758412) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3424633) (lf 1098993765584617508) (lf 3424633) (lf 3424633))) (node (node (lf 270367) (lf 819742002056183838) (lf 270367) (lf 270367)) (node (lf 15638012101) (lf 666610818833612814) (lf 15638012101) (lf 15638012101)) (node (lf 131407344681134) (lf 1098956382188896270) (lf 131407344681134) (lf 131407344681134)) (lf 954852741804097566)) (node (node (lf 3288719405) (lf 9150422824656682041388) (lf 3288719405) (lf 3288719405)) (node (lf 14027448521) (lf 111061479538710) (lf 14027448521) (lf 14027448521)) (node (lf 66528440295481) (lf 1107966880112853012) (lf 66528440295481) (lf 66528440295481)) (lf 1116994973108994106)))) (node (node (node (node (lf 11275534480) (lf 116559172321364) (lf 11275534480) (lf 11275534480)) (node (lf 32439284441139) (lf 8855419034664868462636) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605361377491) (lf 1157540563290570778) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135045111048913114) (lf 1125984577425457174) (lf 1135045111048913114) (lf 1135045111048913114))) (node (node (lf 14027202705) (lf 7526983234382605828120) (lf 14027202705) (lf 14027202705)) (node (lf 4228341811) (lf 8043681238323460374586) (lf 4228341811) (lf 4228341811)) (node (lf 51133398278219) (lf 1157552660737228868) (lf 51133398278219) (lf 51133398278219)) (node (lf 3506473) (lf 1107970178647638042) (lf 3506473) (lf 3506473))) (node (node (lf 6862900449933387776138) (lf 7822338307344378200092) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1548465) (lf 1080983765792981082) (lf 1548465) (lf 1548465)) (node (lf 66528037642281) (lf 1125976880844161036) (lf 66528037642281) (lf 66528037642281)) (node (lf 734172510832263184) (lf 1098986069003108390) (lf 734172510832263184) (lf 734172510832263184))) (node (node (lf 57727649128485) (lf 8855401012569777553438) (lf 57727649128485) (lf 57727649128485)) (node (lf 1053962173398212746) (lf 1157552657113350158) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 2007157) (lf 8781559984283183562766) (lf 2007157) (lf 2007157)) (lf 1116987276527599660))) (node (node (node (lf 42334217805837) (lf 684626316653428752) (lf 42334217805837) (lf 42334217805837)) (node (lf 103366442524820) (lf 837765196658720814) (lf 103366442524820) (lf 103366442524820)) (node (lf 102762974726248130400518164) (lf 17247387684) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140754468896956) (lf 130849265991702) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 99516339626131) (lf 9298077831044803428376) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094124085) (lf 9298140900131284402234) (lf 4094124085) (lf 4094124085)) (node (lf 137453652033690) (lf 1157559258746617938) (lf 137453652033690) (lf 137453652033690)) (node (lf 3424585) (lf 9224281848650087874586) (lf 3424585) (lf 3424585))) (node (node (lf 86322065875085) (lf 6346436652957855711262) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747322053) (lf 639588115115261964) (lf 117111747322053) (lf 117111747322053)) (node (lf 16846282987) (lf 693632409685639182) (lf 16846282987) (lf 16846282987)) (node (lf 837759151089598488) (lf 1126030756914511910) (lf 837759151089598488) (lf 837759151089598488))) (node (node (lf 499757) (lf 9298077839840896450600) (lf 499757) (lf 499757)) (node (lf 114362968260748) (lf 141297176592404) (lf 114362968260748) (lf 114362968260748)) (node (lf 139104664330421) (lf 1071938082556788756) (lf 139104664330421) (lf 139104664330421)) (lf 819754099167117364))) (node (node (node (lf 918828892453732493) (lf 6862963493724590800912) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 65425170161703) (lf 9150404814656219037748) (lf 65425170161703) (lf 65425170161703)) (node (lf 65426915254355) (lf 3355754529) (lf 65426915254355) (lf 65426915254355)) (node (lf 2105597) (lf 1126007667169984534) (lf 2105597) (lf 2105597))) (node (node (lf 3691241495) (lf 7526983236581629083676) (lf 3691241495) (lf 3691241495)) (node (lf 12684992669) (lf 9298086866831360507980) (lf 12684992669) (lf 12684992669)) (node (lf 8523604055) (lf 5460875833932270125068) (lf 8523604055) (lf 8523604055)) (node (lf 3473761) (lf 130849266090020) (lf 3473761) (lf 3473761))) (node (node (lf 52228882882575) (lf 7600842271570151194654) (lf 52228882882575) (lf 52228882882575)) (node (lf 1477237858288402505) (lf 1157532865769537548) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 69826438094895) (lf 8559982882616152113166) (lf 69826438094895) (lf 69826438094895)) (node (lf 1116982328255512604) (lf 8781695121958818873412) (lf 1116982328255512604) (lf 1116982328255512604))) (node (node (lf 7449468967) (lf 6862999537914772619308) (lf 7449468967) (lf 7449468967)) (node (lf 16040714383) (lf 1157562553120800788) (lf 16040714383) (lf 16040714383)) (node (lf 69277219209270) (lf 909808493555662868) (lf 69277219209270) (lf 69277219209270)) (lf 981884785264377910))) (node (node (node (lf 927828394321764490) (lf 1080943083862753296) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3825541145) (lf 8043618185729653817398) (lf 3825541145) (lf 3825541145)) (node (lf 8120901717) (lf 141300398063666) (lf 8120901717) (lf 8120901717)) (node (lf 3375385) (lf 84664945770522) (lf 3375385) (lf 3375385))) (node (node (lf 50031738724379) (lf 6862999529118679597084) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292319) (lf 9298276019115222040654) (lf 12819292319) (lf 12819292319)) (node (lf 2105553) (lf 693631311784656908) (lf 2105553) (lf 2105553)) (node (lf 3539321) (lf 1099009158747635748) (lf 3539321) (lf 3539321))) (node (node (lf 1319071) (lf 7822257243650597011486) (lf 1319071) (lf 1319071)) (node (lf 50033081294923) (lf 693632416597884942) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584210993) (lf 945833992576614414) (lf 7584210993) (lf 7584210993)) (lf 1116982328389730334)) (node (node (lf 3288703017) (lf 900814491930394668) (lf 3288703017) (lf 3288703017)) (node (lf 16174948557) (lf 141302814277654) (lf 16174948557) (lf 16174948557)) (node (lf 113643749955257345633878072) (lf 7748542319452104507412) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 981894680869027912))))) (node (node (node (node (node (lf 1335435) (lf 954875282128011340) (lf 1335435) (lf 1335435)) (node (lf 7583703057) (lf 9150503889449974857772) (lf 7583703057) (lf 7583703057)) (node (lf 8855378520966094717072) (lf 137449758998550) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9445854497302006923448) (lf 9003056024455457079316) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 44531361898509) (lf 6715317487938654404632) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416639129) (lf 9150512902146787754038) (lf 12416639129) (lf 12416639129)) (node (lf 14564384981) (lf 127554154201138) (lf 14564384981) (lf 14564384981)) (node (lf 3522841) (lf 1071941381091786778) (lf 3522841) (lf 3522841))) (node (node (lf 102815008792731) (lf 819740902544556060) (lf 102815008792731) (lf 102815008792731)) (node (lf 516129) (lf 9298239993616737894484) (lf 516129) (lf 516129)) (node (lf 1876131) (lf 945832893064970252) (lf 1876131) (lf 1876131)) (node (lf 3473789) (lf 111055640870950) (lf 3473789) (lf 3473789))) (node (node (lf 28590255439909) (lf 9297996769550045495326) (lf 28590255439909) (lf 28590255439909)) (node (lf 120410416455883) (lf 141296773939214) (lf 120410416455883) (lf 120410416455883)) (node (lf 1153054011731804336) (lf 1125977980355788814) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 1080956280485314600))) (node (node (node (lf 9597722763) (lf 131952335110256) (lf 9597722763) (lf 9597722763)) (node (lf 33538661834789) (lf 1080958477025542188) (lf 33538661834789) (lf 33538661834789)) (node (lf 1089988771796639890) (lf 1098966830100152346) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1130536563082215610) (lf 115454224138262) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 115459056894099) (lf 711652312464211992) (lf 115459056894099) (lf 115459056894099)) (node (lf 8254873627) (lf 9150503897146556252218) (lf 8254873627) (lf 8254873627)) (node (lf 67626072694859) (lf 1126007669787672644) (lf 67626072694859) (lf 67626072694859)) (node (lf 3359031) (lf 1044919782925025306) (lf 3359031) (lf 3359031))) (node (node (lf 8043618172539877081226) (lf 9298113862040845713436) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 2105529) (lf 1117024657439916144) (lf 2105529) (lf 2105529)) (node (lf 61579698176040) (lf 5682263785514463297550) (lf 61579698176040) (lf 61579698176040)) (node (lf 819744752043212816) (lf 1098989367538040870) (lf 819744752043212816) (lf 819744752043212816))) (node (node (lf 127555698294953) (lf 981871588641816606) (lf 127555698294953) (lf 127555698294953)) (node (lf 6241755211) (lf 1157560353694859278) (lf 6241755211) (lf 6241755211)) (node (lf 68177774944340) (lf 9224317870850037137422) (lf 68177774944340) (lf 68177774944340)) (lf 837765199141748782))) (node (node (node (lf 95118293049483) (lf 8043483056850111528976) (lf 95118293049483) (lf 95118293049483)) (node (lf 1098981675520925844) (lf 8855364992568851546158) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 117112149942421) (lf 111055640756257) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826975227967) (lf 111055640870934) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 117110136316053) (lf 1080947481909264408) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094074909) (lf 9298276008120105762874) (lf 4094074909) (lf 4094074909)) (node (lf 8389369947) (lf 1157560359734657128) (lf 8389369947) (lf 8389369947)) (node (lf 3457359) (lf 111055640772644) (lf 3457359) (lf 3457359))) (node (node (lf 846764701413228692) (lf 6862963501421172195358) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 125358017413317) (lf 88520081457164) (lf 125358017413317) (lf 125358017413317)) (node (lf 8389533741) (lf 909805195020648462) (lf 8389533741) (lf 8389533741)) (node (lf 89620399243288) (lf 1098989367538040882) (lf 89620399243288) (lf 89620399243288))) (node (node (lf 103365905588364) (lf 1080956278002286632) (lf 103365905588364) (lf 103365905588364)) (node (lf 61028197556239) (lf 909808493555621908) (lf 61028197556239) (lf 61028197556239)) (node (lf 9150688575524852891828) (lf 693635709831168020) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 963869287243235380))) (node (node (node (lf 43433863553039) (lf 774698309201002512) (lf 43433863553039) (lf 43433863553039)) (node (lf 135252682408119) (lf 9298059832039456702516) (lf 135252682408119) (lf 135252682408119)) (node (lf 14564384979) (lf 107760797122598) (lf 14564384979) (lf 14564384979)) (node (lf 3482023) (lf 1126010965704917014) (lf 3482023) (lf 3482023))) (node (node (lf 48929945346069) (lf 8855148809891132719132) (lf 48929945346069) (lf 48929945346069)) (node (lf 4228341791) (lf 8855419052257054507084) (lf 4228341791) (lf 4228341791)) (node (lf 778329) (lf 639588116256112652) (lf 778329) (lf 778329)) (node (lf 3441009) (lf 945866977925742628) (lf 3441009) (lf 3441009))) (node (node (lf 105014032031887) (lf 6862999530218191224862) (lf 105014032031887) (lf 105014032031887)) (node (lf 1646789) (lf 1157555955514064908) (lf 1646789) (lf 1646789)) (node (lf 132507192090799) (lf 78067876003854) (lf 132507192090799) (lf 132507192090799)) (node (lf 783715955963707422) (lf 8781695129655400267858) (lf 783715955963707422) (lf 783715955963707422))) (node (node (lf 131404458745999) (lf 9297969755648862617644) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436465169) (lf 8657354774) (lf 5436465169) (lf 5436465169)) (node (lf 136356019716278) (lf 1107966880112754708) (lf 136356019716278) (lf 136356019716278)) (lf 900822190994817082)))) (node (node (node (node (lf 319503) (lf 112161125810252) (lf 319503) (lf 319503)) (node (lf 16174686383) (lf 927836089694666796) (lf 16174686383) (lf 16174686383)) (node (lf 5772050515) (lf 141297579229210) (lf 5772050515) (lf 5772050515)) (node (lf 69827377979451) (lf 882790193923571734) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10035389090458612408332) (lf 8043483061248158040088) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 16711622837) (lf 8855419040162426601526) (lf 16711622837) (lf 16711622837)) (node (lf 14564368585) (lf 141303619682354) (lf 14564368585) (lf 14564368585)) (node (lf 3473693) (lf 84665751093274) (lf 3473693) (lf 3473693))) (node (node (lf 102814874558603) (lf 7822257242551085383708) (lf 102814874558603) (lf 102814874558603)) (node (lf 96718788214909369626001440) (lf 8855419057754612645974) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 133056612303010) (lf 76969169698828) (lf 133056612303010) (lf 133056612303010)) (node (lf 3383707) (lf 134148203626534) (lf 3383707) (lf 3383707))) (node (node (lf 30239724216359) (lf 9298077834343338311710) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410282221707) (lf 882783596853862414) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577896691) (lf 1044913185855258638) (lf 16577896691) (lf 16577896691)) (lf 819749701120606252))) (node (node (node (lf 13624270987) (lf 5756068777307456864272) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412501) (lf 6863008546213539004462) (lf 64324987412501) (lf 64324987412501)) (node (lf 48933972369477) (lf 1157562553523453978) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389615677) (lf 135247849357334) (lf 8389615677) (lf 8389615677))) (node (node (lf 46732801155093) (lf 6862999526919656341528) (lf 46732801155093) (lf 46732801155093)) (node (lf 104466222637210) (lf 927843786276061242) (lf 104466222637210) (lf 104466222637210)) (node (lf 104576584825608357357895706) (lf 1157552661139882058) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3408193) (lf 7748515301152875118618) (lf 3408193) (lf 3408193))) (node (node (lf 51129237069845) (lf 9150566931048665137180) (lf 51129237069845) (lf 51129237069845)) (node (lf 9445588753034933305504) (lf 88521021857818) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 136905372803241) (lf 7231790287708884205582) (lf 136905372803241) (lf 136905372803241)) (node (lf 1080953530431176720) (lf 1071972167417741350) (lf 1080953530431176720) (lf 1080953530431176720))) (node (node (lf 475180) (lf 9298275992726942973982) (lf 475180) (lf 475180)) (node (lf 6241755205) (lf 141297176461332) (lf 6241755205) (lf 6241755205)) (node (lf 139104664576213) (lf 81366276554772) (lf 139104664576213) (lf 139104664576213)) (lf 954858789453594670))) (node (node (node (lf 112710479126669) (lf 6420178585559972954128) (lf 112710479126669) (lf 112710479126669)) (node (lf 65424767508531) (lf 9150666020136072118318) (lf 65424767508531) (lf 65424767508531)) (node (lf 134704738771093) (lf 127550328438817) (lf 134704738771093) (lf 134704738771093)) (node (lf 115457138711704186097745982) (lf 135247849472022) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 954862087519248530) (lf 6198817663272125448220) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12685107381) (lf 9298113886230101524552) (lf 12685107381) (lf 12685107381)) (node (lf 6241820701) (lf 1157560360137310318) (lf 6241820701) (lf 6241820701)) (node (lf 3490135) (lf 134148203528228) (lf 3490135) (lf 3490135))) (node (node (lf 17044242358287) (lf 8043555122140730982430) (lf 17044242358287) (lf 17044242358287)) (node (lf 14362984648) (lf 76968230133772) (lf 14362984648) (lf 14362984648)) (node (lf 8322416684) (lf 1107963581577740302) (lf 8322416684) (lf 8322416684)) (node (lf 810737553593761820) (lf 1071972167417741362) (lf 810737553593761820) (lf 810737553593761820))) (node (node (lf 12617883788) (lf 7527055302971760164908) (lf 12617883788) (lf 12617883788)) (node (lf 114912858300559) (lf 1157540562887917588) (lf 114912858300559) (lf 114912858300559)) (node (lf 69827109511255) (lf 909808493555646484) (lf 69827109511255) (lf 69827109511255)) (lf 98966986276916))) (node (node (node (lf 113809185431691) (lf 7822257235954015617040) (lf 113809185431691) (lf 113809185431691)) (node (lf 1515577) (lf 9298113875234985246772) (lf 1515577) (lf 1515577)) (node (lf 135254427492562) (lf 141302814277670) (lf 135254427492562) (lf 135254427492562)) (node (lf 3383707) (lf 1126015363751493654) (lf 3383707) (lf 3383707))) (node (node (lf 10330573028833030774804) (lf 8043537106642709839900) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8523341879) (lf 1080976069211586636) (lf 8523341879) (lf 8523341879)) (node (lf 1056857) (lf 666609713080860684) (lf 1056857) (lf 1056857)) (node (lf 3539313) (lf 1107996566926999588) (lf 3539313) (lf 3539313))) (node (node (lf 855771900802187406) (lf 8043600158137004769310) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1908937) (lf 1157562552583929868) (lf 1908937) (lf 1908937)) (node (lf 131957436268718) (lf 945833992576598030) (lf 131957436268718) (lf 131957436268718)) (lf 900809546275553310)) (node (node (lf 1071961176731410574) (lf 7600896322462261133356) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436416017) (lf 107756703195158) (lf 5436416017) (lf 5436416017)) (node (lf 2039929) (lf 1044916484390141972) (lf 2039929) (lf 2039929)) (lf 963872585778118714)))) (node (node (node (node (lf 13490135185) (lf 981901277938794580) (lf 13490135185) (lf 13490135185)) (node (lf 11879653521) (lf 954857687458938924) (lf 11879653521) (lf 11879653521)) (node (lf 118211795902611) (lf 1157532866709061658) (lf 118211795902611) (lf 118211795902611)) (node (lf 68177976049722) (lf 1071941381091704854) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 14026940559) (lf 6420178589958019465240) (lf 14026940559) (lf 14026940559)) (node (lf 1531963) (lf 9298276005921082507318) (lf 1531963) (lf 1531963)) (node (lf 14564270233) (lf 1157536168062566468) (lf 14564270233) (lf 14564270233)) (node (lf 3473695) (lf 1044919782924927002) (lf 3473695) (lf 3473695))) (node (node (lf 120407194820755) (lf 9297996768450533867548) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564833) (lf 1135024762298269782) (lf 1564833) (lf 1564833)) (node (lf 134155989721284) (lf 1071933684510408716) (lf 134155989721284) (lf 134155989721284)) (node (lf 3506559) (lf 945863679390810150) (lf 3506559) (lf 3506559))) (node (node (lf 29689901285415) (lf 927828393113272350) (lf 29689901285415) (lf 29689901285415)) (node (lf 981897982156300426) (lf 1157536164438687758) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16577880275) (lf 7453367389375915655182) (lf 16577880275) (lf 16577880275)) (lf 927836092177694764))) (node (node (node (lf 24740957921293) (lf 6862873421732043227152) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987297813) (lf 8043618181331607306286) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135158293) (lf 17247289380) (lf 64327135158293) (lf 64327135158293)) (node (lf 139105067245757) (lf 111055640772630) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 86321931657363) (lf 7527109335172172431384) (lf 86321931657363) (lf 86321931657363)) (node (lf 137451571470490) (lf 8855401027962940342330) (lf 137451571470490) (lf 137451571470490)) (node (lf 138003407790235) (lf 1157562556744679498) (lf 138003407790235) (lf 138003407790235)) (node (lf 3522881) (lf 8560199061995336056858) (lf 3522881) (lf 3522881))) (node (node (lf 85837127663781805736280084) (lf 1080949680932519964) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5100863557) (lf 141303619682337) (lf 5100863557) (lf 5100863557)) (node (lf 1117024664621449384) (lf 9002677718788222386190) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 774708756306296856) (lf 1099005860212703270) (lf 774708756306296856) (lf 774708756306296856))) (node (node (lf 401453) (lf 9297996775047603634216) (lf 401453) (lf 401453)) (node (lf 112713566560397) (lf 88520618442772) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905641074869) (lf 909808493555531796) (lf 136905641074869) (lf 136905641074869)) (lf 1116988376039227438))) (node (node (node (lf 918820095555379338) (lf 8043492064049366286352) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 30239992635415) (lf 1116988373556199470) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098997070630109332) (lf 141303753916452) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1056893) (lf 1044942872669356054) (lf 1056893) (lf 1056893))) (node (node (lf 47830836387863) (lf 6715326497336932417564) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685058221) (lf 9298276015816687157320) (lf 12685058221) (lf 12685058221)) (node (lf 6376087631) (lf 1157562559563251828) (lf 6376087631) (lf 6376087631)) (node (lf 3375457) (lf 111055640870948) (lf 3375457) (lf 3375457))) (node (node (lf 52228882915343) (lf 6862972508620426952734) (lf 52228882915343) (lf 52228882915343)) (node (lf 1646665) (lf 88520081686540) (lf 1646665) (lf 1646665)) (node (lf 69826572574799) (lf 693632411296284686) (lf 69826572574799) (lf 69826572574799)) (node (lf 918823944650850332) (lf 7748542345840383574084) (lf 918823944650850332) (lf 918823944650850332))) (node (node (lf 7449485359) (lf 9150368781461153497132) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 1157559254585868308) (lf 16040714443) (lf 16040714443)) (node (lf 69277286588502) (lf 1125981278890655764) (lf 69277286588502) (lf 69277286588502)) (lf 927841589735833654))) (node (node (node (lf 113811198697611) (lf 954842294296150032) (lf 113811198697611) (lf 113811198697611)) (node (lf 3825639465) (lf 9298239976024551850036) (lf 3825639465) (lf 3825639465)) (node (lf 8120901719) (lf 141303753916454) (lf 8120901719) (lf 8120901719)) (node (lf 3457297) (lf 1108019656671526934) (lf 3457297) (lf 3457297))) (node (node (lf 1269787) (lf 774704906270769180) (lf 1269787) (lf 1269787)) (node (lf 12819325103) (lf 9150666037728258162766) (lf 12819325103) (lf 12819325103)) (node (lf 1777873) (lf 693631310174011404) (lf 1777873) (lf 1777873)) (node (lf 3449251) (lf 1108000964973576228) (lf 3449251) (lf 3449251))) (node (node (lf 270365) (lf 7379535385880762466334) (lf 270365) (lf 270365)) (node (lf 15638077641) (lf 88520215674894) (lf 15638077641) (lf 15638077641)) (node (lf 1974385) (lf 78068681326606) (lf 1974385) (lf 1974385)) (lf 963859941058854942)) (node (node (lf 3288719401) (lf 9297996777246626889772) (lf 3288719401) (lf 3288719401)) (node (lf 16174948559) (lf 141300800765974) (lf 16174948559) (lf 16174948559)) (node (lf 66528305946681) (lf 8560172037099036901396) (lf 66528305946681) (lf 66528305946681)) (lf 1135009371618508858)))) (node (node (node (node (lf 13423018128) (lf 1117010366271782998) (lf 13423018128) (lf 13423018128)) (node (lf 3624304691) (lf 9298140892434703007788) (lf 3624304691) (lf 3624304691)) (node (lf 120410953375891) (lf 1044923634571608090) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135045111048913082) (lf 2550431766) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 7674638256168252850316) (lf 7600770210677578252312) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228341787) (lf 9298059835337991585850) (lf 4228341787) (lf 4228341787)) (node (lf 67626206978123) (lf 1157555959272161348) (lf 67626206978123) (lf 67626206978123)) (node (lf 3522857) (lf 1125984577425555482) (lf 3522857) (lf 3522857))) (node (node (lf 8043492070650799079562) (lf 8855355975473992138780) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1548449) (lf 9298276025712291807322) (lf 1548449) (lf 1548449)) (node (lf 62129453998121) (lf 945832893065084940) (lf 62129453998121) (lf 62129453998121)) (node (lf 734173610343907344) (lf 1107993268392067110) (lf 734173610343907344) (lf 734173610343907344))) (node (node (lf 10920940896786848227366) (lf 9298122870339612098590) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1679437) (lf 1071945231530573838) (lf 1679437) (lf 1679437)) (node (lf 68727597867093) (lf 9002920913168100835342) (lf 68727597867093) (lf 68727597867093)) (lf 1135001675037114412))) (node (node (node (lf 41784394874893) (lf 5829873768000938803216) (lf 41784394874893) (lf 41784394874893)) (node (lf 134153036562613) (lf 7600977388355065577518) (lf 134153036562613) (lf 134153036562613)) (node (lf 119311307530437) (lf 107756703219745) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827243729007) (lf 134148203528214) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 117108525670547) (lf 9298122867041077215256) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094124077) (lf 981886981804605498) (lf 4094124077) (lf 4094124077)) (node (lf 137453651968154) (lf 1157560358258262098) (lf 137453651968154) (lf 137453651968154)) (node (lf 3457353) (lf 9076870025646728658970) (lf 3457353) (lf 3457353))) (node (node (lf 103914386186389) (lf 6862945487022662680606) (lf 103914386186389) (lf 103914386186389)) (node (lf 125907840344261) (lf 725157614727577612) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040943819) (lf 78067741671438) (lf 16040943819) (lf 16040943819)) (node (lf 900809545872900120) (lf 1108019656671526950) (lf 900809545872900120) (lf 900809545872900120))) (node (node (lf 368653) (lf 8855419032465845207080) (lf 368653) (lf 368653)) (node (lf 114362968211596) (lf 88520618557460) (lf 114362968211596) (lf 114362968211596)) (node (lf 134705544077493) (lf 1098959680723664916) (lf 134705544077493) (lf 134705544077493)) (lf 837768497676632116))) (node (node (node (lf 1171471) (lf 7527046280379342618640) (lf 1171471) (lf 1171471)) (node (lf 65424633159703) (lf 819754096684089396) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106587159) (lf 10804936742) (lf 48934106587159) (lf 48934106587159)) (node (lf 2105593) (lf 945866977925742614) (lf 2105593) (lf 2105593))) (node (node (lf 5838725143) (lf 7600770212876601507868) (lf 5838725143) (lf 5838725143)) (node (lf 16980091053) (lf 9150539935839179931724) (lf 16980091053) (lf 16980091053)) (node (lf 6376054815) (lf 639588114377064460) (lf 6376054815) (lf 6376054815)) (node (lf 3490145) (lf 134148203626532) (lf 3490145) (lf 3490145))) (node (node (lf 52231030431767) (lf 7822203200455068467230) (lf 52231030431767) (lf 52231030431767)) (node (lf 12101532535098593321028) (lf 909815644810723340) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 69276749652046) (lf 8781343811501069385742) (lf 69276749652046) (lf 69276749652046)) (node (lf 1134996726765027356) (lf 8560235117180634153034) (lf 1134996726765027356) (lf 1134996726765027356))) (node (node (lf 7449600047) (lf 7527082324569524437036) (lf 7449600047) (lf 7449600047)) (node (lf 1071971074416656526) (lf 88521021014038) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 136905775538391) (lf 945837291111497748) (lf 136905775538391) (lf 136905775538391)) (lf 1080963977066709046))) (node (node (node (lf 927837190414786698) (lf 9298275985030361579536) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8120639529) (lf 837769594705231926) (lf 8120639529) (lf 8120639529)) (node (lf 5973385241) (lf 111055640870945) (lf 5973385241) (lf 5973385241)) (node (lf 3408153) (lf 84665751076890) (lf 3408153) (lf 3408153))) (node (node (lf 50031738740763) (lf 7822230220953321111580) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819226783) (lf 1117005965742243918) (lf 12819226783) (lf 12819226783)) (node (lf 1712289) (lf 76968364376076) (lf 1712289) (lf 1712289)) (node (lf 3375485) (lf 1108016358136594468) (lf 3375485) (lf 3375485))) (node (node (lf 1319069) (lf 7896044219945569435678) (lf 1319069) (lf 1319069)) (node (lf 49483258363979) (lf 1157509776159227918) (lf 49483258363979) (lf 49483258363979)) (node (lf 7584161841) (lf 1044913185855160334) (lf 7584161841) (lf 7584161841)) (lf 1134996726899245086)) (node (node (lf 3288702993) (lf 7600977387255553949740) (lf 3288702993) (lf 3288702993)) (node (lf 14027432081) (lf 141303216979990) (lf 14027432081) (lf 14027432081)) (node (lf 136905775554793) (lf 8560199058696801173524) (lf 136905775554793) (lf 136905775554793)) (lf 1080973872671359048))))) (node (node (node (node (node (lf 1335443) (lf 1080976071694614604) (lf 1335443) (lf 1335443)) (node (lf 11879702701) (lf 9298077842039919706156) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 141304022384662) (lf 1728595) (lf 1728595)) (node (lf 9445854496202495295672) (lf 84664811470870) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10035389081661512728588) (lf 6862891440528599253016) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 16711622839) (lf 954863185017077814) (lf 16711622839) (lf 16711622839)) (node (lf 14564384969) (lf 141302814277682) (lf 14564384969) (lf 14564384969)) (node (lf 3375389) (lf 1098962979258662938) (lf 3375389) (lf 3375389))) (node (node (lf 120407194837147) (lf 7379535384781250838556) (lf 120407194837147) (lf 120407194837147)) (node (lf 466993) (lf 1080980467258097748) (lf 466993) (lf 466993)) (node (lf 1990891) (lf 1044912086343516172) (lf 1990891) (lf 1990891)) (node (lf 3506557) (lf 115454224252966) (lf 3506557) (lf 3506557))) (node (node (lf 2953117733) (lf 837756400565698590) (lf 2953117733) (lf 2953117733)) (node (lf 129206509478091) (lf 78068681285646) (lf 129206509478091) (lf 129206509478091)) (node (lf 1153054011731607728) (lf 882783596854001678) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 1116985077504344104))) (node (node (node (lf 10403029131) (lf 1135043456478969976) (lf 10403029131) (lf 10403029131)) (node (lf 64325524299827) (lf 9298276000423524368428) (lf 64325524299827) (lf 64325524299827)) (node (lf 1089990970819895442) (lf 1157559254988521498) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 2072701) (lf 127550328438806) (lf 2072701) (lf 2072701))) (node (node (lf 1220629) (lf 6862963498122637312024) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 9298077849736501100602) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 50033349713947) (lf 1157562556342026308) (lf 50033349713947) (lf 50033349713947)) (node (lf 3359035) (lf 1071941381091901466) (lf 3359035) (lf 3359035))) (node (node (lf 1286173) (lf 954848891365916700) (lf 1286173) (lf 1286173)) (node (lf 1450145) (lf 1135039055949430896) (lf 1450145) (lf 1450145)) (node (lf 136904835899593) (lf 666610812592488462) (lf 136904835899593) (lf 136904835899593)) (node (lf 837759150552727568) (lf 1107996566926999590) (lf 837759150552727568) (lf 837759150552727568))) (node (node (lf 3959808045) (lf 9150666011339979096094) (lf 3959808045) (lf 3959808045)) (node (lf 5167996941) (lf 1125988427059118094) (lf 5167996941) (lf 5167996941)) (node (lf 68177774944308) (lf 9003083042754686468110) (lf 68177774944308) (lf 68177774944308)) (lf 900815593925050414))) (node (node (node (lf 112710479093899) (lf 702640715162943504) (lf 112710479093899) (lf 112710479093899)) (node (lf 1499191) (lf 9150512897748741242926) (lf 1499191) (lf 1499191)) (node (lf 134704470319253) (lf 111061479538724) (lf 134704470319253) (lf 134704470319253)) (node (lf 115457138711704186634747998) (lf 115454224252950) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 810733705035423890) (lf 9298275989428408090648) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 8389107765) (lf 1116994970625966138) (lf 8389107765) (lf 8389107765)) (node (lf 6241869853) (lf 1126027460996972648) (lf 6241869853) (lf 6241869853)) (node (lf 3375445) (lf 115454224154660) (lf 3375445) (lf 3375445))) (node (node (lf 846764701413228684) (lf 7379472335485979164702) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 125358554284229) (lf 141296639590412) (lf 125358554284229) (lf 125358554284229)) (node (lf 7583932461) (lf 945833992576483342) (lf 7583932461) (lf 7583932461)) (node (lf 734173611149213724) (lf 1107996566926999602) (lf 734173611149213724) (lf 734173611149213724))) (node (node (lf 12617908397) (lf 9298275998224501112872) (lf 12617908397) (lf 12617908397)) (node (lf 12322920488879407095822) (lf 909815645347594260) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 9298262528114529304756) (lf 7453178241490100633620) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 981883685752750132))) (node (node (node (lf 5301985295) (lf 7822230214356251344912) (lf 5301985295) (lf 5301985295)) (node (lf 16510288055) (lf 8855355988668131672116) (lf 16510288055) (lf 16510288055)) (node (lf 135804250415315) (lf 141300398063654) (lf 135804250415315) (lf 135804250415315)) (node (lf 3514795) (lf 1044950569250865174) (lf 3514795) (lf 3514795))) (node (node (lf 48932092846101) (lf 9150296715071022415900) (lf 48932092846101) (lf 48932092846101)) (node (lf 8523341883) (lf 9298140910026889052236) (lf 8523341883) (lf 8523341883)) (node (lf 778321) (lf 8781289767206029213708) (lf 778321) (lf 778321)) (node (lf 3457393) (lf 1044946171204288548) (lf 3457393) (lf 3457393))) (node (node (lf 855771900802187406) (lf 7822230222052832739358) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 15638077641) (lf 1098966829160628236) (lf 15638077641) (lf 15638077641)) (node (lf 132507191861423) (lf 78068681310222) (lf 132507191861423) (lf 132507191861423)) (node (lf 810737553727979550) (lf 9224480053213180903534) (lf 810737553727979550) (lf 810737553727979550))) (node (node (lf 104465417232526) (lf 810742499382820908) (lf 104465417232526) (lf 104465417232526)) (node (lf 5436448841) (lf 17247289366) (lf 5436448841) (lf 5436448841)) (node (lf 1117028513516011702) (lf 1125981278890672148) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 918836589504331834)))) (node (node (node (node (lf 319511) (lf 981897979403911246) (lf 319511) (lf 319511)) (node (lf 11879686313) (lf 8043735273822407524396) (lf 11879686313) (lf 11879686313)) (node (lf 6040485971) (lf 88521021210650) (lf 6040485971) (lf 6040485971)) (node (lf 68727731871803) (lf 909811792090447894) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 9731956877) (lf 702645113209454616) (lf 9731956877) (lf 9731956877)) (node (lf 12416524441) (lf 981884782781349942) (lf 12416524441) (lf 12416524441)) (node (lf 16711885013) (lf 141303753916466) (lf 16711885013) (lf 16711885013)) (node (lf 3490077) (lf 882790193923670042) (lf 3490077) (lf 3490077))) (node (node (lf 120407060603019) (lf 8043618171436002656284) (lf 120407060603019) (lf 120407060603019)) (node (lf 1564861) (lf 9298239994716249522262) (lf 1564861) (lf 1564861)) (node (lf 16443580645) (lf 882782497342275596) (lf 16443580645) (lf 16443580645)) (node (lf 3408255) (lf 135247849472038) (lf 3408255) (lf 3408255))) (node (node (lf 3154452519) (lf 8043708244528061857822) (lf 3154452519) (lf 3154452519)) (node (lf 129206375243915) (lf 882794047180668942) (lf 129206375243915) (lf 129206375243915)) (node (lf 16846332147) (lf 1071934784022134798) (lf 16846332147) (lf 16846332147)) (lf 837764099630121004))) (node (node (node (lf 13624369291) (lf 5829855753602429288464) (lf 13624369291) (lf 13624369291)) (node (lf 31339638464533) (lf 9150404811357684154414) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972369429) (lf 2550431777) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389566557) (lf 137447141048342) (lf 8389566557) (lf 8389566557))) (node (node (lf 46732801187861) (lf 7896026202248525037592) (lf 46732801187861) (lf 46732801187861)) (node (lf 137451705696443) (lf 8043735281518988918842) (lf 137451705696443) (lf 137451705696443)) (node (lf 138003407855819) (lf 1157555959674814538) (lf 138003407855819) (lf 138003407855819)) (node (lf 3440961) (lf 8781532969282489057306) (lf 3440961) (lf 3440961))) (node (node (lf 33537051025421) (lf 9298140883638609985564) (lf 33537051025421) (lf 33537051025421)) (node (lf 1613893) (lf 141300398063649) (lf 1613893) (lf 1613893)) (node (lf 132506789159081) (lf 7748299121773691174926) (lf 132506789159081) (lf 132506789159081)) (node (lf 89619862372368) (lf 1098993765584617510) (lf 89619862372368) (lf 89619862372368))) (node (node (lf 475182) (lf 1134993975972691998) (lf 475182) (lf 475182)) (node (lf 5167947789) (lf 725164212334313492) (lf 5167947789) (lf 5167947789)) (node (lf 139104664576181) (lf 81366410772500) (lf 139104664576181) (lf 139104664576181)) (lf 963865988708352046))) (node (node (node (lf 112711552868493) (lf 6641539514444890226704) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424767508519) (lf 9298239972726016966702) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470204565) (lf 141302814277668) (lf 134704470204565) (lf 134704470204565)) (node (lf 115457138711701987074490430) (lf 137447141163030) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 954862087519273109) (lf 6346391615862070296604) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12685107373) (lf 8855419050058031251528) (lf 12685107373) (lf 12685107373)) (node (lf 8389369933) (lf 1126030759531855982) (lf 8389369933) (lf 8389369933)) (node (lf 3359067) (lf 135247849373732) (lf 3359067) (lf 3359067))) (node (node (lf 34636696870935) (lf 8855211861385427648542) (lf 34636696870935) (lf 34636696870935)) (node (lf 1687752) (lf 88520081571852) (lf 1687752) (lf 1687752)) (node (lf 7516815404) (lf 1125977980355657742) (lf 7516815404) (lf 7516815404)) (node (lf 819744752848519196) (lf 1098993765584617522) (lf 819744752848519196) (lf 819744752848519196))) (node (node (lf 103365905588364) (lf 7600842279266732589100) (lf 103365905588364) (lf 103365905588364)) (node (lf 16040730831) (lf 1044923634168954900) (lf 16040730831) (lf 16040730831)) (node (lf 69827109511223) (lf 945837291111481364) (lf 69827109511223) (lf 69827109511223)) (lf 837769597188259894))) (node (node (node (lf 96217938927759) (lf 8043618164838932889616) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825655861) (lf 8855419039062914973748) (lf 3825655861) (lf 3825655861)) (node (lf 1777753) (lf 130849265991713) (lf 1777753) (lf 1777753)) (node (lf 3375377) (lf 1099005860212703254) (lf 3375377) (lf 3375377))) (node (node (lf 12416393365) (lf 7527046286976412385308) (lf 12416393365) (lf 12416393365)) (node (lf 8523341871) (lf 9298276018015710412876) (lf 8523341871) (lf 8523341871)) (node (lf 729121) (lf 666609713215078412) (lf 729121) (lf 729121)) (node (lf 3375481) (lf 1126010965704917028) (lf 3375481) (lf 3375481))) (node (node (lf 104464343359630) (lf 8855256897381701435422) (lf 104464343359630) (lf 104464343359630)) (node (lf 128107132035269) (lf 666610812391161870) (lf 128107132035269) (lf 128107132035269)) (node (lf 1080995317913600174) (lf 1044913185855143950) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 918823944785068062)) (node (node (lf 1071961176731410574) (lf 8043618180232095678508) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7583965201) (lf 107762944606230) (lf 7583965201) (lf 7583965201)) (node (lf 66528440393833) (lf 1071938082557018132) (lf 66528440393833) (lf 66528440393833)) (lf 981886984287633466)))) (node (node (node (node (lf 13490266257) (lf 1117009266760155220) (lf 13490266257) (lf 13490266257)) (node (lf 16174686377) (lf 9150548925446248644652) (lf 16174686377) (lf 16174686377)) (node (lf 133605361361107) (lf 909815645750247450) (lf 133605361361107) (lf 133605361361107)) (node (lf 69277487677498) (lf 1098962979258581014) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 11879456909) (lf 6641539518842936737816) (lf 11879456909) (lf 11879456909)) (node (lf 4094124083) (lf 1116992771602710582) (lf 4094124083) (lf 4094124083)) (node (lf 16711884953) (lf 945863684692525124) (lf 16711884953) (lf 16711884953)) (node (lf 3490079) (lf 1071941381091803162) (lf 3490079) (lf 3490079))) (node (node (lf 120409073901723) (lf 837755301054070812) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105535) (lf 9150666044325327929434) (lf 2105535) (lf 2105535)) (node (lf 1908841) (lf 1098955282677284876) (lf 1908841) (lf 1908841)) (node (lf 3539327) (lf 1044942872669356070) (lf 3539327) (lf 3539327))) (node (node (lf 1384489) (lf 8043735266125826129950) (lf 1384489) (lf 1384489)) (node (lf 1053955576194228362) (lf 945844441963970574) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16846315731) (lf 8781532962685419290638) (lf 16846315731) (lf 16846315731)) (lf 954857689941966892))) (node (node (node (lf 42333143965709) (lf 7526956208386795044880) (lf 42333143965709) (lf 42333143965709)) (node (lf 93091568025198314593222676) (lf 8855274920576303972398) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135043605) (lf 3355738145) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153060609606975676) (lf 115454224154646) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 99516071190675) (lf 8043618169236979400728) (lf 99516071190675) (lf 99516071190675)) (node (lf 137451705688218) (lf 8855419042361449857082) (lf 137451705688218) (lf 137451705688218)) (node (lf 137453652033738) (lf 1157552661676752978) (lf 137453652033738) (lf 137453652033738)) (node (lf 3547567) (lf 9002920919765170602010) (lf 3547567) (lf 3547567))) (node (node (lf 85837127663781805736280076) (lf 1116978477951549468) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5637734469) (lf 141303753916449) (lf 5637734469) (lf 5637734469)) (node (lf 1117020815994978472) (lf 9076464695083194810382) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 783715955561054232) (lf 1099009158747635750) (lf 783715955561054232) (lf 783715955561054232))) (node (node (lf 3020201997) (lf 837761898123837480) (lf 3020201997) (lf 3020201997)) (node (lf 114362968260804) (lf 141297176576020) (lf 114362968260804) (lf 114362968260804)) (node (lf 139104664461525) (lf 945837291111366676) (lf 139104664461525) (lf 139104664461525)) (lf 1135002774548742190))) (node (node (node (lf 918828891648401546) (lf 711647914417700880) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 65424633258023) (lf 1135002772065714222) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098997070629994644) (lf 137449758998564) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1056889) (lf 1098986069003108374) (lf 1056889) (lf 1056889))) (node (node (lf 3691192343) (lf 6862900449926877265948) (lf 3691192343) (lf 3691192343)) (node (lf 12685058205) (lf 1135017065716875336) (lf 12685058205) (lf 12685058205)) (node (lf 8523604059) (lf 1126035157578367094) (lf 8523604059) (lf 8523604059)) (node (lf 3408225) (lf 115454224252964) (lf 3408225) (lf 3408225))) (node (node (lf 52231030431771) (lf 7379481342685233922078) (lf 52231030431771) (lf 52231030431771)) (node (lf 12101532535098593321028) (lf 882782497342234636) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 69826572574767) (lf 7231817309306648477710) (lf 69826572574767) (lf 69826572574767)) (node (lf 954852741669879836) (lf 9224281871739832057924) (lf 954852741669879836) (lf 954852741669879836))) (node (node (lf 4228243495) (lf 9297942734051098345516) (lf 4228243495) (lf 4228243495)) (node (lf 13893197967) (lf 1157560354097512468) (lf 13893197967) (lf 13893197967)) (node (lf 69277286588470) (lf 81367216209940) (lf 69277286588470) (lf 69277286588470)) (lf 954863187500105782))) (node (node (node (lf 113811198828687) (lf 9150666003643397701648) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825639449) (lf 1080962875072053300) (lf 3825639449) (lf 3825639449)) (node (lf 5973401625) (lf 141304022384678) (lf 5973401625) (lf 5973401625)) (node (lf 3490065) (lf 1126034055449444374) (lf 3490065) (lf 3490065))) (node (node (lf 32437673631771) (lf 6862972507520915324956) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325087) (lf 9298239990318203011150) (lf 12819325087) (lf 12819325087)) (node (lf 2105561) (lf 76968230043660) (lf 2105561) (lf 2105561)) (node (lf 3473785) (lf 1126015363751493668) (lf 3473785) (lf 3473785))) (node (node (lf 270361) (lf 7527109338470707314718) (lf 270361) (lf 270361)) (node (lf 15638143177) (lf 141296773808142) (lf 15638143177) (lf 15638143177)) (node (lf 7584211049) (lf 882783596853903374) (lf 7584211049) (lf 7584211049)) (lf 981874339568369694)) (node (node (lf 3288719377) (lf 837764097147093036) (lf 3288719377) (lf 3288719377)) (node (lf 14027448465) (lf 115459526115350) (lf 14027448465) (lf 14027448465)) (node (lf 113643749955258445950812216) (lf 8781532965983954173972) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 102265521160250)))) (node (node (node (node (lf 13423149200) (lf 117658683949142) (lf 13423149200) (lf 13423149200)) (node (lf 3892740147) (lf 981879285223211052) (lf 3892740147) (lf 3892740147)) (node (lf 133605092909203) (lf 1157552657918656538) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135045111048782010) (lf 3355738134) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 10403094675) (lf 8043492068447412797464) (lf 10403094675) (lf 10403094675)) (node (lf 3959840795) (lf 900822188511789114) (lf 3959840795) (lf 3959840795)) (node (lf 51133398212635) (lf 1098986072023400516) (lf 51133398212635) (lf 51133398212635)) (node (lf 3522863) (lf 882790193923768346) (lf 3522863) (lf 3522863))) (node (node (lf 8043618172539944263826) (lf 9298077833243826683932) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 2105533) (lf 1117012562812010586) (lf 2105533) (lf 2105533)) (node (lf 66527500509225) (lf 1098955282677383180) (lf 66527500509225) (lf 66527500509225)) (node (lf 774708755769425936) (lf 1126007667169984550) (lf 774708755769425936) (lf 774708755769425936))) (node (node (lf 10920940896786848227364) (lf 8855419026968287068190) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 5436448843) (lf 1157555955648282638) (lf 5436448843) (lf 5436448843)) (node (lf 68727597867061) (lf 9224281842053018107918) (lf 68727597867061) (lf 68727597867061)) (lf 94568939765804))) (node (node (node (lf 86321394720907) (lf 6346382602065745772560) (lf 86321394720907) (lf 86321394720907)) (node (lf 1098981675520925844) (lf 8855355985369596788782) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 134704738771155) (lf 107762944606244) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827243728991) (lf 135247849373718) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 117110136283283) (lf 8855419023669752184856) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094124061) (lf 9150666026733141884986) (lf 4094124061) (lf 4094124061)) (node (lf 1126020317460381850) (lf 1157562557281550418) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3490121) (lf 9224443978236673507354) (lf 3490121) (lf 3490121))) (node (node (lf 103914386186381) (lf 8043537107742221467678) (lf 103914386186381) (lf 103914386186381)) (node (lf 125908377247941) (lf 1157503178955145228) (lf 125908377247941) (lf 125908377247941)) (node (lf 16846250187) (lf 78067875889166) (lf 16846250187) (lf 16846250187)) (node (lf 918823944382414872) (lf 1126035154961088550) (lf 918823944382414872) (lf 918823944382414872))) (node (node (lf 4094009381) (lf 9298140890235679752232) (lf 4094009381) (lf 4094009381)) (node (lf 1695823) (lf 141297176690708) (lf 1695823) (lf 1695823)) (node (lf 9298276040563618513108) (lf 1107966880112623636) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 918833290969448500))) (node (node (node (lf 2080514063) (lf 7822194185559232315408) (lf 2080514063) (lf 2080514063)) (node (lf 93696104730989123407757334) (lf 7822257255745224917044) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65427317907539) (lf 17247387686) (lf 65427317907539) (lf 65427317907539)) (node (lf 2105585) (lf 1071967769371164694) (lf 2105585) (lf 2105585))) (node (node (lf 47832447049751) (lf 7822131141761518780444) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091037) (lf 9298113888429124780108) (lf 16980091037) (lf 16980091037)) (node (lf 8523604047) (lf 5682236762817187397644) (lf 8523604047) (lf 8523604047)) (node (lf 3514795) (lf 137447141163044) (lf 3514795) (lf 3514795))) (node (node (lf 86440483642843358226989070) (lf 8043564129339985739806) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 14027399365) (lf 945844441829752844) (lf 14027399365) (lf 14027399365)) (node (lf 69276749652014) (lf 9002704740385986658318) (lf 69276749652014) (lf 69276749652014)) (node (lf 89620667678748) (lf 9076870052035007725642) (lf 89620667678748) (lf 89620667678748))) (node (node (lf 7449468943) (lf 7822230229749414133804) (lf 7449468943) (lf 7449468943)) (node (lf 1712209) (lf 2416189462) (lf 1712209) (lf 1712209)) (node (lf 136905775308983) (lf 1044916484390043668) (lf 136905775308983) (lf 136905775308983)) (lf 1116992774085738550))) (node (node (node (lf 927837191354318991) (lf 1134986279391297552) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8120639513) (lf 900819989488533558) (lf 8120639513) (lf 8120639513)) (node (lf 8120901705) (lf 111061479538738) (lf 8120901705) (lf 8120901705)) (node (lf 3424537) (lf 909811792090529818) (lf 3424537) (lf 3424537))) (node (node (lf 49481915793435) (lf 8043591149838238384156) (lf 49481915793435) (lf 49481915793435)) (node (lf 860289795624386718) (lf 1135020364251758670) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 140751985574048) (lf 76969169682444) (lf 140751985574048) (lf 140751985574048)) (node (lf 3391869) (lf 1126030756914511908) (lf 3391869) (lf 3391869))) (node (node (lf 1319065) (lf 8043618172535514284062) (lf 1319065) (lf 1319065)) (node (lf 5235114059) (lf 78067741761550) (lf 5235114059) (lf 5235114059)) (node (lf 111225898279995991730552880) (lf 1071934784022036494) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 783718705078321192)) (node (node (lf 7583703085) (lf 7896125292435443646508) (lf 7583703085) (lf 7583703085)) (node (lf 16174948553) (lf 134151224066070) (lf 16174948553) (lf 16174948553)) (node (lf 136905775554777) (lf 9002920916466635718676) (lf 136905775554777) (lf 136905775554777)) (lf 1117002669690388552))))) (node (node (node (node (node (lf 10872832138) (lf 1117004868713644108) (lf 10872832138) (lf 10872832138)) (node (lf 11879702697) (lf 918828890439909420) (lf 11879702697) (lf 11879702697)) (node (lf 50033618231379) (lf 84664811528218) (lf 50033618231379) (lf 50033618231379)) (node (lf 2056315) (lf 84664945688598) (lf 2056315) (lf 2056315))) (node (node (lf 82209907429036952849072140) (lf 7526974227183351070744) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416622761) (lf 9298122883533751631926) (lf 12416622761) (lf 12416622761)) (node (lf 16711885015) (lf 141303216980018) (lf 16711885015) (lf 16711885015)) (node (lf 3391773) (lf 1107970178647621658) (lf 3391773) (lf 3391773))) (node (node (lf 102814874558611) (lf 7527109337371195686940) (lf 102814874558611) (lf 102814874558611)) (node (lf 466977) (lf 9298276022413756923988) (lf 466977) (lf 466977)) (node (lf 1925283) (lf 1071933684510392332) (lf 1925283) (lf 1925283)) (node (lf 3539325) (lf 127550328553510) (lf 3539325) (lf 3539325))) (node (node (lf 3489988645) (lf 8043681222930297585694) (lf 3489988645) (lf 3489988645)) (node (lf 113813212455051) (lf 88520215904270) (lf 113813212455051) (lf 113813212455051)) (node (lf 9445818464106941382832) (lf 909805195020877838) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 783720904101576748))) (node (node (node (lf 13624254603) (lf 136350381621368) (lf 13624254603) (lf 13624254603)) (node (lf 29140480991253) (lf 1116987274044571692) (lf 29140480991253) (lf 29140480991253)) (node (lf 1089990970954113170) (lf 1157560354500165658) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 8389615733) (lf 130849265975318) (lf 8389615733) (lf 8389615733))) (node (node (lf 29139004497941) (lf 7527046284777389129752) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001394393243) (lf 8043708259921224646714) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626072694811) (lf 1157540566511796298) (lf 67626072694811) (lf 67626072694811)) (node (lf 3522875) (lf 1098962979258777626) (lf 3522875) (lf 3522875))) (node (node (lf 15944730714125) (lf 8855401011470265925660) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105521) (lf 1135043453995942008) (lf 2105521) (lf 2105521)) (node (lf 128108474212521) (lf 666610812726706190) (lf 128108474212521) (lf 128108474212521)) (node (lf 918823943845543952) (lf 1126010965704917030) (lf 918823943845543952) (lf 918823943845543952))) (node (node (lf 3892690988) (lf 9298239963929923944478) (lf 3892690988) (lf 3892690988)) (node (lf 5436448837) (lf 1157562552718147598) (lf 5436448837) (lf 5436448837)) (node (lf 65978550091828) (lf 9224443971639603740686) (lf 65978550091828) (lf 65978550091828)) (lf 918829992434565166))) (node (node (node (lf 112711552835723) (lf 6198817656675055681552) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339772796967) (lf 9298086850338686091310) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704738771141) (lf 141300800765988) (lf 134704738771141) (lf 134704738771141)) (node (lf 115457138711704186634747966) (lf 130849266090006) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 954848893111279762) (lf 1116976278928293912) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4094009373) (lf 1135009369135480890) (lf 4094009373) (lf 4094009373)) (node (lf 6241820749) (lf 1157562558757945448) (lf 6241820749) (lf 6241820749)) (node (lf 3391829) (lf 127550328455204) (lf 3391829) (lf 3391829))) (node (node (lf 846764701413179532) (lf 7527046288075924013086) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 125358554316997) (lf 725164211797442572) (lf 125358554316997) (lf 125358554316997)) (node (lf 8389238829) (lf 1071934784021905422) (lf 8389238829) (lf 8389238829)) (node (lf 774708756574732316) (lf 1126010965704917042) (lf 774708756574732316) (lf 774708756574732316))) (node (node (lf 11812577420) (lf 1134999473530830888) (lf 11812577420) (lf 11812577420)) (node (lf 14027448523) (lf 909808497246945300) (lf 14027448523) (lf 14027448523)) (node (lf 9298276040562678857908) (lf 81366410887188) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 1116991674574110772))) (node (node (node (lf 43433863667727) (lf 819734305474789392) (lf 43433863667727) (lf 43433863667727)) (node (lf 135252682408119) (lf 9298077846437966217268) (lf 135252682408119) (lf 135252682408119)) (node (lf 16577667287) (lf 141300800765990) (lf 16577667287) (lf 16577667287)) (node (lf 3547567) (lf 1098993765584617494) (lf 3547567) (lf 3547567))) (node (node (lf 84628054252200188107210772) (lf 9297870667660967264284) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228309039) (lf 9150666036628746534988) (lf 4228309039) (lf 4228309039)) (node (lf 778273) (lf 9002650696090946486284) (lf 778273) (lf 778273)) (node (lf 3482023) (lf 1071967769371164708) (lf 3482023) (lf 3482023))) (node (node (lf 87971601793166) (lf 8043591150937750011934) (lf 87971601793166) (lf 87971601793166)) (node (lf 1712329) (lf 1157560353560641548) (lf 1712329) (lf 1712329)) (node (lf 131407411798191) (lf 882783596853886990) (lf 131407411798191) (lf 131407411798191)) (lf 819744752982736926)) (node (node (lf 130854635831471) (lf 819749698637578284) (lf 130854635831471) (lf 130854635831471)) (node (lf 5436448785) (lf 10804936726) (lf 5436448785) (lf 5436448785)) (node (lf 136356019486902) (lf 909808493555761172) (lf 136356019486902) (lf 136356019486902)) (lf 927843788759089210)))) (node (node (node (node (lf 144038573555726) (lf 1080977171206242382) (lf 144038573555726) (lf 144038573555726)) (node (lf 11879686289) (lf 9150539918246993887276) (lf 11879686289) (lf 11879686289)) (node (lf 6040502355) (lf 141297579343898) (lf 6040502355) (lf 6040502355)) (node (lf 69827243499579) (lf 945840589646282774) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 114908697059469) (lf 6198817661073102192664) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711622825) (lf 9150666024534118629430) (lf 16711622825) (lf 16711622825)) (node (lf 14564368537) (lf 137449758998578) (lf 14564368537) (lf 14564368537)) (node (lf 3522845) (lf 909811792090546202) (lf 3522845) (lf 3522845))) (node (node (lf 120409073885339) (lf 8855274910680699322396) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564857) (lf 1080981566769725526) (lf 1564857) (lf 1564857)) (node (lf 15638241477) (lf 909804095509151756) (lf 15638241477) (lf 15638241477)) (node (lf 3441023) (lf 137447141163046) (lf 3441023) (lf 3441023))) (node (node (lf 3691323431) (lf 8855364983772758523934) (lf 3691323431) (lf 3691323431)) (node (lf 129207314800843) (lf 1157532865903755278) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443662547) (lf 1098956382189010958) (lf 16443662547) (lf 16443662547)) (lf 900814494413422636))) (node (node (node (lf 909811796654784651) (lf 6346364587667236257808) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 64325255864357) (lf 819750798149206062) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135158341) (lf 10804838436) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389566525) (lf 3355754518) (lf 8389566525) (lf 8389566525))) (node (node (lf 28589181566997) (lf 9297978751853001097240) (lf 28589181566997) (lf 28589181566997)) (node (lf 1126004373065261210) (lf 8855392020763685584954) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 120410684874907) (lf 1157559258209747018) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473729) (lf 9224254827052323602458) (lf 3473729) (lf 3473729))) (node (node (lf 51129237069837) (lf 981870489130188828) (lf 51129237069837) (lf 51129237069837)) (node (lf 46734412161093) (lf 141300800765985) (lf 46734412161093) (lf 46734412161093)) (node (lf 136904835670185) (lf 8559955861018387841038) (lf 136904835670185) (lf 136904835670185)) (node (lf 734172511369134104) (lf 1126015363751493670) (lf 734172511369134104) (lf 734172511369134104))) (node (node (lf 1417261) (lf 819747499614322728) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 1157509776561881108) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104933028053) (lf 81367216078868) (lf 139104933028053) (lf 139104933028053)) (lf 981880387217866798))) (node (node (node (lf 112711552966797) (lf 6862900443329807499280) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424767508503) (lf 1080959576537169966) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098997070630109380) (lf 141303216980004) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2105473) (lf 909834881834975254) (lf 2105473) (lf 2105473))) (node (node (lf 2080579607) (lf 6420178592157042720796) (lf 2080579607) (lf 2080579607)) (node (lf 12685107357) (lf 9298239987019668127816) (lf 12685107357) (lf 12685107357)) (node (lf 6241755165) (lf 1157562559160598638) (lf 6241755165) (lf 6241755165)) (node (lf 3391835) (lf 137447141064740) (lf 3391835) (lf 3391835))) (node (node (lf 52228882915351) (lf 9297933719155262193694) (lf 52228882915351) (lf 52228882915351)) (node (lf 1753288) (lf 141296639705100) (lf 1753288) (lf 1753288)) (node (lf 8322121772) (lf 693632410356760590) (lf 8322121772) (lf 8322121772)) (node (lf 837759151358033948) (lf 1126015363751493682) (lf 837759151358033948) (lf 837759151358033948))) (node (node (lf 1433647) (lf 8043564137036567134252) (lf 1433647) (lf 1433647)) (node (lf 14027448463) (lf 1157552657516003348) (lf 14027448463) (lf 14027448463)) (node (lf 66528440148023) (lf 1071938082556903444) (lf 66528440148023) (lf 66528440148023)) (lf 900819991971561526))) (node (node (node (lf 113810124972175) (lf 837748703984304144) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825655833) (lf 9298140896832749518900) (lf 3825655833) (lf 3825655833)) (node (lf 5973401685) (lf 141303216980006) (lf 5973401685) (lf 5973401685)) (node (lf 3408145) (lf 1099009158747635734) (lf 3408145) (lf 3408145))) (node (node (lf 14563877013) (lf 8043555121041219354652) (lf 14563877013) (lf 14563877013)) (node (lf 8523341855) (lf 1135019264740130892) (lf 8523341855) (lf 8523341855)) (node (lf 663585) (lf 666609714020384780) (lf 663585) (lf 663585)) (node (lf 3408249) (lf 1071972167417741348) (lf 3408249) (lf 3408249))) (node (node (lf 1318945) (lf 9297978755151535980574) (lf 1318945) (lf 1318945)) (node (lf 14027399365) (lf 725160913396727822) (lf 14027399365) (lf 14027399365)) (node (lf 131957436039342) (lf 1071934784022020110) (lf 131957436039342) (lf 131957436039342)) (lf 927831144039825438)) (node (node (lf 130854635823246) (lf 8855274919476792344620) (lf 130854635823246) (lf 130854635823246)) (node (lf 14027448525) (lf 141300398063638) (lf 14027448525) (lf 14027448525)) (node (lf 66528440295513) (lf 1098959680723894292) (lf 66528440295513) (lf 66528440295513)) (lf 1080966176089964602)))) (node (node (node (node (lf 13490266265) (lf 1135023665269669972) (lf 13490266265) (lf 13490266265)) (node (lf 16174686353) (lf 963864886713696300) (lf 16174686353) (lf 16174686353)) (node (lf 120410819158163) (lf 1157536165243994138) (lf 120410819158163) (lf 120410819158163)) (node (lf 138005018534075) (lf 1107970178647539734) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 14026940557) (lf 6862900447727854010392) (lf 14026940557) (lf 14026940557)) (node (lf 4094124059) (lf 1135007170112225334) (lf 4094124059) (lf 4094124059)) (node (lf 1794139) (lf 1157540566109143108) (lf 1794139) (lf 1794139)) (node (lf 3424553) (lf 1098962979258679322) (lf 3424553) (lf 3424553))) (node (node (lf 120409073868947) (lf 900805695837372444) (lf 120409073868947) (lf 120409073868947)) (node (lf 1548473) (lf 9298239996915272777818) (lf 1548473) (lf 1548473)) (node (lf 66528037642313) (lf 1107962482066243596) (lf 66528037642313) (lf 66528037642313)) (node (lf 734170311808974864) (lf 1071964470836232230) (lf 734170311808974864) (lf 734170311808974864))) (node (node (lf 57727112241189) (lf 8043744273325080887326) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053962173263995018) (lf 1157540562485264398) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1126035163149394130) (lf 7748542316153569624078) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 1080958479508570156))) (node (node (node (lf 42334217707533) (lf 7822104113566684741648) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702591025301) (lf 9297996778346138517550) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400632852) (lf 8657453092) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140754468946108) (lf 127550328455190) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 117108257235091) (lf 8855355973274968883224) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548349) (lf 9150566947541339553850) (lf 1548349) (lf 1548349)) (node (lf 120410617757850) (lf 1157555960211685458) (lf 120410617757850) (lf 120410617757850)) (node (lf 3375433) (lf 9076707896060143026202) (lf 3375433) (lf 3375433))) (node (node (lf 85837127663781805736230924) (lf 1134992876461064220) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5637767237) (lf 141304022384673) (lf 5637767237) (lf 5637767237)) (node (lf 1117024664621220008) (lf 9224038647673139658766) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 810737553325326360) (lf 1108016358136594470) (lf 810737553325326360) (lf 810737553325326360))) (node (node (lf 368677) (lf 8855355982071061905448) (lf 368677) (lf 368677)) (node (lf 936861435992506508) (lf 88520618459156) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 139104664461493) (lf 1044916484389912596) (lf 139104664461493) (lf 139104664461493)) (lf 95668451393582))) (node (node (node (lf 918828892453707914) (lf 6641602564839673528336) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 65424633258007) (lf 7896026217641687826484) (lf 65424633258007) (lf 65424633258007)) (node (lf 1761367) (lf 141304022384676) (lf 1761367) (lf 1761367)) (node (lf 1056881) (lf 1107993268392067094) (lf 1056881) (lf 1056881))) (node (node (lf 47832447000599) (lf 7379409283991684235292) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091061) (lf 8855365009061525962828) (lf 16980091061) (lf 16980091061)) (node (lf 6376087583) (lf 1157562559697469558) (lf 6376087583) (lf 6376087583)) (node (lf 3440993) (lf 127550328553508) (lf 3440993) (lf 3440993))) (node (node (lf 34636696838159) (lf 7527055295275178770462) (lf 34636696838159) (lf 34636696838159)) (node (lf 1477229061658452036) (lf 882794047046451212) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 62129856700463) (lf 7748326143371455447054) (lf 62129856700463) (lf 62129856700463)) (node (lf 981874339434151964) (lf 9224317900536851087428) (lf 981874339434151964) (lf 981874339434151964))) (node (node (lf 3154436111) (lf 783720901618548780) (lf 3154436111) (lf 3154436111)) (node (lf 131405532717199) (lf 1125988427461771284) (lf 131405532717199) (lf 131405532717199)) (node (lf 65978684325942) (lf 882786895388786708) (lf 65978684325942) (lf 65978684325942)) (lf 963870386754863158))) (node (node (node (lf 783713206245908618) (lf 9298239956233342550032) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8120639541) (lf 1135006070600597556) (lf 8120639541) (lf 8120639541)) (node (lf 5973385289) (lf 107762944606258) (lf 5973385289) (lf 5973385289)) (node (lf 3522833) (lf 1126035154961088534) (lf 3522833) (lf 3522833))) (node (node (lf 50029859676187) (lf 8043564128240474112028) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292335) (lf 1080977168723214414) (lf 12819292335) (lf 12819292335)) (node (lf 1777825) (lf 693631310979350540) (lf 1777825) (lf 1777825)) (node (lf 3506553) (lf 1126027458379579428) (lf 3506553) (lf 3506553))) (node (node (lf 270353) (lf 7600896314765679738910) (lf 270353) (lf 270353)) (node (lf 1663051) (lf 725164211931660302) (lf 1663051) (lf 1663051)) (node (lf 7584211025) (lf 909805195020779534) (lf 7584211025) (lf 7584211025)) (lf 1080953531370700830)) (node (node (lf 7583703087) (lf 9150485875051465343020) (lf 7583703087) (lf 7583703087)) (node (lf 14027432137) (lf 141301337702422) (lf 14027432137) (lf 14027432137)) (node (lf 113643749955258445145505848) (lf 9002893894868871446548) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 927851485340483656)))) (node (node (node (node (lf 13423149208) (lf 1117024659922944112) (lf 13423149208) (lf 13423149208)) (node (lf 3892756531) (lf 9150666019036560490540) (lf 3892756531) (lf 3892756531)) (node (lf 1089990970954121427) (lf 1071945232335880218) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1135045110511911098) (lf 107756703219734) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 14161191059) (lf 8855148807692109463576) (lf 14161191059) (lf 14161191059)) (node (lf 8254873651) (lf 7822338323837052616762) (lf 8254873651) (lf 8254873651)) (node (lf 52232909905995) (lf 1157559257807093828) (lf 52232909905995) (lf 52232909905995)) (node (lf 3391797) (lf 909811792090644506) (lf 3391797) (lf 3391797))) (node (node (lf 8043618172539944263818) (lf 8043708243428550230044) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1515697) (lf 1135026961321525338) (lf 1515697) (lf 1515697)) (node (lf 65978214719560) (lf 8781532961585907662860) (lf 65978214719560) (lf 65978214719560)) (node (lf 783715955024183312) (lf 945866977925742630) (lf 783715955024183312) (lf 783715955024183312))) (node (node (lf 15637815465) (lf 9150566932148176764958) (lf 15637815465) (lf 15637815465)) (node (lf 5167996997) (lf 1098966829294845966) (lf 5167996997) (lf 5167996997)) (node (lf 66528305913909) (lf 8781596013080202592270) (lf 66528305913909) (lf 66528305913909)) (lf 810743601377476654))) (node (node (node (lf 95117487743115) (lf 6862891436130552741904) (lf 95117487743115) (lf 95117487743115)) (node (lf 134152768102548) (lf 9298077843139431333934) (lf 134152768102548) (lf 134152768102548)) (node (lf 119311307530389) (lf 107760797122596) (lf 119311307530389) (lf 119311307530389)) (node (lf 69827243663455) (lf 137447141064726) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 99516339658901) (lf 981868290106933272) (lf 99516339658901) (lf 99516339658901)) (node (lf 8389107771) (lf 9298239979323086733370) (lf 8389107771) (lf 8389107771)) (node (lf 6241869909) (lf 1157555961688080488) (lf 6241869909) (lf 6241869909)) (node (lf 3539273) (lf 3355754532) (lf 3539273) (lf 3539273))) (node (node (lf 6936696433977169445004) (lf 6420241643651337650206) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1026937276964864197) (lf 725160913262510092) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 137454927306954) (lf 78068681195534) (lf 137454927306954) (lf 137454927306954)) (node (lf 954852741401444376) (lf 945866977925742642) (lf 954852741401444376) (lf 954852741401444376))) (node (node (lf 3020201997) (lf 981877086199955496) (lf 3020201997) (lf 3020201997)) (node (lf 61028331806795) (lf 882794047583322132) (lf 61028331806795) (lf 61028331806795)) (node (lf 9298276040563618513076) (lf 693635708891643924) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 927840490224205876))) (node (node (node (lf 25840603766799) (lf 8043555114444149587984) (lf 25840603766799) (lf 25840603766799)) (node (lf 12752191671) (lf 7896044232040197341236) (lf 12752191671) (lf 12752191671)) (node (lf 65426781003799) (lf 107756703236129) (lf 65426781003799) (lf 65426781003799)) (node (lf 3416479) (lf 1098989367538040854) (lf 3416479) (lf 3416479))) (node (node (lf 5838921751) (lf 7895918118056491204636) (lf 5838921751) (lf 5838921751)) (node (lf 1564735) (lf 8855401037858544992332) (lf 1564735) (lf 1564735)) (node (lf 6375989279) (lf 639588115316588556) (lf 6375989279) (lf 6375989279)) (node (lf 3539297) (lf 945863679390810148) (lf 3539297) (lf 3539297))) (node (node (lf 86441664369572614550798350) (lf 8855220868584682405918) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 14564270277) (lf 1157540562351046668) (lf 14564270277) (lf 14564270277)) (node (lf 61580100878382) (lf 9076491716680959082510) (lf 61580100878382) (lf 61580100878382)) (node (lf 756694358199435294) (lf 9076897073632771997770) (lf 756694358199435294) (lf 756694358199435294))) (node (node (lf 61026049777679) (lf 8855247897879028072492) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465229) (lf 10804822038) (lf 5436465229) (lf 5436465229)) (node (lf 135805995245751) (lf 1071938082556919828) (lf 135805995245751) (lf 135805995245751)) (lf 1135007172595253302))) (node (node (node (lf 927837191354310794) (lf 5829873772398985314328) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12416639157) (lf 918834387998048310) (lf 12416639157) (lf 12416639157)) (node (lf 5973286937) (lf 141300800766002) (lf 5973286937) (lf 5973286937)) (node (lf 3473689) (lf 945840589646364698) (lf 3473689) (lf 3473689))) (node (node (lf 49481915809819) (lf 9297969746852769595420) (lf 49481915809819) (lf 49481915809819)) (node (lf 516153) (lf 981901275455766612) (lf 516153) (lf 516153)) (node (lf 1925349) (lf 882782497342259212) (lf 1925349) (lf 1925349)) (node (lf 3416479) (lf 1126035154961088548) (lf 3416479) (lf 3416479))) (node (node (lf 1319057) (lf 8855274911780210950174) (lf 1319057) (lf 1319057)) (node (lf 6040420427) (lf 88520215789582) (lf 6040420427) (lf 6040420427)) (node (lf 132507192074449) (lf 1098956382188912654) (lf 132507192074449) (lf 132507192074449)) (lf 837761900606865448)) (node (node (lf 3288670225) (lf 8043699245025388494892) (lf 3288670225) (lf 3288670225)) (node (lf 14027399313) (lf 141303619682326) (lf 14027399313) (lf 14027399313)) (node (lf 136905641107641) (lf 9076707892761608142868) (lf 136905641107641) (lf 136905641107641)) (lf 109962102554696))))))
set_option maxRecDepth 524288 in
private def p28841 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x196454b859d14b6030c5424a7f8cba2a4432c8a2d152d25c6018865d1522196c54a89af14fa145c23e8659152e25c42a08867009a29fa542c4f506520c8c07849e78cba2a4432d8a95135e29f428b8659152e2a142cd89e715130d147ee85111981279e54284f90cb22a5c32e8a91135e29f42a08a7f077600c41da80270cb62a5428b87e109ea0ca4191854313ce0134027886712062a2413e82771162296c00380b501e140f62888346a057009c00349718cb22a5c16484d10cba2a441f6820302ee196c54a864f065225c2544c659152e0b24268865d15220fb410181770cb62a5432783290b3611e44b8c5f90dde1bc432f86610d0e19c436b8135010e13c4079815300b605ac4b849af8cba2a4432c8a97207e1974548865b152a2a2428c89af002a219c00b88b1208a410c81e902aa08300b4003503d8cba2a441f6865b152a12040ba8659152e00c4045866f0ce219cc32f86610cc61a1c33e86af0db203a45418903009e28b2541c659152e193c194831509a20b2427881350616056c0798a829513196c54a865d1522196454b87e109f213d42a1854113ce29fc825904720820ed41dd8027006201340278867120605dc10184d1059240ec337865f0d0e04d409b80a5207a11442398a890826001a825c65b208a2a52824c047000d411e32d8a95150a11e432c8a970b36193c2fc86f10cc219c432e8a910a8229fc2a189e7064e0c7482181cd207700c4026886702ee40ea822c27b04fa26bc00b88b0a087080410189af002a219a820c65d1522196454b8339207f150453f503d81e6196c54a865d1522196454b864f09f213d4194831d014a11540a18599120617e409386f10a86150433089e714fe19c41dd804d10ce080c81dc3ed011540e637790378dfe1bf281ac59b08f213242fc84370d8e1bba819c6670d0540c63068c2aa05f334c14f8c8aa05b0ca418e8147013a0512815c65d1522196454b8327063a150c0e489e6a053028400350218b2a4082813c029024540961568122a0470e841bf50218cb2186425881eca03f052c4be501d8142406e0148006a03308cc0c45017821a0512546c30b0bee3fac3564a7b8b9e172c4818a7b01f22a320b5c31502d540560858107000d404e01280549fcf13c47f38438a02313c43248fe30da5403e0bd84fc9ff309dc32a82b90c1e3fe2806c17b059e0bc4195500b85ee097a804c31f061e0792803c025000d047e2458452823b047c000811c8b1319741fe858896b32d5c5ac832aa00b164413150038cba1622800c09d01893ffe355830a9ffb15d42af44218842108c2ca84ba9ff70e0c1dc4ff98c923f967f2830a9fef162c2f14ff58a7e142a7f9c2531bc53fc601280509fdf16442f048c78ca219544634fed8cce1b7a7f5c6610de13fa60bd804f02893f9e36a86c78dfe1b1a36dc6650db613c27f2c6a91fc71c2c3844fe1870612da776cef5094a3bb234fc23506161a7c37f86aa9fbf310461e832a9fbb143c1a24fdb88f210e27ecc44d04753f5e29786049fab2d3c5a6832a85a7083416981c298ab315462b832a9fa71644285416582f205927e8cbb717720caa7e7c29d1e013f3617882aa8c9b194426c864c9f971c2c3524fc98a72142a7e3c6510c993f1632984d1061604dc3558fc38dfe1a1a7e0c6570afa0c2c37286e70d5d3efe32986570a953ef638586c09f77197432c8afd0aaa2bd27dcc65913aa28fa7dbc329062a044c0b44fb5864e0c5429d81e69f570ef41c04f818b7e114a0f6c1ed0a7219742b4831503da14e432c831d1f0207b41e98faa9f5f16342de4fab862a07b429c8659063a12dc2ca8fac9f5314e47bac65d0ad107b632c831d062a3dd40f68f818556187a60cc22903112fa612d8be8950705a44b84a2d8a86279a0f6c1ed1f56125c7ba8327062a32040f38fa9190e196c19183150b22323413081d9145a3e042074a81824e03f2517c5590aaa2a02515c457081d185e0ca852083db3eac25b8faf0b1a164430b8a2f183232e465d8255196e0c541918261064e2a0c1ea81ed172e077c14e8a2a950732ec12a8315064609841a68a830bda0dac65a4a838cba196c54a8a8f0aa62a0a517ca2f184a33447d3c29d1f3128be7d38315064609845174fb383b206a2517c497145d3e862178336945f196c32c821b1f421032516c65b03b228bc5168fb18b96103a7d7cf751f5319647d44fad8556186a7d5cf750cb216547d4cf7f0c353e9e12a8f9c9f4b196c19183151f47097c2f14fa18b3e16845494f9f874a0dfa7cec25318013e6e04f80069f33095410f4f978172001a7c9c65b0cb20c8c18e85bf1f2608e27cac22904393e4e32d8659088a16f27c6c22b04393e1e011807a9f070e6c1bf4f818b9e174452949d58cba19647c189d49eeb1964282853d1efe18747c08497062a0c9c0f3850506fe3e4c0ec8f871f1a3dd27c9cf8303513e461cf837e9f1f196c23485e09f1b321c7c5c29d043d3e26011808d00f53e1e32d82450bc6332c12a8c869f0b0ce41da4f838cba19642a2854714993e0660b8cad03b206b414e8c7e93ab27542a089d09eff0c7418a82aa9efb141c7bb4f7b83563de60db8c4e9eef008c0034f7583b230827b9c5450a8e2c5a7b8c01b011a0ee27b7c1d917f53db60ec81ac9ed70c9c18a81e49ed30fa4100851b0af93d9e19383230345) (ReplayFast.packedGroup 6 0xb24268865b164613d41948323075203cc2698b050d56230c078809d0cd51aae23c817304fa02a4355466b8cba0ea401686ee89a70ea432e84d3163200b452786fd095e197441184f506520c8c18a809d1f6e03c422884531352230c28880d101a6219c58782630bbe142c1b183890685197e0e4907089a7197419483150cbe134c26b8af713520f540b6465f8cb21974592865f15821834335465f8cbe19be18e8315055919ae1d480f306ee196432e8b25059213440b9865b1646193c191831d09561b3433586850df604cc31880a50b32167411e8a748cbf125c1d480f306ee293c32c865d164a0b24268817309ea0ca419183150c0e14f425586190d9a16442ca866b04c611ac3428867161e04cc06b80a501e2230a1d4c377149e197432c832906460c540b489a907522c6407b866f11860344433865f185614f480286188cbf196432e8b25063a0c5432f470182e61aae52d81328cdf197418a832902d226a426b80f70cb22c9416484d102e613d4191831d01e2029409986850cd61b34255865f8c0e183451143a98cb2197459282c909a205cc0fc84f909ea0ca419183a90cbe230c07880a50d5604cc612868d20a21994382866f0775197e527865d062a0ca40b489a901a6196c59184810752125c32c8b25059213440b9865f160a166c05481330d12198420786c9086d0ea61d4838b20a10ea61d486fd8cba1bbe41180068cbf197418a8a4f065205a44d48659164a196c591864f09ea120413e80d3161e104423584b90b92181c1f085990b3a113c7ec8a7487c30b242688631207217d21d4c65d062a293c1948169135203d4560814f0cb22c9416484d10cb62c8c32784f5063a0abc30384ad014602941d48b05017a02dc53a88c30b3a09dc24080d30c622c3c37e846b0cbe172437785f48753196432e8b25059213440b981f90cb62c8c327859b08f218c437e87010e0a197c33086650cf61b54364868d09e210e483083a914fa0e0c57b83e307c221e456880150026270c461827b01d519be16484d10c9e1664288906b0cdd41e60fc8327063a0724822507789f20c9c18e802d20eb0724839c3b920e34114503506f89ea0ca419180b701e140c607b9030a0db071402c4ff78cb63fda835c65b0cb2110482ac58f0b7919f6379867c9f6b31445e9822719153dbe04e800697071ab41854a958652008c82a4a7b86520c74080814294470abc56041f98cba07e44618a4f1f6a2e0c41180071ede1964592865b164641a453a859d152a07e4527865d11863ed45c18823000e3dbc834865b1646196427a8329064e0c8c18e83150b8e288c2df84ff0a1a14440d184510032105c05084131f4a023430c8143055e2c3c12f8b7b14f62e8a511c65d09ea0c8c18a858b0b1e099c2358a22a0d30c8c18e82389edf19741948323062a02740b48f6ea0870c8c18e823a9707196432e8b25063a0c540118025004e2e0c0f682b109762e9c560860d16313ed6527865d03f2230c1948323062a016c0b68f6f9352034412f886698df143c2984a4f97ca19746378b751f6a293c7b783d90add3ed65f28c6f16ea1974193831503ce0f641a685691f6a0d8c5f984f917de0ed41cf8a0698df1974193831500b6075c0f28a4e966705d4075808b0de319f437986708d0305d437886f70cc2199433886ad0d02021c185815701cd288e58780d710cd1aae32c865d164a196c591859b0b3a2c140618a748d47077463746878e161a8a0fcc0310cba208c0fc800706520c8c27a80f1014a196432e8b250cb62c8c3278315013a027c05b80b5016605a45828a750b8e24cc4d484c90b360b145999061184a1a3407b866516321c14337c4b90c0e18c20fcc329064613d407880a50cb219745928315004605b44d481f9126601140219043140d07e60b880250062196432e8b250cb62c8c327831d09a20b2483086870cbe1aac5168a230cde270c13d81f906160ba417188671f9a2b02337c65d002e0044568887903f60fac0b9866f0115419e13e85f501d61bdc832c6dd0d01418e0158006a037027480d5061859204da82fc09f0845417613b85f8952b322c6388323062a2ffc12f8a948ce713c404386d90cc7198c339505b8e161a4282cc65b0b16178482bc45708154156012816aa0a70c8c18a825ea0a3281c827ca2d2089411e29881a2a08b197432c9045208e2c92826cca1073e32c2825c65b0cb22c9c2e78b12a08f151451450458cba41127cecc8d1f3a31ca822c5412087151c511503f8cb6196405d80b90b8d40ee191831504c53f66191831d1fb208e2575c37106852a5612988668ccf199c33b4a9182962e62503ca2d140d2a1614981aa950712cc60e4a7f8cb6196427a85bf0b8e163c2284a078cba2bac32c8aef0a86281a53ec31d064e1974575865915de150c0e48a0694b703ac34386ff0cf51b9633186e4945b0c9c18e81c4935f196c2f149718bf20d6c37a89038dce1aea2e3c5c70a021702433c65d0cb22a5c5488a2d0cba2a4432c8a9710ce40fa458c0a508a9219e32d8a9512e222c413e8175135e29f423e865d15220fa44f38031009e01344818867040640ec33786710ce6197c33086630d0e19f435786d9150603a24f3c327063a073234dc6670d3525c64f3865b152a0c9c18e8a7f20862a1406180c114b6240c13b89710399410e4f3865b152a)) (q (ReplayFast.packedGroup 6 0x196441481f906520c74046800710fa00540bb820307da022449b866d0286405453d81090e1603cc56389ad163e1a4417184d702bd011e2c8861a802b011c00a865909ea11545848a91015219820e0c327063a197c27c83bb008f07041b881c10a1e011a133c0a5047907f61dc8340838307e432c865b164e0d8c56a851704cd02de32e865b06c231ba00bc9e7016e0dac05b80150cb2196c59381f909ea0c8c18e81c1048607f453b8519138e0d8c00b8a9108aa23240558b088383196432d8b2703f2070428c8f67138d099e00a8cc1189a1964191831d047632141148a76838319644148329062a05b45fc89ad0296307404e80070d0241da05bc6590cb62c9c0fc8ad507d2145c23e83590d761b9c33f81c1166207f405280b7119209f407540b78cb202dc53b81f90cb62c9c56a8517038207f459883e908fa0d6435c86f30dae193c1948315018602fc0b68bf9161224dc4d68159099613c205bc1f90cb2196c5938ad50a2e07040fe80a5166200546608c4d07d211f41ac86bb0dce19fc35e86dd0d6220a4327832909f20c9c18a82770b3e08c40758b09119202dc003816d17f21a044d6815701360c2c101887c83fb00546608c4d0cb20c8c18e8a74838307e432c8ad507d2196c593847d0a2e0d6435e86dd0dee005432e864f06460c74298850f0382090c527905d14ed070632d865d0a62140432c834f03f22b541f48b2708fa145c1ac86bd0dba1ac44d7809f08d2196418a832902da26b40b8865b164e20a40fc864f0646001c516826714522a5c0fe827105d20c2c82281c1058e06f45778937008a2d3a4d7c4f506460c54235825f135d2c3e5d08b990bda2e8a57ec5931f1d19de24083ed040605dc28b808b06b619dc57bc6b50d7d2a4600a865906460c745e98243176a29dc1148bbc94eb2f3c121823314ed293e00a86590cb62c9c27a8323063a090c22a8a770b3e2c224f3cb810cb228b40db8a2892e31ba433ac6dd0ce924ce10183ed010d011e32d80468d93162c2f040478cba14c200ac659002a29dc02390688d03196454a8025004626b45488c1c8cc30ca427a832301e2232200ac659002a011c2cc865b164e07e4327822104ee29fc19686810cc22b52340c3e90a2e11f44b84661802a011c53f86590cb6171c19c9050802b196400a8a2d1451005632c86c90cc2011c4148329063a00540a185bb804a40a200ac6c90a1a06bc28884f912660ed401380510cb224dc34085bb14ee011c32d8b2703f2005456a8517189a2f3c0c080a7138e004446440158a1a196432d8b2703f2005434089c70b76146453b8181189924ce32c81f90a8a2bba364c51113ce2bf2340c31d008e0c8c32c865b161d198628880470cb2196c27a8323063a0e2e2288b0e808f011c1c545c18b1e3e4a05ac44d0689011e4f39051014a166432c865b164e20a40fc8329062a00c4023804d009e21f449b820307da1984003809f02d226b4589858b0d022c242e08479016a232413e8b328d03027c58985c903f20fb410180a50cb2196c593864f017a02dc53b88c904ee0b0c24086810be91996286850a8cc31964828804710523dba1c5d051071600c432c8665004e01143308a2912661b244e1c1b7189924ce828865d0cb613e4286853106c20ed2364c6590cb62c9c82881f909f2145c56a868d86c60ed2330c1f913864144052859903f2196c27c817309a20b2409b86890a8619841da8a270d920cb42268fdb142519965278599071629d405280310cb2193c194831d062a001c81f809f02d22bdc51488f3059205cc26881370d1a199438286310c0e0abc25c893295ef0c54194816903f219642a18937135a2c4c2c58af69627196432d8b2709ea0c8c18a846b04c62c4c43385cf01ba300257bc659062a0ca40b481f90a8626b432d85e108ae2bdc58cc1b718912bde57b81b718152bde07b840e949f07e432c8a4e94eb07e432c80251ede293e41485430f390e2e32d86590716293c53a9051013a2bdc288844d0b7a14240034b0f8472171a53aca7520a6219a582c363068529d64f38a7515a22bf68388af789f20eea568c51120d529d61228ff706520c8c27a80f113ce07e42358ad115ee150c32d8a27142e173c53a4af78cb2412c53a8b1295a307e432c88a90a862322560c58b20b210a42de4abb8dba1a3253ec363003d29d606b8c00949f3dfc5274a5b8a22142a37ec6fd125e245407d88e88dfb1bf44c280f71575295661085751839293e52a838d149d295618e865909f20c9c2c6861b0a7a41d2527c31d064e070c0fc8659158e150c4fa4a2386720eea1c6c38d05460a74648438b864e0c740e4838a936b03ec615438d98560a7c607438b871a0e2a499c6591452254450e903113e90e360158932871741dc193831513ce24cc838838b070e0e347ba81eb063a0ca40a281f90cb226d449b89c38a8623ca4dac32902d613e4193809b03f219644da854310fa295457e803300c62cf24dac1f91416275c4a88a1d0aae03dc610493389f241ca461c363003921e60fc865b158a14644da46fd81f203d44d146fb8aea07e2377c2a303551aae35588450072218a355c035006e23ca335cc6b1986095464243a986c6006a0fcc31d03f20ca432e83a912660514816882320ee001a1d4c3a903f213e483c83b914f9134e60b83a516910ea632c865d164a) (ReplayFast.packedGroup 6 0x3a60ba80e88c63194c31846a78d6a1a9a34ec6b50d391a3e35a868e8d971b7436546bd8dba1af234ac6dd0d291b0e37386c28d731bcc35c46cf8dfe1b3a007c70b001d1b3638586cc89e31b7c27846d58db213c2369c6d709e11ac636a84f08d5f1b4c278430b8d620c2a334c6af0615003e334800e82bf05c40af415d82e20572044c177011105860b881609dcf14f47fb49e78cb2279a514c17f145124de0bf8936802f05f400b493382ee24ca772c17b202d30de54b8fba828705ec0a1409b82fe026a0a0c17b028104fe0bd813e828b05ec0a2416d82f205b20b4c17902d1161e32e85868b0b19742c245838cba160a2c0c65d0b011c2632b8f6881e305f407846398cb218e2302c65b0c09180e32d86028c03196c300416782f2059a31bc6590c6d18d632c86348d2305f434846c585b23fa2356c19b06161ab434bc6f30d2d1ace312862080cb087c10d8229044e019410d8221043e0a4c79a858d0d66102c2eb840f085217ac24b85c30d6f13fc31146b388be38e2032c293039e06dc83a80648d5315cc1de856c8d4b0c2c2788fed0d6501961c080650d8919fe7638ec51d7e3b2429c867f035a0a4c0ea840f092e1a942eb85ed0c461634765467f9d9219fc352c2571c3519fe0e7821f052606941ef81d588be386a0e8c1d103aa3d048258ed283ab09540ea907104aa3b9c7718ee51f320a4c005800d0d6e35a483d840e83ab07540eb81cf1dce3b8c6b48f990526069483d83dfa0ea103a0e8c3df03a23d248258ed483a3074433f81b7035119fe76b8ed9186a30dc0d481ad036606e433f8259049a0c2c35486b30e161ad435286df054a1294207840d06fe117422c84c7073a13c233fc1ad052606a4005800d0d6e19fa0e8c1d103ab06dc7de41d183ae07540e88ed71db2359483d840f0e12096c70e47099db214e461b8c350bb2175c2f885ed0e12163476d4709892e127c311864b05261c240d5870b037241f6354830aa0f7115c8355071832606a40c0821aa0d30c2c35a86b287bf418483483df0d83003471143df84aa41847cc829307be002c006867f1c4e1ade24b853920e2175c2f686230b1a38a233fc1bb035e103c206837f0702117422c839b073a0e8c1cf8545078a1b0c36086e70e161b6435b83570a3e19fc5a58b7d20f3008c046805487bf3e64149906107be41de0068e2687bf06a40e7853907be41d624b90738a72187c312854b0ae615aa838c457080e41ac1a7835306c60cd46b343df83ae103c1bf838108ba11641ef839f077a0f14360870b0d6e073c0c683570a4615cc2b64d6d8326002c0ca8d6d11870234461506b87b20d42834d061001a3892830c1b720bb06a47dec18d03091b161bf840f070241741ef845d078a3ef4362505d86fe103c20683a3073e116421c504b832e29260db818483df087c524840e83d307a418881eea08b30145c9c009174d299e27c83b5063a0c8c11d8659199e321c6568c4f19363324114839f0c4e299a527c4f9076a2e4c5c7839f149d40e6150821ea053196c2f18245205140c624b83808df718ec37d5029843e27ec20740478cb2011a802c62719813fde32c84b30b2218620c1c22903052bee57d8c749fb717b42eb4fb7895e0e627cec659095a18627c9c5d1043d3e3e25986189487197432c8a430a86291a351c1d70d4531be0db81aa98d7089c0c449bf8cb607e458e8519137d304e25d80a109692fa632e865903f22c5c3058ab497cb125c2074bd38c4e184a5e7c63b0c292ef62a08a06976b0d4c0ca8536969330746558b2389520e02566c4a7081d26ee32e865b159a2c5428e89ba95f732441298c0495e72c8c2f34a4595f629142aa8af2945f28bc4334b27839e06b2592c3bd039e15ba58fcb1f17ca3e7412b8c5c9483197432d865914812aae2aa81ac95532a5c32e8aa90aaa2aaa591c245043d2c7e7ce825517d12c4e51a860b14992c26304838095ef094c10f45618c761582548ccd119762b446504a498ba21852520cb211382147456749fb8c1e183400a49cd854606b24dac39f1825264e4e885531399256650584f906ee0ee432e89fb141227342aa8ad682d70c9c02d831503d60ddc18e82b1097625640b58a31154e0774548416b86ee12ec194805b02d60f0c548897d00ce28ca4acc37709760ca402d816b0cb2264c0ee83c312b229245238a410c1626d2577c60913e52a865508aa58a862a92575c39b06f92b960dd8b6295af0e945b14ad593da182c50d4ac7874a2daa54bc5590aae07e2548cc210952333a4c9cc210546333a4acc65d1326263c2aa895894ef12a41bf4a7595ca2b8c2a189fe949f281c32e865915ae154c4fd854315b121c654a865d0cb2290c4c78af500be21c4020803f15ae151c504468382e602a413c80ea8b6b03ac1ac8af70d0516ae2d585b50a1528a6107809a81db03b4064412382da048a4f3c2dd0c6d271e1fb84fc935f13fc05a457d8cae15f249bc3ff0135232632c828b0b6218020a3c17b028d21f610781c89053416c33c46bb8a1e2baa348c283002d1a0624283f109f919fe32a847909e1198623b832f06ad0b1e0b982c7006604da32fc58f013e111421241c1804e0e4a00bc48901e100560e08015002e008c32c882906520c7418a8f6f000e027c1558169158e26b41c68b130b22186c30e853d096d005600b802300b6))) (q (q (ReplayFast.packedGroup 6 0x31b41be83bd18cb31941a64c6d985e30cc1cd85450dc20d4c28f85ed1d96116628884588d5301947628c33185e14e4354839b0dc231961af8c6186ba13f2370c6e10681312e2878361068a1b861a6843b079a13f21bac607036e0dd41cf837f0a9e153419983370312061425f82c50b421b825d8c0a701d5199605086648d77006c14681a28d6f0c9418d817b02fe41b21bac3751ede42f48308f168ccb3f3c746445d8d763c4a1bacf6f06ea16540db81ab052611741b1834d077a0df41c0839b092e1adc582461f9e5217b47968511068512666308c6509f9117678b904b1eb11166220834686eb0194795904b1ec50dc62ca8426846f08dc2e1433184ae087a170c53904990a96110821a84b30fcc2c2424d8b1a1992116c3711fb90756214840c80cb0b840ea8065045a181c85b907703b20cc4385837f06fa06a40d68497036606ec0dc8293218a195c2a985d904aa096412682a51f96434483e9067180e2d2c7dd8bb08663115c7eb42e180ca42dc0ea822d20ee430c1cf8c3b187e115c22c845d0be2431c770424f86a60cc2116c1b703560a4c116837f0a9e125c30f422d836e01940d58293035207640eb81cf03aa42dc202839b074a0e7c68f8d950046023403d805500a60ef416c8381038a125c252831f041a3ab485d801d00323eec1ba80f080cb075485b860700ca3b246168c311d820e7c81a83c1077e0dfc70d849908be102c215842f0da61b6c7f58705045a15d42a985d90ba6093c2fc422d8a9a15240dc863080cb075485b81b700ca06a485f81b703520e7c62f83a51a1a0e741d181ab0526074c0ed8fbf21b60b843858e8d045a375c5f28fba845b102c0c4842d045a0ae435242e1a1b6115c22c8fe906a101960db806518da3c5c28a839f18de06a41708189030a0ccc2a682b904e607cc1f48fc083ab075486a8c4b21ad437e2ba837f035a152424b82930c3d43761b18344a1b30d741a64c4b989607640d6829321860df41bf83bd092e43142ba85530bb2096c71290c986c20d32862c5490c3f189430ec61f0a0a1872861c1d903521514861855e9897115c0ec81a9036606ec0dc90c508ba116486c86570aea15dc2a28d0518960dfc6b684992191436622b855f077a0d8c1a550d7880a074685e81d0a1ab101485d90bd8a1e0d841a683bd219a0df285dc1b7035207640e8c37703a10d5e0ee81a883ab42ec0ea832d06ae42f47634357a16e3b2486d8c31185a15d486b90d921aa17c40d981b906fa0dfc1df849906ad436e24f83c1070143662f7851f08ee102a2f8c57521aa435c0d981b9074617c286bc1db0c86157286ac575035606a42a5854d05c2074c26682bf0be30e741abc6a50daa17c448183570a3d43361cd8b04a17742d485d90bd8a1e0d841a683bd217942ee0db81a900ca42ec85fc37d0aae153285dc39b081610a484150b7a16e42ec85f8f6f00164334869c36b0699434661f8c3b20f9433e34a830aa19b0ef41ec90351acd42fe85b90bf2175432e12a8e1ca17f3dbc1b080b7218a0d341e683d900162dfc85f50c984b2093435250c786d60d3a862c361069d430e1bc840ea18310a41a350bba17642dc7b790c1069a0ef481a8ec121820d341de850f217943061a9836107be3b027b7c1b7035606a414981cf1edd42fe7ee848309f942f61be839b21360cfa370c7090c6240dc37050bba16e116422e8457069e0d441b08fe9877a42ec0db838106fa3fa40d581a91f7e06240c28499073a317c15c82e103e609cc35250bba06a3b0285cc1c50f3942de2a880650aa20ddc20281d18c0e074285ac45721670d8c1a750a983760e9485490b1892e0dfa857c221215b06dc0c450ab811a0072854c1ab0a9e0a4c35950a7873e42961be83bd21470d341a983dea1430d8c1a6509f8bda169a84ec39f1f41426e214840aa1330e7c154c4a506fd0a9e15382a8a12f08ac10d42a985520caa84ac2f902d9424e11085c2a123125c7c8508f9f8a15a2846cfc50699422e0048d70a1130e7c21883369fd30e7c7f48336a10f06540c24fed8e160e0422b8feca10b12947d5cfab0699420e1b18340a1030d4c199507f87b20d32354c1a906fa15340e786a8a0f7089c10d50758866102a839c3bd069941c61cd84290681419e218840aa07b08a410d5035873e0df252dc58d14b5405e217840aa0171b6c3894ff986a60d327fbc2571fb53fb61de83509fd3101c1bf467f873e0cda032c065080a19fa7ebc3511f8b0ef41be4fbd87360d0a7ddc025013a04e40904fb7874a0df2353c0091af50f7e1cf833280cb06dc03281a90356073c14986a707be3c227b7c53920e615c47b4c4971f551a9e22e845908ae06dc0d481ab05c23efc0c4860705721a9a62cc3bd094a0e02353cc5906a20ef41c0837d094a12641ce82a50d4e13c2385c4a5081d019603281b7035608640c44065836e01940d4444d889a40f2091c0a1024516d623f85b48dff0b947fc43e18ca60f82379c65520cd1b9e140900a8dbf05cc7e246dd8ca640d236cc02d1f6d1a0e23d86828cc30f9433046d7804a3dba35ac65b1fad17e632a85f88bef19542fb413582e604d2099c173026504c60b98130826f05cc09b46498ca21922325c6510c95191632886448c8f1944323408582ee02122fac6550be9022e0bb808a810f05dc04340eb82ea03aa073c17501cd) (ReplayFast.packedGroup 6 0x162c2df41d583aa24d428b85750a86189c2a08ac50c1618245138607063a0c5415686070cb613e45518ee7076a2b4425a4ac58c0e13e418e8315140e0ed45138ad1055a12d45624a27894233222e9c63b0ba524d60ea85170c0e0d4c32d865909f224d42ba854515da0ed41a28b1d096a2c6c2518a27196d2c7621484f90cb2196c57683b515a2168c6648a278cba0df41bf83bd13f62c9c2b749358aea153c1cd839f0686326c250d0bd07d319740d48b250701075628b860706a6196c32c84f9063a0c540ea8c93076a0d3c1f48aed065e2c1c4df8b1b13f60ab456143e98cb6150c2a08a2d14050756597851707d2181c1a9865b0c9e13e487685430c5218ac313854103aa32bc5138a0715a20d141dc8ca7096a10a4018804f163a24d425384a1026a102c7e184710d6143b61a983430736153c0db8c4683ab18243138caf15a2329c0ea8344a1d70a7c0d650e98b2211aa873c659206340c430c50e586a6196c32c8a410a36145c4e250e3836a40627b5c185188d26fe20884b4936717b46574879936621e24dec65d064e0c542838f6b03ce0f642b4487990f227ec4df49b38cba196c32c89bd13f6182455f8ac30a3226ca4dec65917d23b9c28c89bd0c1626c2773c65b0cb22c6c3058ab6958b196c58e89fb15892a7627a846a953727ec32c8a9d0c122a6a023c31d062a011c77382aa9f3b16547ce50df87aa437a870c65d07a615a286fcb9d00122fea86dc39b0665435e2d0818898d3065c63450d5885e1022868cafd04c5432e3db85530f6143264fd81ac9627197432c8b12a18b13e419390070135430e81b86b0a17f10a419a4a458bda332251eca3d0cba196c5224bf397e600346334a4d8aa6293285ec9fb035517562f685d498eb31d466b8255192128d61c184b4946328d451850bb99160a746124a358cba28d451c45df8bbe40ea85bc36b0a6142a665d863b197928d62a98a3494a7331c31d8cc282d705ac5d349938cba264a525c4970526187251eca970cba196c525855314a5275e2a98a3c932742a44c989d6a1532a5c32e8a090aaa282a851c1b50309423614f821ea0ef1674664506d811a006c029800700ee02cc53d504b82ee1b5436986630cfa022418280eaa0430b3c0a24fed85b207227f4c98b01ea24727e7c2fb02c93ef62ba854c971f2e345c784fc9f0f165425880a108493df61a9834e9eb318c481b8ffe9dc3117c2054ead87860774047c08f035135b60dd81aa9a3f00347234d059c8e340e0068f0899f712c4050837098cb00247184c618962188a61fc34d090a11aa5aecb5f16ba0caa5dcc58d0b7218825dbc25504352e062f685a4969b09540c946b787f2400a354c1bb035119962178de08c2f0e941cf8d0c8be3123c07845ef842216122aec3f3069912667f2864a88bb12947f6443b88ae0d421e0c49708190d2e6f0809d1d2d09a621a867e83a3102c1a98457069d023e1be85450abd0196032859506960744047826906fa0dfc1de8497078206b414990c50aa610ec2f7837108ae176412d90ca8877428c76043c186fe125c0ec86a91f9e3b02134c08f03a20d2c1cf8ec103b206a42a2855f077a0f0413490d31dc109a61cf8c3b187e1172047c1d10696023c0d481bb04d20df486f83bd21923b1c6828d6d04b63892134c1d1011e06a40dd8065069615142af855d077a0f041e1865104d210ec24c85ef8142003468f4499a1920e6c032834b093234141a58065073612645a78b4b169a0cb40e885f108da436427e44999eee0d3435b850706be0d7481084fc88772dfc5c08c6484d3074404781a90a8a157c1e180650696358c3548268811f074403285950696073c0ec81dd1ac630cc61786a904d20df41bf90bf077a125c0dd842519f610ec7c3808f09f909a66178c33074a33ec7bb850304d23ef421d8c6088bb0d342f883530bde147a032c34b00ca3b141a5806508ba429c76f445d869601940e881d9035206ec681800b1ad6008c0d78363011a3d6402a434b83a2117430b81b7035242fc1cf81d9035619940db81a9217e0e7c1d281dd03b2073c0d582930b2a35d46868bb71e2a0dac7c4834b079e118c24c4bb7836e15d42a586251f123df41de90310c41185e22e861703a1187e1b18ead08260d3a30bc1b7035242fc1d281dd03b2073c0db8ead088610ec2208617203206146bf8d15032a230a30bcced1a4e2ee45db84fd079e3e2222ec1d1036e06a485f839f00ca076478981d1036e06a485f839f074a0e6c0ee81d900ca35e422e8d111e5215d41b1808d0c3e185c00e4fdd873e1b827e7c425085219fa7e5c5950846118c27e4fbf879a43627ddc6231edf186416886389ed30a143004cf599ea014a1b2c3cd06ca0d327b1cb0506c63d661cd908c9d5b0d8c1a683bd06fa0e6c1a042698b2a00141a28347084612144e3426584d20c3c1324d1f9c0a3e9c70e4cf585b20712636c29d1f191b861bf8497084a10a419b46a9814239e470d8ebf06eb095c7c541d1a14e1aa41ba81d086970d2c7b4837083a3074483b86e11897003470f46e18b2a14e485490210dc20df41bf83bd092e0d341af835d18da312c19d83390a1600142124c6d801a33d2625c6b709f91b8629c902107360d8c005834d07b22dfc37041d180ca074476f46a986ea3b2435490a71d811aa60328ec5186630bc6258ec70d52)) (q (ReplayFast.packedGroup 6 0x140c194901d02450ca64f8832913b22aac27f8f9d0652276418a831d05620c9c00a8543146307144fa49ef83ba06b24ecc4ff13dd0ca619481491ec613fc7ce8315063a0ac40fc89f10aa227641938afd07aa07ac51881dd16264112194c503062a0ca45cc8a551746276427f8f9d1dce0f540914ee78cba19644d3831d062a0ac4615860b12fd295619489f10aa213fc7ce8659064e0c747738f6b185629542868c25038a302c31381b7129d3dae7738f6389fe3e7418e8315005a12bc05090249dcf140c18a8ba29733140c18a8b99174705b480e8168973307e400a8543064e0c745b1c1c512a10ca627f8f9d062a0c7407982b102d227c42a889d9064e2bf41ea81eb146207744a982a32089048e27f8123065128c65d38ba30c7607e400a85750c4e2e642868ba0865300b42578396824727641c180a1070e140c194831502da048c80a811a93e3276427f90e121bd27ae304898493b313fc7ce831d062a1b6415884ff0db23dd47ce89eb0a222d8c54589d893d727ac27f86d913df3e741c649eb93de27ac18a84ff0db205a47ba84f9064e07ac0158079072a02341dd49ef89fe3dd47bd49eb955228c24ecc31d064e071418a82b10cba196c32c8323071a08ec4f589f513de27c44f989d90aa641da5b1c02707660e52552c54515492b960e2805092b30c9c18e81c912b2290c0dd81dd16c5272e193831d03920f0c572885b00c6272a633cccb15fa32da58ac65d074a319c5b58539162a15aa633ca8b09412d3e864837e965b06ec5024b1d864e0c74011808d038a0152559c54517d1105685f8c9283ab0d4c0ea841515652b7e648821b180a088432d86591496334c2e385bf0852162c205845f19ad292e648822918ad10561a984150cba14e42b5834f08ae3dd41de81cf163a292c56f8ca6882b10545968353069a0ef481a8f631935105620a8353169d305e0db8a1e969f41cc2908ffd03b2196c1918315158a31ca596c353195a41cc592cffd03b2319a58ec6c9082a0d4c58e852100ca32b2290c57520e60d3c7fe852108ae175c0c5806518cd2c763648afd163a15d46654b1d8b2a2bf420a83530cba196c40f850b0a72332c8398ffd163707646394b15839e292e32c81ad14960e02585c2570bad2b7e32c81ad1496103a551c323062a43422b3c323062a43442b346c98cba14e45518568882b145c20a851d03aa0d4c55984970cb6196419183150c3a1b24562c5911f451b2628a831d062a0aac36484f909ea0d3455183db069e40742354ab399660d341de837d155f0e6c582863c95471974193831507b214e40f2856a95230c9c191831d062a06dc62a4a8b836e06ec5a749b38556187249ac31d004600a40a249278dae11422b3c659063a159a364c65d064e0c8c0d187828acf12dc7e6861c882b145c0ea83530ace15241cd83430c7a3eac1a9839b0686197432c8b1719260cbc581834f08ae104420a8ca68acf14741a985670736151c1a18f6b07d30e7c0d4838107d22a5c64d463d99660e7c652456786fe0754659851706a613e42b383b5068a10a431e8caf15a21034653463d8852196c2cc85ed0b3a32c42c885e108ae18f42048ca68c7b1974191831d0822110c11e8a6c8acf0754659851706a6197432d865915c60d0c649834f08ae1054653859515fa10442de89b31961105632d8659081243542148faf195d07561a9865d0cb6196427c860703aa07e42b386090c4e18f449386c9076a2b8c25a841506fe415465744158cba13e41da8ae3096a07e432d8429082a26fc2f08adf0b960cdc65046c9868a2a2c49a8429065a2b44364845708120dfc65346c983f2197432d8b0b0b961b242068a909517181c25a8ad1126b0dfc65749278cba196c27c8b15103e2b9c60984bb200e0ee231ec56703aa07e430586070cba196c31e866f157918f62b381d503f21824303831d062a18f407984bb05622fa245ec63b199118f61a981d50736159c1a1862703f2196c32c88bd09ba18f48268a8b073e249c49a8cae951707e45848c92924f159c2a3839f0312311a45ec3530736159c1a189b5151611f41f286290c9e1ac445e8fc3124d2a2e596839f165d26d64da8c16924f181c1a981d503f2159c30486290c562a2c25a86270cb61964493839f195e163c2de89bf069d249e25a81f90cba196c32c8c93193e0e942c785bd026a26fc2f089270b964132545c39b0cba24a41a18135075a0e9464948bd8ace18a423e864f07ca1b6c1cd862703aa07e4304860b0c0e0d4c32e84f5117a2a2c25a8343209a172c2358b0a9517159c1cd81d503f218241a9865d1546043c1a1904d0b9a40ec5454aa38736159c31381d503f21824305860706a6197432d865917d20d0c82685cb156610644df85bd155e0cbc64f48bd8dee1c4c0fc86070cba17242fa82ff04fa09dc7e38551117a12d408785930fde3fd245ec65d06460c7445e8a6d017e08e22b3c1d50c0e197432c831d062a159c25a8b1713f6289e1568abe90ef3f0c09a45678cb2196c32e81d516420d4c4108afd0ace142c2c7854907360d0c82685ed195e0e7c64f45678a0a196432e81d50c0e159c3378abe8acf196432e81d51042142c303853f0a2a0d4c32d8b2115fa0c544fd8b17182612ec2a4854b073606bc1a7834d137e0f642b385bd02da43147dc8b0f134e017c43b49358442) (ReplayFast.packedGroup 6 0x1482500c65909fe140430c84970246196c2f08afd08ae103c65348c3940207e428883a707be230c5048a1519a5282631d860919a22bf452a8cb891870e9c5008627142a0e9c091865d09f20c9c18e81c5152215345048ac711860f6a50ac6590a0213fc8184a018a22143c1d3812307be140427f86590aea15046558cc10c4e331c30c849706f50e9e1d383bd2141045e091850109fe196420d8c13096e045c30d49cf8cb2196c32e8b211982167c8218a72874f0f7c091865d0cb213e41da83a7140e273c2a98ae8874f13e409183b507be0e9c1e184f5064e0c8c18e8315073e0e945c78b1d16b1273e1ef84f902460ed44e783bd064e0c8c18e8315069a0d4c50083331fbd280627c8123076a1974193831d038a06dc50046a386d614da321cfeb0da50e9e1ef83bd0246197432c8b2f188e1a8c00a855309ba27041a6835306c6324c1d3836b195510560918414874f197432c84f902460ed457483a70756196c590827b0a2a066428990bf0b32196432d865d164200543278b030b8e11e411086db09e21bdc2fa86430312274e0de90688d470ef485083df024613e41da86a3139f154c5de46a38246311c649865d0cb61a8c4dbccaf0a2614dc1a983330a8e06242d083348d47048c64984f9076a0ef432e865b0a1a32ac3518547124f26dc573851d06651a8e0918c93188e196c32c81890442171c2148ff90669152e32c850109fe186424b855306f50f7e62781b707be152c6658c4f0d46333c65f8123150a21e457e84b48d47140427f86590c360a4c637454b87be32fc32e865b064e0c742a58511199217b43518927138b151c2a081c5143d249e2a583df197e313c2888cc90bda196c32c89c5170206045168a248d470f7c65f854b0a2233242f6865b0cb21a8c19d8927199e189c8728ad2924f048c656850109fe196485886188d470f7c65f854b0a2233242f685498cba196c32c8327063a2bb42a48ae68a97048c6568c9b073e13e41da83df197e197432d8659189e144c33f8333085243942e382210312061c2a1851d15cd0f7e2878c9b0cba196c29b835302460f7c65645498a8607145014123945a152427f90e1124e332c50a81230a1e14445228cbe824713fc8708549193628542a5892719961a8c4e7812309ea11ac50b85cd13a5285649386a3139e048c32d84f508d62852507c51b0309249e4e7854909fe438432e865b0cb2249c5128a1f0a82280c5238511067a313c66490d7141d291e2a484ff21c2152c351865b0a02178c1228c9b13a7102c2a585490cb61964214842f148e3322493c54b09fe43842a486a313a632fc287850d124d274e2a584ff21c2152435189cf13a61444664840b0cb20c8c18e859b0b3e08ec4f149d38a9613fc87085490a02196c2f182450d46196449389d30852291e2e382210436321a4e9c4ff21c215244e78c4f13a614740c249d389fe43842a483351935273e2a484ff127f43847bc49279936405c66446a38a9213fc8708f7909fe43842a484570a02196c2f08ccb06a2196435185cb209e281c1c18619143a06ac4fd8cce8d4713fc8708327062a115c2a4865b06a20f540f58b9d0d46274a2a5c12309fe15248708cb68a93048c2a48b190a95152627f854b139e249c2ba8549073624fc5458027072e125c52a493f924e15d449f81f90c7628442a549cf927e249c2ba81f90c76152c4e78a11836e314a4e7c57503f2182452a4927927e152c493850d139e189c0db8c50939f24fc00a863b124e143427a81230a1e113c2a5865d0cb2273c6688ca1085e2c0c2a28336939f24fc280865b0bc2115c81489270a1a322c280893f0cb6178422b90290a1e405c63c49c3802a197432c8a4d148d249e4e1854b927e249c82789cf127e048c49381f90aea00543138a110a02196c2a585e108ae14348148c8a942332d42868cb8924f048c5088927196a31246348184924f048c49f8a110c0e13fc27a832706460c7418a850f0a1a113c64b8cb91892189c2a7839b075a249c5ae9019031212e45e5822115df04e404e80ca9423152c508893f14aa18242a74a558a02196c51585e0942324fc280865b0a96178422b84ff07362f94493c6070cb20c9c18e8315072e00b401382b103922b544fd8aee8a9724fc303812309fe1964193831d062a29541cd904f0c7642a42a58397005a009c1588c270392129c56a454b8c0e295482790a90c76196427a8327063a12e44938cd10c4e152c2878ca1089e10bc0e28a108a97330c2ba854a924f140c32d865909ea14446508c53075a06245b38221124e171a52ac65d0cb6272431d80150c4e273c287850d193e31440c28bb50665273e0fc85750cb619644e78511193231340c4833713b3088421485c6939f07e400a8575200927267de8cc30a9e14343138cd0927f140427f865913b2186452a8551064e0c7418a802d0056009c615816505622e9c0f58b6b039207740dd893f139203ec4e74a558a02196427f89d90c320e5c1cd8a9114aa143c5894a558cb2140427f89d90c32048c1cb839b152229542868b139f7a331a52acca5197a3e8466949d98246140427f8659063a0c544ec8fad0971276652a84970246276465e8cd7081e117c6024a55892e048c280865b0bc2115c52a840f1979295627f804693e30f54015807e93b3140427f86591f1d0ca622f840e8247)))) (q (q (q (ReplayFast.packedGroup 6 0x1b522a5c48104fa13e482883b90062005442282c909a204d481d86890b922bf47f585f50a96166c20540bd89f241441dc803103f200542a183df09ea1e744798a170592134409a868b1576198c38289330c62218c2cc859b0b3a010450989e5000e104c05e8452869313e482883b5065a0ee401881f9002a150c08b865b0cb20114027804b12a222a443180d101a619dc4338a1713f2177c1a483390b7a282c03c8a1300c2166c5d046c589f241441dc803103f200542a1864f063a03cc3768143008a1b14025879d12a222a4431800702e2052c0a6827d040624cc05c867513ca0b1418546ed89f241441da81f907be1bb456886f510f217b42ba8cd30d92332243cc6f517e613e482883b5016e0f7c0328cc68deb2bf420284f920a20ed405b81f907be335c66185750d92319a376c0f3002a12dc37a86ed0b36152c5f984f920a20ed484284a506722bfa37acbf3209e13d42e4846b1fad1bb607984b7002a0f7c5f986ed094a152a376c92f117e1a8e13e848107c1152e27c9051076a02dc0fc83df197a32d436485378aea32da291c1170cba196c85b43a78cba19641d389ff1436150450c43a7835e197432c8f73074d0f7e32d865d022e42dc1ef4521960a413224dc49b06f5106608b865b0cb22b021f4c11721810f7e1ef83e9022e075430384190cde0d8c54d44a1822e2c1220cc4f9076a0f7c1f489fb022e07543038659035610640ca85230cde2a9220cc3df07d2125c303866f10f10fa65f98607022e197432d865907d212ec25a8afd09420e041de8351083226fc2de8521037a16ec28389bd15463dd458f8a67145e1e82290c3e90c0e2fcc2508381077a0d444df839b022e0d1a1f4cbf306fe14841f48bf28a4f0e0424dc3bd14560d421f4c49b07d20a4c5594521822e4334250c37f17e5126e0d585470c250f7e1ef83bd2142126c5f98f911931126e1ef83bd17e6196427c8379094612a44fd8cb5183a2bf424d83b5140e18246b688090b762d8224dc6070cba2b446608627002a294c65f856f039e2d3a1efcbf30c0e196418e831506fa0e045a4904f074a128c4fd860916c232d42dd82ad0fe50e2e129821a86ab14cc0ca8a4882472ae407a892c822f048c1aa811709fe197432c85010716186c659856b039e43ac63f438b89fe0a4c32e8117164e15aa1aac4ff0cba045c2b483bd15d613fc32e81170ad20ef41be84ff0cba045c2b483bd0a0215ac0e790e706aa2a440d4435586aa13fc32e81170ad20ef40918b2307be14444da85030dae144432d865909ea0c8c18e85bb07150f7e1ef850f09fe197408b8569077a2c8c18e8327038a0d5409185030cb20c8c1cf904f136a310464f8b090dae06dc5e082430466278a1efc4ff0cba045c2b483bd16460d5428983df181606dc250433b86762b9a20ac54313b90f7e18e8327038a144428184f5004a015c09c83630b76114c1a043a78cba196453a435586aa13fc32e81170ad20ef458a435589fe19748478116837b0c9c191831d062a0e941cf8b58822f06f408b85271ecd0cf62f1846a84f713e4193831507b607ac4c941bd824609ec0de8c468677196c32c8aed0a86280a13dc12309f206f4627834d077a0f6c281832706460c7418a808f06fa073c1cd83a51faa008c83641bd836e421c08bc1230cba196c1ef83a70a42005408b85750aaa06f429b808f195506f608b83df0a4200542aa83a7011e0d4c08b81bd0a8a0f7c2908575074e048c280865b0cb2311c655850f0a1a324c6578415066a062480c842f0b3e2f246538af90692417a0dec3df022e15d4091865d0cb606f4655850f0a6e420464941bd87be148400a81170aaa15d42bc83a70246140432d86590c9e13e419e833b15b228fc4dc8aed07b60d2403a827b0bc22b844c585cb08e613640b882ef18a617dc37686f91fc641a432481bd13910cee09184f906760ed219ec521002a0f7c08b8555074e048c32d865909f20cf457c8a5107b601c400e433d8cba196c29b852107be045c2ba81230cb213e41aa8ac9076a0cf42888a891596410c2cf8a6286ab0f7c08b85751662148400a8577074e193c23e83591206152c663837b0c7e126c36a41178a420e9c09185010cba196c32c84f916422bd44e0827b022e17242f083490a6e2b3c520847d195617dc37a890306aa2ba41da85110d450d561f2839f06a9045e27c81230cb2197429083a715ea0f6c32d8b21002a0f7c08b85110a1a0ed4574904d0b962c344db8349073e290464c41178246197432c8327063a1a8c57488c3022e00c41d281cd188e06fc51048c38cb2196c32e8b21002a048c289904d0a6e172c1a48b0c822f0d8c28780150a06140427f865914820d3c5b08a531eee045c30c46a38246197432c84f9076a0cec19e850f1482273c58145218cba196c29088c30d46144a461c927074e230c2a0837c924f249c46183a71429249e0fc850d118613e40918521076a0e9c1ef865d0cb626ec5298927024618ec304904d06f526ee0fc850d09f2048c1da865d15fa12d44dd8c99198e0e7c3048ae29377048c57e84b50a02196c2f081f909f20ed432e89bb0c12249e652863d124d26ee32e8af1069226ea461c8c3136f14341ef812319560e9c59248c38246311c2908c930cba196c4db452182460f7c2878511118632ac65786271966280465885ed06c6) (ReplayFast.packedGroup 6 0xf7c0b58bf2817313e401183db06a20c5401281170cb6196418e80b90b1a16f44d98107882212da05cc023017a28b4193831503d613e41ed8bf3132602e433b83c3076a2e5c05b8afd161d02e6193831503d613e41ed8bf3148630dc2a3837c808b044405e811709f20c9c18e83150172041c49a868b1dca04340228043096e101436483db03d604941a88411068e1b144c986770ce2293a33bca9713aa19da362c68917e51a2e32c831d062a187408582aa8d13019463346778cba2a5c4eb46718cb2052c438854313210496193831503d613e41ed8bf316f630841e181dd1486264a083c0b90cb20494338861d0cee041c00346778cb2141c2848618820f0a4c18e8107028640fc6078c251f2a302a338c31d0ce2001c0848143013e12da338c659063a0c5428385090c36043c15541258cb20c740798143024a187425b809f0b2a001c334c5070c3504960798f7e817712dc4d940b9945a049425d831d028a050c1ef8c2b0222196433480bb0172055c0118045174e052c4a78545131502e61ef8bf30cb2027c05c903f197a324466984a518ae08a453740bb8cd2049425d831d028a050c1ef8c2b02222fcc2a085430ce2056404f903f017632f466984a50b362832338c023008a2e9c0a589468cd3049425d831d028a050c1ef8c2b0222197432c8669004601145d3814b134e26242a3894c8cd30f7c5f9865d0cb219a458b8157094a027c65e466987be2fcc32e8159013e02e481f8cbd19a612942ce8a6c824b049433485430a8e06bc08884a102b2027427a832301e240b432e86710096262406788b68ce3049408884a102b2027427a832301e213e480983a9076919a61ef8125022212840ac80a1197a02745ec902d0cd2013c1ef8bf3022e2c148448ca48cd3049427a8323022212840ac809d01e218f481684f90af60ed402583a88c7b0f7c08b8aae8af7251c06788a689430f7c5f984f9064e0c74012802903920ee404d8ac716d62e9c20ac1bb128e216c1a4c06106f9049605e83df17e6196427c8327063a04940ab802503920ee45638b2d16d5055e1ef865902ad049632c84f506460c7404e80a117b232f464881250832334c11e8453045610cc5354125997a196427a8323062a11ac66b826308be1734543411187be196418a816d02d200a409281110202040c082861d02ad044618a816902da00a40888137826e001c32c85070a12186408a861a8223049418a816902da00a41ef8659022202740abc007145a315c0db879a8223044418a816d09ea0c8c078836309f23dc40ab4243811a006a0abc4a102230444092831502d205b401483df0cb213e427a8323076a044c04e80a1026e03c45ec84510c7a22e40548adc822719640038a2d0f36015c5454111824a0c540b4816d00520f7c32c84f90eb604441da891d02ae18f2088c1250cba1964498831502d205b401480bd07be0c8c18e80b70486044c088809d014204dc496891306922cdc6638cbd09aa172420c857b0dfe08f447f42438cb21d6c0034125824a0b2420a4125862a05a40b6802907be049412145f389f23ddc1dc441587be0c540b4816d0052090e0ac831502d20c8c18e809d0202028409b8cbd0692106411e82428693324465e84f506460c54131846b19ae095c22f8900848713d42298cd30b36167447d41598cba196c1918315000e28b4284825f0bc62c7c3c585430fb5049618a816901e605b401483df0cb613d4191831d09a2049407880a5013a04cc0038abb0a121c1412f86310bc616642ce8b1f04761ee20abc007026f196408981110c39049618a8169026e049427c83b909a203cc1ef832706460c740e681570c621c1455d8135047205620adc1bf0311056608b8159160a29fa0accbf3074a31440df8fb513b5055e32e8323063a16642ce824302ae277c2a38a6482af15042a189da824b134409280f307be02940998abb0e0a18c42cc9043200104de2688125062a05a407983df06460c74018813515761c1431885990b36167409b823b200104de18a816902da00a432e84f906460c745168057076a0144037834d067208f420a8a68817b0c5400a813702ae05b40b48159059202f20acc4f920a20ee40ad805b076a0cb401881f9002a150c1ef8bf30cb2193c1a4804f111a056433881750902044c08880a107da19dc499892f0c3a19a43338cbd093e13c21a4c79d11e629ec7bb40bd89f241441dc815b01e6016c018801503f20f7c09284d1026a1a2c55d86630e0a24cc31885990b360d24026806f087602f21a4c4f50e5a21cc2dd845282b713e482883b903f200542a18327063a42e436b413789f241441da83b9006207e400a854307be045c27a832301e20d8c052834520de030406181590592134409b8abb0e0a18c42ce89e50f9641220acc75d209223ca0abc4f920a20ee401881f9002a150c1ef864f0d8a0d240ad88a3111a22a40b882c909a204d4026868b15763f0c41c86630e0a080c1f689330c62055c0ac830b0be61ac20adc00902b519c6479804d108919a626884c9122e0ce4492415b86921b1427c9051077200c40fc80150a86056c4a888e9009a0b2426888550bbf04d4499854b8cc61a2a0adc48104fa05d427c9051077200c40fc80150c9e03440698867017a01342a5820307da24cc33886631fd6056c2ec85f482b718bc316866902b6)) (q (ReplayFast.packedGroup 6 0x333c2ba80ba81c7324402285050cb62bf42f18cbd048a10646698a4b043501161938323063a0c54648804515fa32f420c8cd301c6324457d821a81c708a462a4045992200fc8708ccf0aea07e466b804501c6172c2e68113022232f2089c1170b81044632d86590816276410d40e3808a00fc8708ccf0aea045c32e865b103e142c2c78cbd18ea2b7a022ccd7063a0c54156803f21c2333c2ba81170cba196c66985ed103e2af4285838d0b2e1b641de80448177147c1a9834d20e601161ea8ffd03ba2e9a01fc3df007e011460240b98cba196c19d4045808a00fc5f9815702b21b245fd80bb017217cc0898b74817700fc3648bfb17e60c9c18a83a5073e2d145f78023016e04445ba81eb17f20f0c2ba8870817300fc02281590d922fec5f984f9064e0c5405c802316ea0f6c0f583c303ba28ea05cc315008a055c0ac80b902d20c740a284d2817300fc5f984f9064e0c7418a802500520ee45a281c902da43145ba83a50829011601f8bf3022e13e427a804507722d1405d83a5014202745fb80e3068e114c20c80b881c700fc5d58bf720a2196c27a845117de419c218845715b606f42e58c00808b001402280bb807e2fcc05d81bd017301946004045807e2fcc2dd86d717ee2eac0328c01037a106422b907517fd00fe1ef8bf30cba196c32c864f09ea0c9c191831d008a02e4827839d074607b41d3845b16222c844128545144a072409b89ab02e200fc0ac80bb0b761b5c23580f10b9209c41f0847b01c62c1c5e5905908a500fe022845b0cb6196409b89ab074e0c9c18e80b90cba2c842a28a2503921b2418a8023007e05ac0f5887b173a017c5284137874e196432d804508b60c9c18e80b90cba2c842a28a2503920c540b48a95026d116e05c80450cba196c193831d13890f8627082ef20210e9e31e80b884e3197432d865911821504462426385de192a0f6c0b9209e07b42e885c9008a196c32c8323062a09c42a08263152509c605c904f03da17442e480450cba196c191831504c62a3a0f6c45701720e6c1ef811703da116c1388afd0a4109c665e81bd197507b61ef845703da0d4405c904f09b22fcc1d183a5073a011432d86590c9e13e436d86d50e26198c32286490aa20c0417782ed07b6016c04382710a822944038887a84e3197432d89a500de21d20f6cb37037a2cd20eaccb708be332a0dec65b1fdd02ee32c831d062a02ec20d83a682d7154402284f9064e0c541ed81eb1479044e1e18aea817b154c81a40b9808a0f7c08b865b09f20c9c18e80bd076a02dc0e280b9198e2a440ea836313ed02e602280b909f202f41da8157022e196c32c84f502260d3c1a683450222104c23585910bc6159c04e8fd91f01044627c811082af000c0028158822713e434680bc82233ddc36483da817b01142a440b98cba196c27c8327063a0ee40e6833a808b044405e81170cb6196402280b902ae05640898afd04f6027c2ca83a703da105c20d85bd06460c7411e831504c60c9c6398b1f18ba31c47e885cb02d5056632d865906460c540ac80070a12097c3ef85e3163d044e00280bd0222011405c811302ae2fcc32d8323062a06f407986d700ca2b1427a832301e202f408880450172044c0ab803107be196418a846b0942098c59a8bd507c20bac13884730af215dc45d80d1133515e646f80d1111115de1ef865d0c9e0b2426881350d0a2aec7f1830b0c92191c2708579133111ce17584d901ba035c32488a110fe1c3416484d110ed0f860898031008a044405e83df0cb20f8423984d90cde15dc4b780d3115d19be46980d3110515de1ef865d0c9e0b2426881350d0a3f0c7f186b10c921914177857712d90f865438901115a41d435141bd817a044402280b90cee055e1ef81570cde304c08e8c2b037a0f7c65e8bf30ce2115c1f046718e162fca1f0cc5906a106f61ef8afd19ae17340de415782b2055a0dec3df01420e3410f8c9082d708ac52b4113808a02e427c83b9022604440de8c130cde04740b541bd808a02e427c83b9022604443388677013a0f8427c83b917e6045c1d281bd16be0d1c1a18065023e10645b343e1808a02e427c83b9022604443388677013a0c9c18e81c907be2a2c27a832301e2196418e88ed140a251c453827d0902034c4fe846b0b920f842cc859b0b3a114c11e89dc8cef0c7432c8315017519c62ca827b0ce20e9a089c159022519c6193831d039213e41dc8bf3022e196c32c8323062a027c20b82ab0b7a0d1c11e81bd0d12302c5458baf181e089c4ed43a78cb20c7418a89b284f70284258811a817301140888001000602e41d384d30052431405e8bf30ce209ec7e28fa884f70c9c18e81c909f20c541ed81eb0cee2cf45ce81bb04f519de27c83b917e6272c4ac4671864e0c740e484f907722fcc18a83a5167a1b241ed81eb12b219dc56b44d3864e0c740e484f9077219647bf861d092e134c33886898cba19643448aa10cba19647f48543131203d448d468993d223b407a894689a72fcc269837e8ce313e41dc8bf3022e2c140de44a197e6019465d43a7894205ae1ef8b6b17e62b1c25d8c2b09f20ee4193831d062a072415883a70376049407d89e881730f7c01180b90d922e4a092c8cd129603e44a140b9804600945f9812502d602e4344416b824a196418e8315080a02ea092c4f907b6) (ReplayFast.packedGroup 6 0x10922a7c46906a115260bf817b00a514de0bf817d003514ce0bf817900f1148e0bf81790a430f5403c44fd844e087227cc67d170513d627082ef02bd0f7e164863083970fd41ef41c7838e0c640e544d3803e006424283ff0171128610183ed0af911ce13e848101d21bc404443e787ce131c369445b84fa17d220cc4a7081910562458483069d102601583d507290fa62c4855d20050f7e104807101350e9e30e86230b1a18e21d1c5710416400a1cec34d063a0d421c6c28304bd0e2631385a886ab430c318433b89461032195c3fd0b0d0c9e1f783da864712b41b8431d890a056217ac2f502d90b3610682cd016d0c561568118856b0ff42c042b3890602e2153c4ad072d045617a811502d10a9616c814284e300ac29e8396849f120c208846a849b13a427584ed0c160b947ac4241851e1ad211fc49501e107e62b1858483db400c2c281d58c6e14e41268638837b16b416b850b0a7218da0d3c4ad0b2a0e5c0008424802b00547e54183802a0a9a0acc015138d045e00a868081c7005480740bb802a403205cc01509f902de00a832a808f0a7c1518dc2808b0acc18682b4807f090418b823e802b196c32e8117002a01142c680b718a206dc01f8159198100fe00a80450b1a02ec05b8cc9007e14f432c831d062a3ef41cd80470c3a0e5c027c02d0555011e027803f002a14f402380450b1a02ec05b8cc90aea07e46458cd1092e12cc20790bb1f2502de05d8015008a163401f853d1f3a197432d865909ea0c9c191831d038a08ec07180b70bda060c6278575143e29c45908a8b0a8e168405c8b010766113a0c1c18301c602dc2f68323002a01142c6831d04760c9c0e2865b036e08a44f0418381c602dc2f6831d064e071405d865d0cb6321c61c8575182d02de08b865d0cb602dc61c8355190905668438532816f00fc00a81170cba196c32c80b70a6606540268159043e0a4c14e861d0966302a0acc65b0cba045c2998195009a038c12a8c32816f00fc00a853d008e19ac05b40e386460054022858d063a08ec19381c5007e14f402380bb022e197432d8ccb191a28446298183045206544ef85330aea330a05bc03f002a1964642821f05260a74541861c809f00fc00a853d1f3a01142c68cb9008e32ec0278cb50bda02ec65b85370a3e0d4c1a6907307aa3ff40ee8b96809f196c32e81170a66065401f80150a7a3e74022858d19723204624804d836e060a022c03f002a14f432c831d062a186430d84b30555005601f80b70a0a43840228327063a0c540ac81f9002a0ab40268c870a8609c2026c159002a07e4022803f064e0c740ea90510a8601340e28a0b0706038a026c045037a056400a81f9034e18a4315854320a20c7418a82ad064e27d430a81c9009a013c25381dd006221bc2ef891483ab2a5c0d3c159002a07e42a181a882b306f405b81590b1601140d3862719161824305865b081e115c57941a783aa115c0d3804513f6103c0de41d582b2196c82985e6834f069c18e8315055a197432c83270549069e18e8315016e0564156858b037a011432d86591992321c313829f1586196c10f82450bce087422b859f081505660d38ccb02b217340ea8045043e07b20acc1d50cb6196418e8315055a056456141d5808a069c66581bd13f6182c7d881bd080a196c32c8a9d162207545fd4159834e06f4022860902b1069e022863b1636011431d8a11008a07b414f81a6837b02dc022824f037a163c2c9833b117a334219dc24f016e06f42c9804503da0a7c313833a83db07b4643433b863a0c5405b81bd055a093c2c980450cb20c9c0e289f3036e284431d8c4e837b093c02280b70cba1964193831d062a32dc0de858b19720ab46408627053e0a9655f855503ce28da127c01503f20114193831d062a093c2a182ad190209c614f8a30849f0c7418a80b7055a163c00a81f9008a0c9c2a18627205e28c20f6c63b191906f68548cb682d7048c4d04159999607bc643415781ee244a09bca371472182451940e393f6182c50e40b7816e011408b8659064e0c7418a82ad01c604dc28581c50f1a1e74305879a826f02dc01f853b008a04dc3138cc9190e196c08b86590b7e08840888044826f02dc01f853b008a321c14f831d062a0ab40718659064e07144f941138736153a071c0e3127e00fa05bc045022e197432c8327063a0c5405b89fb0226142c0e282ad0f1a1fbc2a187f28227011405b89fb007e0c7418a81130c1207e48288543070a0ab455481a68227011405b89fb0aa200fc1938315026e079c08983851f7206bc0d34137808a005405b89fb0cba196418e83150aaa289a089cc37138502de02280b70c4e005431d831d062a0ab432d8bd3053e0e3464685e10bc6115c08985750aaa321408b865d0cb614cc0ca8045053e09140c98c5c82270114313803f022e197432c8be9104212bc2858c810712435420483e918f1044614f821c816f045c32d86591f4a04442de85bf085208840228137016e0a7c08940b7991a31e437d80b7190904de02281170cba196c089829f191a1bec31d8c85209e093c2984113808a2f3c10e8c8c82230114668902f179d038e01f853b1ef102ee01f853b21c101160228523198d011605d803f008a14ec667857503f2141408b865b0cb232440718cd70bda173466982a50b7d02ee01f80450a76))) (q (q (ReplayFast.packedGroup 6 0x1b6c83483e303ea2a9c2b28a3282571384131412986360752073c17d026e22d40b58ab7090209f40fc817b121a05fc436817912fa05bc10183ed0256039c094812d166504ae0be88b502fe21b40bc897d02a2053423940e7829e0fb410186a5061604ac097867520ca24cc0a580e6829f080c0aa8153029e0c2c33a906508dd05ae0fc813702fa22d40bd890d02fe21b40bc897d010a13dc190816f06360b0c0b5827904ea26c45308645156a1bf41f684e105fe18e430082410246172454c84d108fe0f8217fc17d116a05ec486817912fa05bc2cc85b30b622ab409184cb08f60d520fcc17902f6194437e416b826e13a4161816b02fa22d40bd890d02fe21b40bc897d010a13dc190816f06360c941858fff0cea419417f9037153213744d88683155a07e431c8605024614a455a83ed0a86022c4f680310399137609b84e9058605ac0bf886d010a191426e83ed156913a60bc897d02f6138e17786fc858705ec09b890d02f225f418d82c305922984320812289bb05f445a817b121a05fc436817912fa13dc0b7830b1ffe419481b82ff153209040fc8aad099611ec05486a5029e039a17fd0650cea11fc32e41f98b3216bc09184d10c6105ae0bf886d03fe080c4d88645156904de042817f02f205bc0bd813709f203d415e885302d6138c27584e908f611fc2408995130e267c0fc86fd05fe137483481ff040624f4335899c89bb13dc0bc827904ea24f44b385b304810bfe27b832102f21c5438386490b9218042cc85af0ced07e60bc817b05ca1bf20b5c17909f203d4042817b02d624f437e813704f205fc0bc80f510a607fc15e816f09f60c9432882e50cb241a418581270e2a19d404584e507da192c4ce85510b0905ae0bc84f901ea05fc4298137010a05bc0bd831b0a6e07e417f826f04fa09d44b5899f12ce19144ce83ed0dfa13742e485dd132e136432487130db605ac320c5b10c7113760bc817b01ea1bf40bf885307da0af427b832102de23243018f6902d6268430e85150b32335431887030e0a1b9436d8641094107e614d84f901ea14dc0bf817910a602140b7817b063613ec192866f03ea080c4ae899d03f2161433585510aca261c4c686fd074e0fac26e86370c9605ac80546778c622682337c4f901ea05e433b8967026e05fc429816f0a6e0af45c1867d061619d432e89870cd6267418d866f0c7216e433889948cef05bc27c80f50a6e0af45c1867d176204da338c0a901d519be27c80f502f205ec18d83251342150c0e281248cd713ec192852d200519761f5862d81d6049c045453782f2195c32a899d0c8a267a27cc13702fe05e40b7817b063605f4470884305c614dc49686390c5a16c42d788fd019a248415c8275015611ec594865911d61914494820309f1196e33e80ea8cb307fc27cc4f901d518b60bd817f10860c9427d8537125a04dc495827d090218b480189290406195418d86390b3205e447082e3010a05bc37e84e1052e41a438a86f90c9615d42fc462d82f624ac32a831b0c6e18e42cc817911c20b8c0bf88430eae05bc27d83250a2a0b842fc85850df224a4101906905760714477453782f205ec47082e3026e0afc29b892b04fa1204329817b02fe210c0bc88e1010a05bc27d83250dfa13843168515200624a41018575093118b60bc817b11c21384329817f108605bc32c892904060fb483486a50df218b42fc465982f205ec47084e10ca605fc421816f09f60c942c285510c961c3c38987151fd641a42fc81f50c5a23dc36d856507c6247a29bc2bf0ca618940bc817b11c20b8c0bf8843026e021427b832102de13ec192861d0dfa14bc80186030c0a331449485c90b3215d410186470e1a1c5481b90690c6209d426488fd0b662482297c17f02fa14dc29780188c9f191429480208c7b05fc0bc884f040625fa314c17902f6260407b891082af05e40bd81568bdf05e40bd817d110a03dc44b446f9266049c073416b81ea13444d0413782f205ec0be889d01ea222a042c31b0c0e18dc0bf817902de05ec27d832502fa1bf4328816b0c5225f44368ab9121a22d427084d10c7a11bc0fd820303fe07d456a8ab5136204dc2f790030a5614b42b28ab715322a9c24083eb00c21b548258663024e0212237c17b121a0c6c303863715721344164817912fa1384177817d116a05fc436865102de13ec192846f20d21c5437c8fc70b92193c55a90030a2a196455b852915320fac23f86a48cb30c6c3038637157205f445a84810c4e17e2327c16f20d21bac0be88b502fe21b427b832107da128435285150902180c55b446f82f225f427082ef02fa22d40bf886d0ca213dc190816f04f209bc13e8275136229e455b8a610c8a2ad41f6864f0c060a2c2e485dd155a3f1c558846f2015193e28a852f0afa2a64374847f0db5191627d83250a56400a31ec31b0c0e18dc0bc817b0dfa05ac31484fb064a15442c28ab50aaa04dc192831303cd097683e868704b905ae0bc817b0c1e182c0b5462982f205ec304815782ae260a2f9c31b064a07122f3cc15074a2d1a2e0c415017116fe192831b02f605fc57245bba0ae0d422d6c17302ee05c441d801311ad157e0ee855e85170a2c2d986048b2f0d3c1f883508b030e5c1f783988af30fcc2c34577838e1e422b3c53d1f75158e1af834486e30fbc2ca83710566) (ReplayFast.packedGroup 6 0x5e40bd811d063613ec1928313077a05341d38585183e14f44ce89a90ab230544af837903d6039c4c4407d80fa0492073c3b9004614ca042c02102f205ec08e84fb064a1d1446a88e101ce238c2c2900302520212073c17902f6238446a811d0042039c042c08511cd048e0e7807681cf05e40bd811d0042039c60f831b0c6e23a41d385550aa614f40478c1481cf05ec0bc8021023a039c09188e6824b018c5bb4123863618dc29c863902f605e40be887f0e8a04bc2d588d111ba03340558bac81cf05e40bd88e111aa04740108625010b183430e8c28804313dc190817f02f205bc0bd831b02fa0214073812301f603e443f883b0042238c32b820307da04dc09285510dfa053417286370c96239c38687111fc6130c15f90370dca1abc318857d0902166428a860511c9049609b817b01ce048c07d817f02f203e441d802111c60fb4101865702fa21fc3a2808509ee0c8418d84fb024a18e447384c3057e1bf430e82e5199a15042a9857511b2236c662814f08f611d423f848111ba237c46b88e50672180429285db076a0e14285414f82f205f40bd887f09ee05bc35786a51fc609bc13e864911a623942e48f68824b04dc0bd80e7024603ec0bf817901f220ec01088e307da080c32b817d10fe02140b78599024a239c26182bf0c621c1436d847b0902237447285b311a21bf413a824c824b04dc0bd80e7024603ec0bf817901f220ec01088e307da080c32b817d10fe05bc09285b10b72239446e827d090212fc36d86fd05ca0a5c1854125863618dc09b817b01ce048c07d817f02f203e441d802111c6080c32b817d10fe02140b784fb064a0c4c46882b904ea1bf41d382e50a7a0c2c83486750e2a192c2aa88cf03d6016c49980310772072446c8037024904de073817b02f2054a097c5b703790086073817902f6054c073812301f603e40a7812f02f205ec3a284fb064a1614801812911ce0afc26186530a2a05fc0be808502de1b6c27886d30e0a40cc35c8631026e235c1ad832d02a22394322802082a316640bc817d02f621fc27b827d0b3603ac45888dc826f16640a7817902f61d1427d83250b0a400c09488e702fa21fc190831b026e239413e859d11a2099c075414f82f205f40bd887f08fe120446b813711c904be091817901ce03ec07c817b0e8a13ec1928585200604a447382bf0ca615440bf883b02fa21fc042816f09ca0f8c1f588db11ae159409b86fd119e239417281f504fa1262091c0e7010a05fc0bc816f02f60c6c27d83250bde048c46a884f0ed207e4097862904fa053c27283ed07c625fc4bb85850aca07b42a886fd12a6055c17681f5059212620a7c0e70bde04bc314848104fa07e40bc817b02462354262817f109e02140b784fb064a1bf426a86db09e21c4c0a885850aa2192c180814e82a3039c2f7812f0c5212040b7817902f6048c46a84c503f21bf426a84f104fa05fc427863d029f40cc333862c825f07e40bc812301ce05ec0a78151025e054e26a86fc82a305e4091817b11aa039c2f784f7064211ec23a847f12f225ec4b986fd026e18f40a881530c06181414585dd0b5e258c4b48157058a029c13a82eb0dbd054e09b863d02f225fc0a7817f109e0c941898515011619d4374857d0aa215540f3895282a305e40bf884f02f6235427d8031006a288c4ba413789f60c9409b414f82f205fc42784fb064a0fb41f5897f12e604de2949002825f039c0bc817b02462354262817f109e17bc0b784fb064a1b6c27887050cce40cc097897f20061914294893b12e607fc13c865c825f039c0bc817b02462354262817f109e17bc042831b040604bc2cc863902ae150c092817902fe213c09b8031011504de18d8325039904be0bc817b11aa0c6c1ef89830c7216bc2d8897912c609d4338412381ce17bc0bf817902de05ec18d817d01ee135c41f86fd0ca204bc48783ed024618dc31c83a70b3214f409b86290b5e16c448588f9019a12fc23d80ab0d622f1436384a5086d04de18d81230c6e0e9c29e84ff0c7216640bf817b01ce03dc41f812f121e0fb40bc86fd0ca2135c2f784fb04fa12040a781510a2e241409b817b01ce03dc097890f09ae05e437e865102fe20fc1f685ef090202140b786db0e262aac095415182de32a42fc849d0c85053e2f5817f02f620fc48783ed02de13ec28a85310bf21bdc36d8137898212fc4838f851215048e09b817f02f6039c07b883f025e243c1f6820302f21bf4328812309ae17bc042816f02ae18742618ccd0aea3314297862904fa120435286db0c5e1bdc2fc413782fe05ec07380f7107e04bc48783ed040605e437e86510246135c2f7808509ee0c840b7831b0aa2192c38887130dca15f428a814d0c6e055c26186db090218a409b8604829b0c6c29c83a6826f166438690370e2605bc0bd84c30c621b6c162847b11f216cc485412f82f205ec37e8651024605fc07380f70e9e135c2f7808509f60c940be85852006154428a81290c96055c38787130e2a130c7f5812f0c9e18a2097c17f02f620fc0b7827d090217e436d862f07c641a448481f50aca23d2091c17b02f2138a073c17902f604dc4be84e302f604dc486817912fa1fb427d832501ce2ad42c290030252048c16484d10aa205f445a816b156e120413e81f902fe21b4042816f0dfa138432587130e2a)) (q (ReplayFast.packedGroup 6 0x11d620a842288e70a747ca4439873e29da1efc58101710f0652f896301a622aa1dccd3f053a34e21d5c2fb02d90d860be817b01890b0e1618d33044e363a1a4c22906c10b0e11482331a510a2e2058457218d08be14e821c817b0f0405e822f05160b0c1f083b9086a127421485010692118c1ef809f084a125c05c800d0756350a1efc00d1a410ee621a849d085214046bb8d27013e417c2128463092e02e41d5c381077a0d561b3834c85870a2c11785011ae20d546b4428b845e10a41458da11b36098c577845d1ab90a2e217828b1af108be11782c307560f7c21c83b91a6510e62148501086a34c41a4845708d234d4690825b010209d469b43df804e140c7cd43b99b1e3524113838a8693417c2118473069234a21d5c4e30587009c2818d7f085e10d41618d78845f009c2818d71085e10d46b58f9b1a4902f605e8437045e10e215fc3df1af908be33f83610452361a05ec2bf078211d401384ff066e0e6c19a839506a60f1c05e8b9f098502f61dc802709fe0cdc1cd80bd092e069c19685130a2a0cdc19a83e506c20eac114822f1b22189c30885a30ca218ec31f847d0bee2e1432143b9804e13fc5cd83b889bb0a8c7b644c3817212fe231834e88eb009c15f84ff16fe0ee619b839b072a0f1c05c846307710afe15f845b097d0f7e0068d46857f0f7c15f8d4487bf003426182bf1af10f061e084dd07be0f0428084dd09c61274214832d086a003423984750845138e1ef828b885e0a2a26ec49d08520cb42808d7f085e10d46bc8d2720be11d623180b906ca144a1e0c4750781130e33f8d76897f19fc6cb44ab801a352a23ac4ff004e11d41e98395073a12762148b9f086a0b9224cc3d306a111d627f8027066e0e6c1e9839488e7027c690446f8912032222dd05707710dc625681a706e20e62229c00d1a7d10e633f8d9a886f358c1f3c00d1a750f866bf83df801a35221e0c67f07090ee67be8334874f003470c43859aee00346a14361866e16a42a3818886ab0e7c21484351a4a027c85884248693094c81e4339853e31ba17fc29f1f290b960be817b019a2dba171c5a708ae0914164c5eb0bc90b0e7cd8d26857f009c13842bd845242b2153c4b900410a5e150821c851700346a2427987a60d341a8831d072909d6256856684e313fc126426787820e62131c42f086234ca126c40d066e125c1cd8396811f05d4047424182ea16d211fc17707cd07fe0ba86f2826f0fbc09b41f98a723f4a05ac511016907b629c856883ab120422d41cd805614820dec28301e1069e29e82a682d714f40d341578b2217a20aac2f902d1054e015852282a30a4411f414f851a03c20a6c3f5013504de27983f106860d042888452826b0c4418f825e825f0b5c31a4125840e048e17b81e4823b03ac21c86c70cf5039e2ca850a81cb03d447e40bd804e0e5a041c59308d2109a040c63b0bb101f614f81aa80e700cc483402182f205ec08e8021024a0c6c19281c5010600c403e802102f205ec08e807302fe016442c885f107a0e6c17184d70102131415e81350c0e1a1482d86cd02be12ac05e814d183d020e03e802102f205ec08e817f063613ec1928b47039206ec04183b90bce216a041c17902f60474010807d064a0c6c0e48b47037605fc42c885f0102181c41e82bd098a01cc26b817d105e0c841bb853d09561b443478133014a029c054885710ba2ee411e408182fe0c6c31b8c290c1a218203ec02102f205ec08e807300fa020460a80e50056020a072c39b06360e5c29e8637185215240bf817b06360c945a381c9006a06ec35588ef0c1223c2040c39b02fe05ec1bb85e700b206bc029802316ee017c0d4407d82f205ec08e802100e605fc03e81af03762d1c097805080fb00840bc817b023a01cc27d807d010230541dc834901ce2dda045c54b011502060bc817b023a00840398083010206a2041c05d16ed0206015817f02f2048a03ec02102f205ec08e8073165605bc18d832502fa04dc5a381c911da229c4ff89e9098a135c17182bd00fa30540a7860704e212ac5bb86d10d9e0204041868f20d21ac40728132829f0c6c31b8c290c1a281203ec37d00fa06a209bc549025f008c0138b7706923052094c50d0bf614c2092c1b71811039e0118fc50a6502f61e1837c811f09f42408a8c810b0c8418d823a80e7039c039802102f205ec08e831b029a0e9c30e853d010a02f44c2408582f205ec08e802100e6039c0a6831b074e14f4042817f064a0c4c15e8125098a023c42a812903d6016c2ef8031006607244a8412982f20c6c1928961034a2d8a047cc15011e307a05ec325183e15d460d831b0c7213fc2b98179017a0d8429889af0b622eb460481c5181a089c0db8940817b305405e8c10824b307c60a81791346023e2aa8553011d039e0bc817b023a008461480e700e6150c18d8325024a18340e2894a824b05e407380730a860c6c19281c51285039e0bc817b023a0084614831b0c6e049203ec1cf02fe05e41de807c80e700840bc817b023a0c6c03986371852039c092c9a11306183c4d640e782f201cc010817b023a30a407389eb12f9039e0bc860d0c16268a039c0e7004205e40bd811d02fe0c6c27d8325029a0e9c2c2853d12fe263c1ed807312be01dc0d2802303922532039cc1502fe05ec039837d0736014c2f340e78042) (ReplayFast.packedGroup 6 0x1b9401d86888dcb1b7c290803b1c351b7e14e821f032206b2363c00b1a75077e0ef8ffc8d63096c6f8403b801a00ea2edc5db06a100ee85380090076358c0d98ec28d0307747fe4267835e1832118c2931f1900ee0068267046209a401d4377835e1ac201dc03b013e0ddc6ea423180120ddc1188f028bb70ef481a403b801a00ec1bb8f048b7741e46764377801a099c1bb80a108e600242dd90a71d1d16ee0d98d5086ef099c2398377214e00ec2f2868086ef099c004803b06ee06cc6ab903d0b7603542ed465d87424292133c00d214e099c32e8f0284cf002432e82668d8b0034782465d8a421972356c3cf01711976006865d0d5a3a5c28686df1d251ab601d80a11e5a143436f8f288cbb19740508e8f0d5306cc0048d508cbb00ec78f81b3001235e22ddc09d014237e40d98d2c8a4b39e404e8dc68a3f0c440e2429b89660e5a058c0b101aa086a01dc03b21120a6a154c51f069d06ce27f869e807706cc01d829b073e372404e82a91cf500ee01d86df0535116e0068ebe873b00246b2429b83661bac0d9800904cf0034118c4ff18b60e746b941a9801a3a2a096c0091ae502f60048d8c807706cc01d839f017a0274154909d0d8902f601d81b3213a1b1a01dc12d013a06cc0d486eb036613fc19682e504620a6c13383d500122e145c480bd1aca00ec6c6429b89fe3224004839d1b1d08c6753826707aa00246a941a989fe14347a08c8300120e746c5412d83661bb4292845b0b7604b435a865d1b962f0c5e381b7030a06240d581a9001a07cc139823105361ab2096c32d09fe0b941ea86f100121b946988d2516da2dc401dc1b7075a1aa401d90a3025a062400681db03a609cc35646f18012348a22dc6ed09fe10bc5e8845b1bf9149607986b50d8e149413346ed89fe1664286865d179a116e004839d08b51bae0068f02817b02f467146e5817a3362292c3d5001234a20d9c1b3211206cc1cf82a90a4a17f404e82708a4b06cc29286df873e16da292c1b3213a00340d986e50a4a0e7c36f46e58366427400681b3013a3774292c50d0a4a0d2a36fc2a91d25116e699850d1a5d06ce0d9842f08b506e600681b88db3119c27146d58bda117c58546a38012358a34fc153073919ae04e8d5c8bbf00246bf41b38366074621881d10bbd17f60068e7884e300346e341b384e206cc2afc521053a2bdc7614251801a3b0a0dcc0091aed06ce138832d09fe1484172855f053a183410f821d1eda06cc0dc8251049230b4618869e8abf3b2414e8af68a270e6c7de4409801a3b2a172c00107a609e41ca84fb0b7e0eea138c27105ca1022228ce7d013a372a204c409013a00347474409801a3762172c32d0a2a144c202850100020b9420484511d0615d42af8497081e115c22f834f1d0e147e1a9851f0bd617822afc57509fe0e641de83d50abe353a204c4ff000202745d982791b9e102424b840f08ae117c2cb8dd10bfa02e2204c57509fe0e641de83d50abe3492172c50105ca10242ba800d0cd6125c207845708be0d3c1a9851f0bd6178474c4409880a145422884ff0b6e0e6c20480090d45114627f800107a609e427d83a30ae50b961968405013a114433586d506360c840a9823900120b9236ac497081e115c1a7859706d202e2335c4ff00020e5c1cd85b7836e16da138c4ff0cd61b542868271184600241ce8d5c84e3143427f8001013a2f441388009073a098a36ac4ff0daa306c004839d1ab11b5627f809d179a00241ce8d2e88a31054228439d88120f541ce46d39e7e027c6f34583896e188a15ac583056a085c10a801c850b0a1430246d19d4602847a446cf9c8a028470446cd9c8a027c6d746c98142027c6e146c79bd614346f746c59d4e143475146b59d3e02746f346b398da193a358c39b20f11abe0508e508d57394404f8db08d4b36b404e8e068d4734c404e8d5a8d1f35fc2888d748d1b1a3404f809d1d211a366ed80a11b811a2e31c861a8d1338140508e228d0f3d6c0508eb28d0b3b8c0508e7c8cd719ac04e865c8d0739940508e108d031a0404f809d1d611a066fc80a11b8919f66db809d1c2119de6d9809d1c1919d66d5809f1c4519c6050809d1b9919be6e5809f1dc519ae75a850d1d6519766fe850d1bf5196677885111dbd194e6f4809d1d41193e70f86498a2238a2322c4a705422f4a321c019126e007a31ec22719e118c60df8c188c5f1c240cd869b0dd5044e1cb8625022518b611381868bfb14042fe85e08c53125c35985a88c3b18746fb850f1c05187628685111be51846000824c8c1b0a740d54349885e0d22133c42f04cd182e10681c48c07420400d45b78b6e0cca2f7c227052d179e69585e5836e31aa1c5c22b0715177e2188334829f053c00e45db846610d405845d9846642b22dcc209016d16de507854c874713fc1d181ec8b6b3e2403c85b385f605a2133c00109fe099a2d8c317038916ae07884930039168e23490c6817b02f485784368b3b04e4063457389720e622a5c23b05aa031a2a4c48308a914de165823a8a67027c01f452f812e0152294c29d01be087a292c36b2109148e6c4842f1b1d148614e8c6e89f30dcc00e44eb821e130a274c3b500ad13961d880b8893b140424e40e589ca039446880f912cd039607d80e489cb23e453080f712c5138e1b4834e89870b3c0a1449d88c6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a22b9c1dd0ec50a6e29e829a8a5333dc04e8cec8103095c0404525835e1bba291c429043a171430944619bd60274751441d85020982154c01f0036084c0d142a7896e00820f7c29f094607ba0d5c14b01fd04b62948acc82270c4c18d82af054d036e2528f26817b04b408980bd0076001415480db01ce10746828461036e06ac00682a31e1d11862928e2e85cb1bfc0068e66855304b485381a98dd6390a06dc1130552036a089c113014204b420281a90d9d044e089812d0d8a1b3a0e8c2570c4904b605e85e501b5044e0e880db8226036c04f8001025a101436680091a520f541a6835106a6106c365412d8226036c202852281b7044c2db85730b8e1a7c002803b0a16044c23082e5025a184400580da825b1a7c09645c785ca118484c81130dd515ce17284612132044c05e803b01e6001400086eb0ae6171a21dc3d50875171e68180090a7a06dc7d98f0f1ae60f5421d8acc85cb118484c81131c5e390c05e81130bf60cb417285c68bf714ec2e3ce470a4b06dc7d94523a14e1b4a06dc0db0a4616346c8449b85462f3a06dc4a705462b3406d80fe88c3044c3ab86fa88a334a404e8d5282271d6c08980bd0a421a321a4c3d506a1098e0058d4c822719ac089800d017a044c8538677036e3ecc322424d819a2ea2089c5fb017a044c85385250692098c3084113817a06dc002803b0bf6142c12680010b1a1a9412b845f0436088485386fd1dc22c2c24d84290bd6103c2e3849702250936335824c866300246c0424d8de61184853824d08a21a7c00483308b23360c0048e3e88c302f429080bd000a00ec285858b0b22429c2308611000a00ec285858b085e098e34f826300121a02230c49b05fe1182379c6f30eb702f42908757a14e1d5c05e81b71f6600343224757801a19da379c5fb0cd7148405e45fb817a429c292853d06723a6c04e8de48a4b376404e8e8e84c710bc3358262825317ec0948535042a0962228ce17013a36f220fcded013a3a92198cd35013a357a11ac5eb212502f611a8ebf1c36149414e80bd06623b3205ec2351d7e149414e8e1b007602f420f80f3000a17243438ecf008a129c37984510a162b3422b835107aa0e3c0b3901f1ac5149611a80bd03a21492396c53d07311c2e6be8707801238e237dcdd5013a3a2a228cecd0b163b2a20fc6fb083e429c22846fb817a426411a8ec28c8b000435086448de710bc20c46cba1b60e4a350c3d30a760944189832502a607942b846878a7a3f4a2b9c3d30a7609441a8850b0ae613dc87446459b720274709463f8016350a315c01100a5126e75c809d1c01118675a809d1bf9093675b809d1bfd08d620f849b001a093411a86f0849b00047138bdf04a108d620f800d1c3a02f424d824d1c5a129c32282a108320a5c81c8acd03de1854309842b04da18fc315823508c21b2c350424d80760014000853d0a161634714842f0499126e20f80bd001a126c710466f9b9e0274741453f8bf6178224dc39f09361294378445b9cf602746e4441f83a202f620f80bd1c45107e37c80bd817a19d405e80a1013e36fc20f80bd000a00ec073809f1b92374c3838dc6883f429c33780bd814200ec22d80bd083a3a0c01d80bd083e107600283d30a7610741a8441f817a116c76c841f000a00ec0738efb1dfa0a847cc8ec8817b028429f8e7b0a7e02f43444685a11a386205ec45b0a7e02f43438685014200143798257212e3a14170908d1d111a1e0508e82817b02f429f80a11d011a1605e8469218e176c343441d883a142a2adc29f1d35116e22d80bd0ab63b5c34283d521a51a161ce8e1c8ab7001401d845b01ce107c2ad445b8a7e028473d853f0d0a0e7c050803b0d12116c3798257212e086c74282210cfe0ccc2c7842906a61bec2e1834f1d1217ac22b85d288b711a422d470784a640e229fd0a70a7e1b7c76145b78d8a1b3205ec5b7017a1be433a47059b7200346ef45b7813e02f41388674817b16dc05e86f90d111c0e0058d888dff35e40048e348df3003476246f5801a396a2dbc0bd055303cc05280a284f3003479b42518a7609e205ec251055216dc05e853b1db102f601d80050a1610741a883d307aa02f472345b78a7e0946128841f000a00ec2db441f800a00ec2c984690a160d3c1a88353071e42fc20f425184a2429c342445ba1020d3a128c25108b6429c710445b86ea116a128c2a9007600142c984690a161bd41288e5d0a72398c2f482452071094612886f5873e1bd2312ce1704a63a622e2c6250b89116e0068ecc85530aa422d8e1c8a7f429c76942a98aea0aa401d80050a7e16de073855b8ab61be434485b70dfb095c84646f9853a0cc47cc8e1a81cf14f4073455b8de61b7c766453f8aea0aa4002803b0ab6142c2a886f90df614fa2e2c2210b891bee032868506ea388237cd0a71dd5156e2ca841d0b1e0d3c1a88353077a0ccc19a855b073e10d47af863b1ec10aa62c9846905511bd605280f31fae11a405146f39de6028474345b79d12028477a403b8b6e00ec8538e43036634fc376c00b1c5d1b960058e328b6f1bcc01d86e50dda16dc33e850d057a1a0670a809d1b7516de379803b0dca1bb427f8001065a16dc1cd839f0cee06cc1728395077a1bd404e8d210d0236e237acd390d02384a379c03b0dca1bb4378cdab013a3812376c5e503a2) (ReplayFast.packedGroup 6 0x66c0ec8fc711d101ae0b88173007a010c02485ad02ee20ec0498011119602cc471809100d6236c08088e880d705cc0b8874502ee20ec0358007024a043209fc5c904c9049628a9002821b1ae427784ed017a0d6a080c03d02e605c4467804900b613bc18184e70ab209942e48fc70e221b0c1e240b382e605c446784ef09da0c24183851b0166066c0ec810081671a5c37187090aaa23a2024c043007a05cc0bb81710166012441d85ad002219dc46588e30a36043446d814d0396083c46788cd024a1a5c371870903ba06ec59c412586120c1c0cd819d03ae06d459c410d82e205cc474851b09de13b41848553020315f408086e8821708242b740b3a12a010c01e817302ee05c441d85ad0022025c04a88cb0166145428d900311c502ce0b9803d02e2010c0bb883b0022232c04a85ad016605cc0b888cb09de13b4184830703361a64080c6bd06b102ce091818d119d01260598043807a05d40b9817110fe0be40b6817302ea00f40bb882b00862204046875e808705cc0ba803d02ee20ac04681c6807b010c17c8049007a010c034c2f904bd00f60858101007a010c18f82810c8601a4081902080d30064036806902ea04260718109000d042e02182f9007a0b6412f831f0385040602180b385f20e3201ec04305f20e3402182f902ea05dc01e808d00461c5c0038049820205a201ec04305f205bc0598095007a02dc09e8164807b010c059883d007a01240ba883f0202038c003900902131ccc0d2873481c71ce400340b380860be40ba816f02ee210c00c882f024a20c40d2875b1065010e0ba80b302e205dc41680e3009622640248891011a010c09c813d0e6205bc0849015113a225c0d281eb1126226c0e0849306f209fc5e18c7b112a089c62140e382e205d405980e31fda1d7c44840e382ee05c40ba80b3105a083c10488911126069444b804302e205d40598731202902ce14180b30622097a059c043027e043409c813b10fa06f40b782830926004c06080ef016605c405d884d0216213c1fd80e2821b04fc021813902190a9610681c2821b05dc0b881c70ebe2122085c171021600b4152884b02820432249c2f70b710a961a083fb03f906f60098011018204e427784ed06120c1c0b88757005a00a433b8939128a25244a6851b037a0d6c35f86bd0d361ba40cd8fb30e1106f6196832f128e05061fd83b6821b1ed419787da821304340848006827f1a4414180f109260d3a021c17702e2010c0de813f0b561d5c0a0808d054a21220a0c1bd027e16ac0a0875782e202cc423885b05b2012443e45ab827e010c0ba817702e220b4448804901223fb209fc1bd008605d40bb81710b560b543578731105a02347cb813e8d5f0b5435745ab837a010c0ba817702e21d5c046882d00ee216c14180b30dce16aa3abc7570506051442ec30d04bd216e0bb81710e36001a427c17100260d04425884f10ae0cbc3b6800690af1dc4003484f8ed6001a3abc17102ea1d5c44b81a5112622543738857111d21364b981a512a9212e5aa81b518751f6e4bc81a512b51ed64ab81a512e906f60de804300461d7e0db81bb169506f6021802302ee05c40de884905b205120dec043004602447f6804300d605d40b8889100260d32021c17110b6010c0de8013109603043af803d0f6a25144a487db0682251c1978b8b00122faa3edc3fb108a0c6404d47b58f6a06d43ed475f82e2010c42d81bd109602cc4238011017e0a0c00387650ebe04d40c080bb180e30d414e88389097216c1c6830d0285211e3b0800690731da400341bd82ee05c40de8757109d06f6021817702e2212442d81a510960494423801d092606f405f88391099010e42d82d910ba0514021817702e21c6c0a180b3000d216e0ba817702e220b442d885d85b201240a2485b82ee05c40ba882d11221d5c44b81a511260bdc42cc20903c9215e0c08c07053a30d242ac2cf0555214e0248a2883d705d40b881eb034a224a422c04b028907ae0bb817102ea20b410481cb009622640ba817105ee07ac2b28545113d210e00c82810dfd20fe17c8164907b0be40818164907306043da47db967200245a047cb865e1bca3dacbdd00122df233bc4010ced1d7602583ba8dff0b6405b820d0dfd1d6e0818757859e3f3237fc20f00311bee6ab8d970952368a379c6f30df612942538f548df73d5c2548f528de73abc75584a31d511bae3758e891cfe128c73e46eb9dda12a42538ee28da73ce474a84a91e41036e06d8f2f1d2212a478f40db81b6129c2518e8e81b7036c74d46cf870612ea365ce95029638e2332c6651e263c642198dd68ccb1b2c3328dda8d9710d42188f2c8d8b09cc83e46af817e050a34ec69d0e2919de10b809a8cd70bdc10580b68c8b120c1ef46118c220d12312c3f10c270fd400d4543901215dc2a188048c230c741a345fb85660d122e3c543101117160eb81dd1e5516de3d887870a861ed22dac581077504a628681288ae71abc70543718a7a0dc214dc02d0535157e144823a8a4709943d04251811a008c1ec85b4825b04b484c855e825b04b4006852106ea3b32096c521001a04b427f869f0d4504b6006852104a21a1c2918009025a360a291c34908ae2b347674419894e0a84291841884a303cc28380030d3e059c0068c2f1ac609440a581e90ae63b22094d0d306d6)) (q (ReplayFast.packedGroup 6 0x56601085fa817f008405f4153804219aa09fc0210c89049e01083de824b0084159411780421bfa089c0210d59040601085c081fb00841b840cf80421392066c02109a502e6010831c816f0084166401580420052042c021030501ae010815880bb008408b404f804202e2011c0b700430d64011802109f607041dd4023824a0086010802302fe05ec0be85f300b2013c5ab80cf019a017401a8039105d01760bf817b02fa033444080371055013e010817f02f601640358b568043008c004802100ba0a6c027815316ed013e010805d00460214015804f172a04b45c34085804201740d3808502a62e52042c05d004604b40b5406b80d60212066c17b02fa221c0bf817d114e00cc41a406b82fe05e40bd806b11b200cc428406b82fe05e40bd8039006e20ea02ec06b02fe05ec2f98059004605f45ad8c45036a0214067805c80d705fc0bd85f300b2008c0068b51074206ec035405d80ba20ba042c17f02f205ec4a388cd006a2122039c497204501ae011817902fa15ea02ec17b02fa220401a88a6804313dc190831b06260ab40808113027e08f422a802100ba01ac0bd817d019a01cc6118bd1024e242c44280ab11f101ce066807303922eb2039c17b01fa2f5c0938435121501ae0bd8c9d18222efc11580cd024e23e202ec021022605fc0bd805d16ae06bc608405d8042059408084f7027e115418d8321047a044c18982ad00d6017401585bf031a2d92035c17f02f62eb459f8bd70a4a016202ec165038206aa010c10109ee04fc22a831b064208f4089805d037a0c4c156802102f205ec08c8085054e01ac0398b3f16ca2d5c0c6c26716d104fe02e8101027d05360da860c827f0c8418d81ea81fb008c010849702fa1bbc07e80ff019e00e4459411380ba0c6c18982ad004631dc089819b02c9044e0108497010a0ac463e902316a50176080831b06260ab40108321029a044c04f80a10836105c11e813f031a32246478b53181a2eec21a82a300ba2a7a0c6c02302f205f4066818d07822f441148bb2831b008424b802302f205f406683c10456308c5408b64827f0c6c1908113013e08f418982ad0042106c050802302f205f463b8c9d177e033411583c082270c6c18982ad09ee0c84089844f027e027411e80bd193a328c64a8bbf053e10cc0c64267853e072621a818d84562972080c101037a0634000817f02f20c9418981c900ee01e41eb81e68393008c05e8009171904fe05e8c7682030c6c18982ad0042008c0bc817b020204fc08c8085054e01ac0d5830700e717cc011807300122e92039c17f02f60a7c0e48b8d17220e844f4807310d1072600480228357008c0048b3a827f0c6c18982ad02ca04fc0e480cd035607045a341af84ce01620d5c1ab03822da20d5c02102fe05ec37781af00b206b40e78497004605fc0bc81ab167600ac03b41c982ca07045a9413f82ca0c6c18982ad004604fc0cdc00902d7054c5c3413f819a04fc0b58c10827f03340cd8ca30a4a04fa0cdc0cd02d700c418d832503920eb40dd89e8827f008c0bc817d0376087c4a180d1114904060508101007631dc608852118790406000819b06360c4c1568021083600142c7850b071e0d42066c29d053e30a202ec17f02f621ac01a890a804704041cd805d029a2d0c181802317fa04041cd805d08b22fd42888347085203340a68b4306360c4c051840d092e0084156829b074a2fc2066c05d02020e6c0118bfd017a11345f6405d80ba2fc4080839b02fe05ec2f98059074a2d0a02ec30903822d0c080839b00462ff4190831b06262f9c09f80cd088201740b58ba917b60abc5ef8239024e089c1c6413f97ce008c5fe830903822d0c080817f02f60c6c189808517b604fc155829d0e4a00d43a7430983822d0c0808303875a2fb2126c1d70f0d0176050805c82030d640808bec8383009c2df40cd813e0702042c17902f600b4181811a8047008c2cc808480bb05e40bd835a80470d642cc84f702f605f40668ba9049a166427b835908aa0c540118b7302f201741848bde80470d645f6824d066e0d645f683ad00450336066844f013e0d82126c35917da05ec0be8429086a0932011cb43004616fa1c6c17b004223e42568be70542300a1adc4af005a046a1acc17d02fe0ea218ac17f02f605f44328841014e20da0aec82902b90c261198964860f00245c34303895e12cc0de42b1892e05fc0bc817b06360c4c0128119055a12cc2f98c7d1f0601620b7c1b50ddd013e18d8313095a0084155804f02dd0a9e014816e83d708ec1b0404f86360c4c02741c182f605f422180c6827f04fc08941bd822605e40bd831b06260634156802d023104fe52d853d027d06761e181dd0ac1066e0b2816f0319059618d831302c9063618d8313055a12d4010413f86360c4c09f416f82f205ec18d8313014209ec18a4165856212ec010414d82fe05ec0008052827f0aac153412589f60ed2086c14b12a504060bf817d0c0502fe22480b881671224247842281230a8c14f8e7a80d7009401384ba80d30c3c186823880930a2405f80f08087030400b403d80860a0c0348043007a0bdc1c6403d82e600f40b8804302ee20ec00888cb0092024c04885ad0166238c092813f00d61c3c0b88173007a010c2d681771076004446588cf09de13b418483070606139c1ac86bf0d36) (ReplayFast.packedGroup 6 0x1c64284872f0679040e31e87470912013c19b81030e12059a081c63d0e8e0cdc2448115015200740a8828f0a12001428185070206032c2d78493033e021431184b10a16113a1d7c483075d1d1e19b801a875f1044083844f075e0d0a3a2c3f307f20e52126ccef036a372208fc411023d07de0fb82030e3d02b60e38ce50d6e093468940a7815a029c3a5408b8a82022a397c5090a0e059c17a8c608e4f1214192471b85f6079a38cc63d05f2097c38bc2830e230a040664709879e0d3237fc7d30f4215643f046ef8a12140c01f82390c6616f221fc43f0685069e2cf81a68dd301bc00d46e385ba18e2053c0ad014e1cda1c7c6650fd21e540d287aa815b02b41c7873e822b1424283861b022a186236dc31903cd1b0e2848507016e083430d82db0045147e186851e8d6f06dc68340358d8600d43c841038a12141c08281030c45191603a81e88b971e743cb85550f0d147628e8645103514762e5881d0b9a1f5a28dc2fb0d6d146628c881f0a361ff228cc5190a3a1fea01ac6c3006a1d1a361c6db00661b0a36dc719006e1d4a184c1b706111b0e3938035806a00e438e454787ee0fec00e45438a8615062a385408117022c39346bf8416079a2a0c7970a821e6a35ec037039108f616c823c8d730f44001850700f610042b646b7840e079a34cc6991a791ab6356876300c61c6a356c06700c21c7a295c28f0a5616aa34ec40107fa007234dce3d03ae352a34cc1d91a8d082600181e703d2082403c46978ec6034c39a469183ae077479846618d2219846b9469183ae0774784466b8006024c03b466183b23632326ce0704aa385a2e5c5cb0b9e1f82322c8270ba21f72321c2870a6d190620085688c7b0cdc1a7462f9d32003470b462b84ca1f32308c3c9079607a2302c2f104bd043e08788548a8f15142a388208c070fd400e42c5858a432c2ac855710450c762bf831c89cb33941d68d94863b13940f681e501f30f4402740f5863a03e407a8774811720243c8808b0ea51806179861a8be717cc6bc426185e209822ffc6510bf7138426945f39aa235cc69e812d1ae917060dd8cde8b7f15ec115822919d516e6148834e8b67077487544d18a3618ba267c1391fe1133603c85b300f510d621a8dbb1caa10c47334435885e36d421a8e50899738a470e822b1b5510be219842f1b610bae2e882ea8993133426784c909962472267c4cd1232134456e44cd898e133426789228b5b089c1198e4881530b5c32040a7814e02a43e045ab842a068a2cbc3c11b5d161e19784c70239134e1f284c709a515f60068f1085d70bac326457b9a1218f468e43918a7a0e4223dc3c721b1047623d811c8aef0fc41ff80788ac30f2c1ca450b8a160d322a9c463009d152e2ca8fc88a7308140e2438786820e1c1a6452d88d204ce2118597020103de07b8132811707ec268808a845b0fbc027417f8a1e431c11690d3090605fc0274137826e4362292c22b176d112e186831903c908de2c685ff089608da28bc0070a0610541a2450b86860d141f780be89f7152c064412182360bd409044f786320c7c11d44ef88d23982276c489018d139e0498078858f12b4212408b858e00cc04544e58a7215aa13bc59f04ed07867e3869d03c1122e1e0848b1b59128625089710111138e2c7844520bd0cae10a852d0655134e23b832f1fcd05ce0b984c50db5042e10b810a84ef09dc2fc44938b5e181223cc5af0c010fb635b822d077503a6068826f01d10dc623c8370847f08fc35c866081130fb404444918912013a21fc3ef1ff50a4624883f1009d0a3e1478291087e0064027448b84ae3fca22acf3504523c22162c7a9101e15544084109800a000c08442b985720b143f9401980320ffc00f444d9ac63e546bf44498a0e15fc2b4443f851e0a44248801e882f1fdc1ff872887bf1f643e282190fd90f163be81810f0d0f0612982551b79035e06b87d701a21dca06bc0d301ae1d9a1c7c0ab014e1d521c6c21509120a34027857f03450dc62cf82770be906360028003008a0bcc0c6436d84a61e821adc509000a0d6a1b4c509000a10fc2114361840e07921adc48b090a108a1acc34d068f0f34027433786d20c961b3804e815b02b4055872e85630ac43c44321904a205c2cf87c8863b001400187ed01ee20e218dc50307ee0fe429840ef800a03bc06343158f061e1428b878086271fd42ac87a2861306ec675409181223b7414e8e88860f0a7414f8e88860706dc3c442cd80163612159c1bf074a15da157c4a9055d0ac63ca80ad0e8d0abe15187ec854f000c315426785b6084610881c4847b014c0e341eb840a079a0e4c1b719fe0e7c68041c18fe6151c3f241bd8fe61fc42cd87e8835f1d54197875283571e5401c8802806b00cc01a8790834f36ec6f082531bdd066e28480050a0610543ca84e3090e121424484670f320d34399826503361e2c066801b0426068c187828702da03b43c485c30ec2167c05580d11b75066e1e7804f0a0610542b1879507b2141c34f805d090e1224233878f0f321ccc132878b019a006c121821300de0edc2c387610f221e5c068832f0a2e394a044c2030111063608d82cf0559060e16e814282ff0fbc1b6834282fb0d0c1f7815882f712ec2134179827e0e5c02580c682d714f434f40218042108a0b2c3f107fa07b2010c0210c21))) (q (q (ReplayFast.packedGroup 6 0x1ee43a680390b7d0c263ca87c10faa086412643038006015c18487948563084c00d41838c7a060c242805d0026025c08180030a0e013c1fb857707fa15b422586390a821e442e3880484f7168419042178f0e0b043cf41cb8ad60fcc2b841838306007a0d7c5090a0e1a2a0c1c0130c7a12241ac410f8a12178a03bc2dd021d004e31e80130e2e004c09a80130a12141c03b802305e21a2a08fc11f075e0492046c4e102c101de42e8013812e18f4002800300260174046807700aa015c1fa804f090612240d783db0536060c06484fb050e007a0c1c14303060c3408741af8c7a004c04b8003011a01dc02a83f5009e122402e8242811f1e543d587710faa1cfc40a8819058207c417485cd0caa023a0d5c7650f721f0439b80d1086903be03881e880ef03bc03b84f7042d01de31e80970026023403b80ef0356017428183430206142400280030a0e03140658489089e104413d862305e61b6c15541ab839600d402e8503068600fc0d58549014e122402781af0c221ef40e482b0835f16fc2bd823319f906ae01f803519de33ac2df830281df01dc31e801300ba023404b81030636013c2418487091203bc00d803f0e5e029c1e2850306860f8c2c281af035611bc19780390f1d11be01f87bd0fa2069c40341af835e1d421f1c7870e9200e43d343c58b760034674431b87ea0fcc3358035015a021c18ac787047f1ec4076c5450f4d021e0ee81d919c101de18a85090a0e0f140cf80870c7a0c54009805d0a06001404b808d01da0fd400d828d07e611bc1a18103008608fc1fa800300ee0f8c056831b098606fc28cc1d71d91130e3b0805f0e390c6e056831b09ca06d43c843e387ea000c03b866107e6172c0ee860b06360f1c11487210d7a1ef21e2c3150c7a004c02e8503000a03b41fa801b051a068c188831906db18e408743458f0e1c7c01b87a681db01740278483090e122400d82130a32068c18b828701da051a18ac63d0026017400e80cd07ea124210bc5090a0e021e04381e6811b18f4009805d0a060fbc0ac83bb011a18f400983ef009e122402e804b003504561c183b4811b18f4009805d07de140c0ac83bb012e000c028808d0a120c9c1c18566820f122406640138206142428380130412021e18686390c01004e04b8103000601fc00980f3022a041c10b87870ec61ea43d0871f05d2137c1f181fb02be1a4c3318087036a0c6a10bc1150026040c04b82170526000c03f836d05ad085e001807f05ae0c5410b800502320f14261846f02121a641a280d1034a1d82261c7bb034a1e22237c2d50abd11360ec8d94878b1e2c0d287cc86db085c1a2c00300fe3e54330431b9ac6359416b836d1a750c563308229042d0b5e33d8d6e842f0c6c6d2411582060eac083c63d002f16c41a640138206005c00983ab0802085a009c003020601fc04b81150026000c081807f012e041c16b83150f0e1d8c3d487a109be0ba40b882bb053a35446a78b7902be091c0d890ce862b0a740ec8d5085af1e8c0ec844c822b359433081b70f0d005e00b8003020601fc1628114802f005c31c80130a1219a200bc0130a12141c00b82d70c350b6e0278489003d005e18b863d0026040c1d585b1041e025c28485030a0e0b6c18a8487009e186c1628623075e0b7400b4315862e0c64281853103460c5434887a3078a086476b40138206025c31e8013068a0b14001807f08de015c33b83ab006a338c6738cdf08e63372237c00500060b3c26182ab028a0c3c02a85370802013c241846e868b004c2d7863d0a061ab40278483090a0d141da46ad87f20b122d7c63d0a120014001850701fa0e5419e82c507f2013a08acd5b022a363219ec4870679004e009834c85b71e7c3df80670ec9041e08a8d5a802f001406580170d59004e04b810300260c6416785af05b5004e31e8103012e0aac18783110a6e1aec00985af0c7a000c2848507072a041c31c86188027000c04b8005019603240a285af0026015235dc485028601ac16d46ad814e1c1216dc00300fe015c49b83ab006a339204bc63d05b6025c2d8c48507fe013a28fc25504ae38e2107c7670fa6019c3d0409785b6083c28f80970b620aa204bc1c705b6025c29ac4910c79147e0e382db0a0618f404b804f090e14d40d0851f0d8516166eb81d91be90b6e31e82db090a122400d45198b0a14c218ac519062919ee0ec8d628c17000c0e781dd00ee0c6e0ec8d7e847f1d8c3d8871f0f6e1e943d387ab09c2195c23b823e85b70c6c16d860b009e0d9c00e40f981f201e2323c12b0c8e1de42e687668637013c28f867b0b5e0c6c14786c300390c6e18d801d041a1aea33dc1c70a3e000c029810f8a12141c30c810f0c3516be05c863c89d30fbc258c467009d0ede0ac83b687571ab43b7872900be1ea2133c7690e4a017c3d141159b4a11cc6b7410382060454133804f04ef0ffc1a64267822a16bc38c863d0a12121c13384b1067904c633d90651f861bdc098874b0eb209dc3aa433d8bc630fa133c33d02cd045619e81670c7a040c19e83f50e5e017428181590b5e000c28384b3020a0f6c08a83ab0ad6099c274472f809e122404d8213019916be19e85070a120bd4311433d820601bc31e833d092712141a64217842e161219ec1030126013a081c63d066e1d1c244804f0e12040c31e87470912) (ReplayFast.packedGroup 6 0x77478b4115a1660d8c09b8158820f0bb40f0410383a2193207ec35f0a2d03de1fc83ec80a310a402840ed86c6142a066c4c501ed0236177808c818b162c29f40ad8b2a0b1a042c48d08f101c60e3820d19e900e612b8f1a8027140c284863d002600e424184870912170c0668071010a004c31e8039090e140c2428489046e025e281801b055203bc2b2853080e3021400985090c7a00e42438503090616f431985c3012e12142798159091211b400280030a0e01c43c387b30e6a1e9413e80ad0f4e0ed41dd83830062031411c80a502f21c7c1f581fb166502b631e80390912120c24385030a12004c2e180ad019b1bbc062c287019902b631e8039090601c43d584c7090a1e9419784890e6a121c3d9827d00261664052811c80e3021400985090c7a00e42438503090616f43198103091201c42e18097090a13cc0ac846d0b32001430380ad050e08e405281a700360aa410985150a620964011855105be1d7406380c505e203b43c8876d100e202c3f281f10256195408340ed81da1ffc41380fd103103b632880ed0ed61e3c3fe87e3025607c4083c27d05763f92076c0ed0ef21dc407ec27d0b0d03b632884e10256134c38788151fd609f42fc40c780e21cc439d873f118e1d0c2fd873c818b02ec075867920ca3f8c37b86470bf2209a05dc26f04fa1f72056c63d020e00e2043c0091c5d021631e8493007300e431e808500ba180c0274085815a021c0428039012e040c02785470006139c0f48314810f02b404280970206140c0018507009e10041fe83f900f20d0c1ca81e9010d02b601c804f0a0e1a742b44095836e1702043c00300aa1e1c3d386bd0e3d021601c8507039e02b4042856d0d3a013a042c04f0006040c0e780ad00fe021401c80970a8e000c28383950a5e140c04a8086815b00e402780bb0c7902160e78039020618f4042804f015a02ee02e8602815b141c2b684010755021605680970206013c0db87610986019c1fa879280bf31bc16b4039810a073c01c81030c7a115c00280030a0e013c335805f01fa049c24b80bb018a07642078d78818b103c6cf40bb800a000c07e863d08ae103c2e240ad83ba146202fc103010a073c027866b012e00e431e85030006017c02e83f507de01541a18087098607740dd86b6810f073c16b80ad010e06fc3c883a5075a364a02fc05f020602140e7804f0cd6025c01c863d00060d341a985b107ee0eac02a82d7015a021c2ab8793082e00dc40040ad9b320acc056405f820602140278097007218f402f80c501760cac2ae40bb839e19ac28180030eee1e5c40280bb00ba0fd41a180550d7a1caa05dc80f00ce02ea062c1cf0cd60c9c1fc83fb0f2e0eac05dc1b705ad017e04b804f010a00e4081863d00be08b4062405f839e19ac28180030a0e0e5402e83f507e60d0c02a87770f2e1cac402805f006e021c2724085812e000c28380850176013c06387450f61031e3c380c70f5208b407640c7809e000c28383bd018a0e5205dc097010a1e1c01c8103009e02ec1fd8401047d02ee33580bb064e03161fb834c81771c7c3c38503000601543d386bd012b0dbc1a140858072040c00181e9009e15dc38440398c7a00e402e83588073040c02785070ad215c400180f9089240242d54013830600e40098103018901de3c4873301561e52038c17102ea1cc201cc039014a00fc31e84830912029c03b8071061e0db2038c5090c7a040c2418039014a00fc24480a700ee050c7c38071067a051c24284870026140c154801b012a14c401180850aca0bf2038c07103061424283828104c20c7430d40718072029401f863d090612240538077090e060c2848507021e04d414080bb0d1500e601c80770306004c0818071018b03140d74077861a01da038c6390c7a122424180390306142400285070c32186c27586430191014613d83210b361f1a01cc11f0306045417980390502097a01cc1150c7a040c04b80130306047c02880c7018a121428184f302b2072c179885900e2121c2418509000a000c19e80fd0486050401c8302822b004c283857107b2045201cc5090bc600e208ac507002615c431e8103012e060c08f80c7018a121428184f302b2072c15885090006026c02b81ed061a18e408a41ed812e000c0c1863d0206004c08f80c5090a031c15884f30a0605640e5809b00ae141c2b585710a1207b401182d1022b045430c41ed8342400a0e5c485003503160018507009e03e406281ca81f30f4432080f8818f047c0c18013020618f400185070912004407c838d0ad60316179836080a3060c08f8643000a03140018097030600440288013000a18f40d380c70a0609342088125071a113c0b2843f03d9093628485071edd031e00280c701960a2429b41a7890613b208fc63d000a06bc244811f0906031a08fc63d035e121c28385090c46186c0028003020604640c180970a06047c18d831d034e0ebc12684b6875f18f42848005000603f41c1833c863b10741868638863718f42428489090e13cc0c18013012e000c2838465021e1b9c25b857107ae0e0c02b83098e5e006a0d7c1830026013c0d7830d06320c5c18e81a2849b00142818509004213cc2438465076a069e132803f0006015c01c83090fd100e6001805704ca00fc23780390f161e640d387888073099401f824d0916)) (q (ReplayFast.packedGroup 6 0x972095c4810cb5047e78e84a31e2504562548bd281db004c0fc40af8a06406a026c3fb009d00ee0768114807300041d98b04800300e4287804d015e3894057804d1c3a047c02680af0d1200ec000411f80020294057804d007214442658001009a047c057804d0c9200e208fc21d052610cc84f81410b5204ac3138efe807700ec3594001815e013400086750de2047c71386a108ba388208fc0af0072013433a86f10a1e389422e8e1b1c4206cc08f83bd03be34ea057c04d015e05cc76981b3073905ce057804d02e6116c6e4809f08ba3b520b9c039009a14440578edb02e639ec05080b11da905ce052803901e6028c0ad836321660d34209822d0681056e1af84be82af0ef47db41418a0208ac219909705c641d2057c039028202bc072c36320fd02be02680390a22422c057809f014201340d780e5071639e2072c0af013e06bc11580a102ce00e42888533009a143c28084ff02b6115c20d8469052e055c11880e50dc618820abcef71fee3bfa057c04d02ae05cc04e80390a2206bc0578408835f013413840af845610cc1c4838b08663b847668ecf212e09140574173809a00ec7628659071619c20abc04d02ae00040a086a102e6052c6b5845d1ad105ce02685fc82af059c00081410d4200e4026850f0a0213fc0ab83e906220c641558583097a1bac022830712f9055e0a084ff0ad6059c00081410d4200e40268157097a1bac351825312d61b9c17b825f050629f20abc0a3028200e47df85110a0213fc0d780bf1f763f8484141418072143c15a804d0a2205040ab866f1df23a0c05080b11ddd055e01c823702ae06cc23d81730202002c02680390a22143c7658e791d8e02740508575007e371c762822b086629a211bc04d007214440068ecb1cf202740508dc71d8a08ac7c6843306760a4c0958ece82e7013401c85111ae2353c6b1809d04a6425c6924157809a00e42888ec31dd239f4129809d212e372a0a0c0390a1e01342888009001a3b2c7638d63036642cc761845702823fdc2348ecc8283013422e86f8809b050402680390a22143c0ab84611ea202c43684157836e05040268157007200041b190b308ae05cc35081b3083e0d5c2284173869a0ef4364865302e61ad20abc1b70bb2061401c804d0a22065c78541418282013401c850f00020d8c0ab809f036e08dc6c58d89210a361c350847b020236342898340846f00e41b18157069a42cc0d983cf017e044c0fec489048607f20abc0390a2205040db8157058606220abc1b70072144402681b302ae379c80c8f4282af00e41b190b3069a01342888157210a3d34117c4630225055e02685d908ba08ba0a0c141036e406402680390a2200247244141809a055c0a0422f8072187c6f44157845e055c01c422f809a06dc1ab80090002391c3508e4283e3002437641e183323c0a0e8c00d1c99021e0438d72835f3efc28783a28333003431f418388a635ca0a0c0090d9904de09b8f4f09523cfa09bc4a5094e3d1a026c04d026e060c0a0404d835e013404e80a50d4a1aa40cc41af88e604da0ccc039009a0274052868d06c60d341de8e8f2166115c0b9c03902cb102c838837c828300e42878141026e013404e84731d25050609b84730281056e8598038828304dc01c850f001a19f40588682826f00e4288850f026e3ccc0068e6c826f00e42888137009a029404f834b1e5a0504791815786c642120a0c0390a2204dc71d81b30bbd04de0cb81370c5a00e4288800d0d0104de01c8137001a0d8c01c8511069e05047d38e72828311a47334137801a00e4288800108ba397c35081b3023e39bc6a483bd03bd04ae28084ff0c521032093c489075102c685a9074809b1794026803900021a846ec836321660d3422b83bd06fa0e6c1a084290826102c6ed404d807214442f28de10452143c6ee8ddf06c60d341de8ffd03ba11cc0ad804d1a4e14a40ca90aa815f055c22b9074807300e411b800b007208dc01d8c64807300e4093803b1d8100e60f8812b024e093401d8c6318be09ec746809d1c62050409b8227043a086c14a8299053e092401c8f1d0db2059478b815b04b2149c68681990162035424f81e1061610b405783bf02e5059683f8165009d04ae093803b1e26027c0a082270142049c01d822f1d19049e01d81cb024e04ac01d85e5035d049e095803b03a2049c006864e824f00ec0938253212e087c0a0829d047d049e2b9829d024d04ae126845d04c204ac0cb825900760a260068e0a84b302740a0862d03e104ae095825905620a241458140851300ec04e82891c150a2e219828a856304ac286803b1caa0a2609b81f084f714840f8426184b2003401d85011c82382c327809d028210bc84b822b0a4a102c12285a71cae115c164425988ba093601d81b30afa393a11fc09d013e3aaa11bc1f10076359c01d85210bca355404e814083f706dc1ab41f1807607b60e58f0083c306241bb837c83a300ec0e5c00d1c8106be00686aa828300ec0a08dd68307065c0264141801a36c201cc253007104de01d813704a63b0409b8253028204aa0bcc0091ae90506286803b057a3c6209bc1370076050404e907b207a18720a0c03b1f160034746413780760034760412b8076394c0068f14824f39047c686aa823f0d3427f800106a202e41ca411d823a11346ba411d83ae) (ReplayFast.packedGroup 6 0x2563f580d31071021628484b10b721782041c27b002601140f287a30fda075c6a18d3909523532033c08500d5018e02f86250099017e0b3805f009a004c022808300c61e8c04a8d5103b2019c6ad40958106004c0228063009a099c1fa853480c7004c02f8062810b0a7c0eb8d608107013403381e880d70084009855a80cf0f3429a405f809a008400980450a120014281829d00be09ec29a87ed07ea0fc41f787e306861f940b380f50e9e019c133844b0286030421287cb0fd1019e009804500420a7402f804d04f61fb429a83f507e61fbc1f8850307de0d0c3f28167000a000c41c84d701ea1d3c26087250406195c0bb83dd0a1215143c682d9028605140608031084a1fa433986f308561bea02fc16700420a740098045009a142400280670166013c1e486110f460fd4133805e80cf008414e8013008a142428184b900d61fb40278489091e12543f587e90fe2101c0b380f50e9e1abc03385c30b3e0b92035c0130006141c25c858080cf1eec3b280fb0f890136010804d053a0134009806380420a7c6b0806180163a6a026c04d0026011400185070fce01841ca80670f460d4424883b107f6071c392878d00c60252033c507000601841ca804d03d215a403383f90921019e00980450fd600140018fcf107205c422585390f1a07a42a880210a121fd4033865105de1f342f480dd0ba20bac71e8e2b0e2a06c412389d280c3004c25d804d00d6122400980450fda1f9c002800302ce20e426f85090fea018417781e90896402403385510f9a020c3868fc3029603c421280a50cbe030c06086350f761d3c15c80cc8107004c02287ed00421424002864b1f8e18242e482550b9a1fcc06d87f1010a1092035c00502ce1424213814a80d30084009829d053e3af2033c50703d2112c80481530ad1018600980450fce141c3d185710626019c6ad8d99055e369a026c06b00260114002800304660134071806109761fb2030c013008a1f9c002800302ce20e403087a300ce125c041820b0f9a034403482af1a85082e002828481071f9c3d180670026141c6c181d90ae2369a030c497000a000c009804502ce20e409187cd01a201a403082631c7d01a601080050106040a030c013008a0abc0cc8e32809b08cc0b3806b00d207941058123000a142424b8427084a120c0108013053a0a7c75c8d611d36094c3e9876706f201843e8804d0e45082e0f2849702ce00840098005053a0a7c6b08e9b04a60a1410741e580420a740108013053e3862034c23302ce01ac14583b904f620343ba806900ce1eba034c50703d215a4804844b0042004c022820b02a607941ef80690cbe08ea145c06b002612ec14542938d2e1eb2091c13502450a2e1198167000a1d043ba80d10fb20a160418264846701ac0b3814b826e004c25e8045000a000c0d387ed107208cc0a584a9094e1bd20a5c285094a368c0a58e6a850b36740a58e628467004c02284bd0fda04dc1d3823304bb00347074233894607460068e0c834f04dc0108013053a0a7c1d34137802612f4010804501b61fb405cc29d0ab501ae00980030a0e0e6403584b8812312ac2f9406b8a0e000c1ca8047009e01ac1fd801a808f0d6c1a640218a0e00840e781a70cc215c401081a70cc202e409b809100260114284800500061b3c25c825d084602cc1b4843d02ce00fc14580470f861cdc3b280d31c5e075c69f41a7812205ce283869e817300840e781370122004c00280030a0e12e420880b90706074403f807b07f601342b8849102d20c341878845034e08e40b941d1812204dc05c83830042073c28385710cc101de03b81cf034a04243f480ab0f7502e60488137002612e401080b90aa505ce0538dd503b237b205cc0030a0e0e5411883c90cc1008601080b902e500860098045004204dc0b984b90f460a1404841738026011401087a3026e0244284800506a2184425c8475009d00861198137012207440098509000a140c25c8411004205cc05c86cf00ba096c142c6110aa503be077801a8173000c0488507072a02e41a6425b8f4e1eac19787a48467004c09b84b9000a142409941378122000c28381d10026011434f86a1026d056625387ec8123074400980450a12001412d827b012205ec2848005084a120c0898347026f19840f487b70f5e183c3d1409184b609ec04881d1050a18f402e81590e120f3409b415983a20244142825b04f618f402e87f9002601143f683bd0a06056402781730906204c197837a826f19840f487ae8123004c04884bb0465024600984bd008a3a7c04881370fd9096e1a6872706a108ce0098045000a3c0c04880831c8609947a2825b0f9902460e882a31d3d011e04881d1054608cc023409180260242145c03f000a000c3dd88390fd6038c0698daf0b5a3872142c4a309523a82119c2331d4d09ee00984ba83a3004c0e88f0e840b178414285e883cf08140f3830d038909c61e5804e84c307740ec8d7684bb14ec1ca83c9009d0966009854a847b08f40e2424d809e121c24684208493092423183c7009d092686c8552848b00e481540178056005c26641fd890a120c0fe423786ba08dc19f423f86ba0d0411bc3ef21b108c6015856083f342c404140b586c602d20efcd89001239120d7c3d30a760d3424c8485009e0ff42b4417385460a7c74e414197c6)))) (q (q (q (ReplayFast.packedGroup 6 0x2ec075806d0cf2013482d84f50fc101ae1e7804f0912007c03382a9033e145412186e90906121c236805b00420014281800300460adc03582cb05a20b3c08d80a700d2101425783b7099201bc028c73f00a2031a037c02101e602ec0368701009a1d32035c067079e013c244801f0552067c01185150dd2120c243846d006e073c02d802101e6001400190270232045c16a82dd00d2101408480bb00da01343ee87b90faa01ac3ef406d800a000c3bc876510ae1dec035c0ab0db901a600985070d3e12d2033c021000a000c18b805d079e013c24484830dd2007c1218119050e03240a3406387821ac42cb405f80ba1812026c2e901a2057407440378026001428180030a0e1a7c08983cf08c612c407e8037082a121c24484b504ca1ba4121804d0f421d8c1db87b30e6a1edc06885cd04b6395a02ec013061e0c5c156404d802601d40c640478a061224141804f01260fcc823801c806f008400980050a0e1a7c0898463096a12243749026804300dc0f2800d006e008414e806a806f004c0228037009a017c3d181e302d2018c28480470bc617a42438037009a000c283805c80c7011c2e480370aa201340108013008a0014001806706020c1403187f102aa1fd441c805f09c21e8c7e381e30e1e3fac12f828304fe038c3dd812b04560752033c013008a1fd402385c9006e154402680210026011400280030ca2017c3d181e300c61fc40aa883902e213841778fc70e1e3f8c7f5825f04d60a0c13f907d01c61eec11281d480c700dc0268013008a017c3d181e300d1017e01b8507039e15c401b83d90099011e0098045008e017c0aa87cc80bf004c02280470fea00dc283805f0ae201341eb827b0fda13543d1806f0e4a07d40bb86b9009e11b4176856b0ca21544010806304aa091c0c58fc70efe1c3c38a852b042a3fac83487f10bee17d428a822503460a1c3dd40638026011402387f5006e141c02f8571009a0f5c13d87ed09aa1e8c037872503ea1ae42a8805b000a041c09b85cd049a1fc202fc047009a01d4036805e808f004c02287f500260114023862b0006004c0228037009a141c2e885cd0fd61fc4243805d81f2013a023c0050006004c022883905de138401b8551009a016c7e387130d2a023413280d90f9900de0238351008e142403185e90026011402387eb00c61f343fa85d109b2194403f804d00b60a443f1847100ba09c4027827b00ce0f741fa83f307de1fb43d187250fde1f9401b817704061304339405d802601143e6805d008e00842848005091a108c0818e771cd212e40ac407f8026011403f87f080cf011c00980450a12001413d817b026e019c3f6407f8026011402387eb00c61f342e7805d1c7a3db47384063808e0224023850900c601fc13240638026011402387eb000a000c41c84db00ba013402d82df061a0c3c18882f702c21e8c82d86950e2609943fa86510fd6136c0b880130a1217242f08fc70aaa1fbc2bc852b018a1dfc11d863503e61eec15c86c480bb004c0228047009a0084284805d04a61f3413280890106018c2f0849502250226132850905f201fe2f08069851e097a031c00300fe0bdc104405d80ba05cc026405d8026011c284800502f604da023c04d008e013c049805d009a017e00184cc80bb011c02783dd0026011402f87a30fea1944026805b000a000c138805d07ea0fcc1f7864509761f8c39287ef0fca20e43f681770406130417784e100c61ce401b8673126611f433687f120b60a3c0af80f50e9e11dc02187e8806f1f9401b81e70f19018e0bb847f09e2199c04440478026011402f87a30912121407780630a12121c2f18047187d018e009804500be1e8c17b806280bf017c132805f009a073c0aa866b0961018e244871104bd017e009804500be1ce4244806900c6013a048c66b009d01a6009804503221f32033c01300ce07647b284a91d75019e0ec8f5c80bf004c02287cd01aa017a031c013008a1fd40e7804d00c612ec3f686d3062615543f383f30fdd018e001850704620f2c1fd807a80bf0b9c01081911c72074c10e8e1b04de05d40708021000a000c28382210452089c1118e3b1b5a050402f80c90b9204dc127813e80bf386c0028221044e36b422280c8809b004c02280050006017c0b3806701c620e402687cd01a2018c0f487a30d3207740eb86ca80c7018c00186a0809b017c00980450006001403380e3009a01a402e87e308fe059c41c8063024609942ee87f50f4617243f882ed09c209f4048855107923f1c027870f09063fac3f485f506e216640de812f0f7502460338013008a048c3d18265009a01a402e87e300c6140c001850709d20e5c1a187e50972104408e832f0fd1019e0348063009a008400181e5053a019c03582530d420f1c25881e90a450216718800b1a81019e0108013053a019a041c005000602540714069800a017c0b38063009a004c02285090a06000c24c83c7069e07a4080804f0522158c21185e104ca1474048806901c61e8c06b869a80d307a402f81e500d207741494063809a017c3128063009a402402f863d00ba013c243809680c7018c0428083026d02160098509000a154c0bd408380c601340108013008a020c12980850166013c23181a68167004c022804d00c6020c0108253010a1424002817b034d02163e6808504c9) (ReplayFast.packedGroup 6 0x6945a640ab800200ca054c36b0045029e02f8d1a814b00347284099a0d613bc72d40978436063c0c340158886005204ac00d19b5019e00080668127027400340919f4e38aa046c16b0119023e2ba89d0811b418400686c68117002c6714089888a0fec00240838b2a09d200ac23f002901fe70b8e111fb63852038c0bd0b1e3f72028d0a71d1900de01b8e7900e2014474b82bd1d1501c601b803d807a3a3201bc071006e008403bd0b306c6115c1a683bd02c900de12e803700e201dc03cc03108d2164c0ad820480ef05fc0384043801a002c0214075817a0072038c03d0511000e001824480df000c80d406d8006401a035c003208101a6001906280cf000c073406380061a1a02fc0031eed017600182e080af000c80e405580061b5a003c003000d014e23480c480a31444019404d8886027c019823f093a013a019d0b306c605f41a64031806200ca024c0030091010e0018d391eee33ca01bc043006e39e474d83391d1500de830803680970e84370402380460d3a024cd531eee33e2023c1a50325010e3178065004100f68538020806f00347024035817a3f72019c45902b608b41a8403188c614442208237009d008e117834c80430744747401f8bda189c11485a4803b164c296401b809e0d1c1aa4019878640d2009c0032055004600190dd06c600041c38006800b053c00d4003807a00141fb83fb003a0fe401b80130006006431b8011040e08342db40118026000c00c8637007a00141fc80370022141c0e280350b6d006601e800507ee0fec00d801d051a0c3418c844b034614540284003807a00141fb83fb003a00441fc80030a0e01ec03c85690a35001600880310a0e15a4018803d0022004c001800503d2024c03c82fb0e3607ac00f4005807a13cc010800300660014011805302720064078831f0099008e01981c7000b00f4018801108060dbc00180370f4e141c1ca8005004500ce0088277007900c600180110a0e0e540028037007a140c1fe84010d3a010c2bf804b068601c43d3802380aa07243c34005806e00f4018802300660014200857f0096071c1a24033807a008c02380110006141c1fc83fb006601ec03c85690e3500ce01e83f90022141c01a803d00460dcc1fd801b07f2011c28a8031006e13cc00887b10e3e014416f830d03861e1c019874900921e7c10b82c5006e1c7c0bb81f7007a0f7400884a11f820eac13690950f410146008803d07f20fec01b871f0f6205b41d582c50941008e01b803d0022004c0018507008600141fb83fb0036007414681a30622008c10387a300f615b40b683ab058a363414f8da6806b15a40f44005806200f40108013000a000c0e385430c6e279c168830d006a0464049816c809b000c11e404b807a10040088021000607a435f816300f100de01e80110006073c01b809300f500de00890d3039e004428380430ada00da021c03d07fa100434e801b051a16aa01bc661039e00f427980110042010c1fb83fb0036007414681a301e20c4409a820d02da133c1d582c505ae1a646be8253006d010e01e804b07fe010a025c011007a0d9c20140198036000c01e83f700e20062023c03d0132067c27c40238026008a01ec03d009e1214021c011069900f60088350806f004437f878b036a3392011c31106320ab2008c33700220d3a00fc31900aa18dc2a1401180220b6c3018011803e140c0108013000a000c0118489051a004402783f307de00dc01e853103460c4418c820d02da0ab402a8043023100f614683ef07e603c4010803d027604e415280130087279c2a1403d87de0fcc1ee80a50022001415380cb01520b4c04540378912013c0108013000a000c021812108220f1c25a40238046184c0274023803e008400284f30906008c2ce8308804700f4241848709e600dc00f850302fa008400980050006011c154801b012e1454298872f00460bd40b6830d0472012c090805d0422015a025c5030a12170c0108005020a214c0258425071e013403b81090f5602ac3cf404d80c604243e787d101760f9412040238026140c24380470552007c279801b0e5e00c40cf8515012e120c01b817d0a1200140268023061a08e42e1863500a213ac42984250356023c21a800d0cc90146241848708da00840798013000a000c08d80a700ba13240288131017603aa011c021002600140018023016e0b3c08d805700bb118c51a404d80420014001811905fa019a023c037003e0c3c0b683170026120c28184870a120a1c2e1863500060014010805d0232051c804831f09e605f4283801b0342214c02590030ad6118c0cd81ab0b6e15040e0866104321f4201ec487021e00de2818265026a177414081a30a620fcc258401f8042004c0028003006e073c0268265026a177402f85c9008e007c140825f007a1ba4121830d0122409c08c846d0906119451a8147014a13ec2cc80c703fe209c3bc87fd102a17fc403401f809a09942ee8135008e007a033c13d004501361e7804f0912019c01b81cf0dd201ac17e830d0a06013c2438489055214c400f819f0a2a090c241846d00b60084079804d0c8608e42cc80a501ee031c05d80eb0cf2419482d86f70bf2209c27a8778809b013c2418489090e11b402d802101e6004c28480050a06000c06485c3028e18d408d80a700d2101425783b700a2)) (q (ReplayFast.packedGroup 6 0x3c6c0078f1300ca047c1948e3080470054000802300be429c7468d0d1d8202bc0df8c6b1bad008e85380c6803f1974688401d803a35da00ac015003e008c85980c10961008e1b1800f069e0334235401f802a007c1b180f3001e00ec1a7834d0002115c003802f21360d8c11f834107b601040938346802b008c00a81a880471b7c011801f025a00547194023802a3c4200fc015001e3c7c00786f4802b1174007801506c6008c00f907f03bd008e00a800f003e3d2c0078ed50076003c1b18001069a0ef40fd8d891f6e029a00fc015001e02dc762800f053a11cc79680b509fa376a00ac45d214e003c0528f12801f0054007854f0db2044a00dd0611895006603a8ec2802f095c10d82351615003e00780a90029003e00a800f035e005c00c8e431c96019402b8e4d035e390c70480230872390200cc017001e003400a906b08c606bc781801b214e3c0200bc00f002a41fc1ec80170032007c018802b005200d473b829f035a073c03d810b0b1215ba01ac255002a41ac22b907f0bae0d8c1a9908d0436396473a859f066900ae00a906b08ae06bc202802b013239dc70b8e7305420452018c00d003d008e0728014803f005402b80170032003c0d780b9003e381c7198e3b022a38fa00fc01500a6007c76640198b1e008c0078017035e00640188015080a003401a80991cae39dc21c8e16806b09547d386848033163c0188015004606bc00c8e31214e38ca00cc1af00a63a6478d8f3d1e4a12a48118018805709547cc829d00fd007e74c814d0033094468b40178032003e00a8057002e003c02e801f0056347c0068e0909ba3932015cf091e1a3a2c78180c91e1d007e00b800f003e418470e800f002e003400fc05d1e1a01947814017802a015c007801700ba418401b800d0121005e00a8057001e005c703801f006238ea00fc29d1f2a386a00bc00f0062005c74c8f3b08e63b3200bc031009a095c1ba821b1d2e08ac6e0400f802a003c00b8e2f1c82015c7238e091eda0a8c7268595005600d47214017801e340c0068017001e3c347808f0700d63c2c2f6801f1e1e18ec2e980df0ba9005e006800f002a3a2c7868f011e0e005c78585ed003e3c3c06485d308763c0a00fc02b1e06007c1348dd4803f00ac7818595002a027c02f804b1a15005e0078f01002e01c4781400f802a007c0078e391ce2015c7d38e12801f005402b801f001e385c36f8e3c801f003c7d38e1101663812007c01500b6381c5f08be3053a06b410f860d03b6074c125821d0582003c83e401f803e018401e82790a3e003479a8f310bda423479c8cfb08ae2c2a030c06b007b09e428f800d1f163a5200fc067007a01840068079002a3cec74c801f18da378c04f806880c3003403985951e763a6463680611bc501ce00682570056165400a840501020dd410d8e9700423a4c1158ff70d1a115c02f842700e633da040c3751d1900ae00a802b07aa12b4396403d80d600f403c8017001a007e79e8e991e4a0a8487584a9003e0e0203cc00d00a7095c1ba908d1d3500f601e800d00a63c6a01ec00d002e0dd401e40238142008a00bc01507aa005c1a4406b814201aa02cc10500b101ae2c78023804604ca033c0570029008e23180230029014e2ca8015017a014a011c3250045018600a809f00a704cc01184630649005600a805300bb0924859401d801238ca00ac015003a06bc02e8d77002a06bc0cc405d803a002400a81af0dc9007600e818303e2007600e803f886e002c061401d803a0afc0058706803b007404f803f017a179a01fc01d00ba00fc00580a1013e00246d685ef1c0d00fe0058590803b019c02e8061003a01ac009803f1aa205bc670401d9b0601ac00e8d611f4e36a2030c5b300ce01740358061053a27ba03ac2271bb1019e00a81e100ba00540338d43002a01d400a800b1e420984875407580163c9a033c01503710176029806700a612b4056832308c604941e3839101060fdc0444053802a0e140048e2120c238ca01fc29f1ed9005600a906107ce002c00a401f8ab2185200dcfbf009d006612c80cb0035005600c8015003e01e400e80bd1ae9007e00a84690bb6017200ad0a700a635d4018801f214e014c6ba80191af636046bf85ed1ae6358c6bf82291b02099469e801504ae00fc0c38a59032a054453e4053803e01940048e3c803f007c234805300ea42cc6ba407580a6007c234805d801242cc718405380ea007e04080531c3638bc71f8e3d214e38c4018801f1c75014e069833100a601742cc858f09c6111422b808704ae2c2c004821b0bd61a3c84940d38662014c02e90910cbd017604382570012086c6b182271a4d014e0438257001203546b14019810e1454040817f003238c41cf80bd03f2019471e40198d461454040805d0032014c06b401982fe00642d1833080bb1454040805d08d2034a06bc0650661006612b821b0452115478c80191afd017619885150102017412b800901ab40f46bf40d384b200042ca813281a308042684015813e0052066c4f303f9032e000849c819312a424d40c782f238c2062c61706fd030e0048e1a8103021c06180c5218e115c23480c70012360c0408d80818f38fc69e819d1c79030e06180c58d4e38da061d0c70e16118c1b2804e81830f3c86c40bb801a388205bd0610d8102ce0cb8f9920ba) (ReplayFast.packedGroup 5 0xb40054011807a007c0088f06803f05fc01e801e8023004401180bd1da10046006800b007206bc6858f09037600740084023801a007c000800b035e06dc78490cd1f79003e007802f0086003405e80231e26007400440439e0a0036006802e808305ac0208f1c805f002c0178e1b005e38bc29085e50d4900be01780bd0086382c04e8db11c8238c470f8227011a044472c4043817a00047208e31011a003c70f8e591ca20a847ca8e55010a1a7c282841880833c0400584a7054203fc0a481af139a073c4f8811c8077148478040279e3a0bfc0948003800600a479a4003801600ec78c817f1e66154400e8003000e07a401381c7056a0774047403b9d9602f400580131a2a00d60da803b002100b60b58008804f06ec68a401186ae001a004c009001a001e0088d75000e429c6bb4011806a001e003802d1aa2009c67081bb0c1a35ca003c0071aea0cb400880031a4e338402083e10d1e0012020d0e3007d004601a847b017e004201acd77001e01dc6bc4007817a001a012c02506920f54233834d009e033c1ff8577072600d402c403da0c200fc0178ed1007702f4034800a800b2c1486e801d000900d60d783d5039a01ec17d81ea805700ac00540318026002a017d061007e0074005402b805a024a014c1af0015008629e84b3053600b42da401d836600ca00dc1bb06ad00560dd807c8017006c0d480150156002a00ac00f003600740058015006e001c01480770e05002e00e801b001602f40e5400b803a006c00a80070042002c03680290cba022a005c01d00360054005865d009100860038e9d00520b3200ec01d0156005401b801b000e00a4043401d8036007400fc0bd1e01007600a803700da006c780865d1a15006e00d80190176418400cc0190036007c00e80330a2237640588f22803b006c00a801d0041006600d802b01760062015d0610033005400d80211e223b0c05e806d1a1e06d400e801903110076037801c8047006c00fc00f1e3d006e00d8023003e006e03b801a800b0d8c05a8447000a0fec04d831f042617c453e401f803e006c1b181570699007e00d800f003e000401d401f802a00dc007806d1a21006e00d865d0036007c005802b017a001c014806d012900ae00d80bd002a010c00f4023801e02da00dc01b003f008c015802f0062197405e806d003e00d468c84a3018900d6076867f086219746898ced1d5a01bc6704031803e00c405e806d0cba345c0f78d18806302f4036865d00ca345a00fc00f017a01b400f402f802a0142015c023002a3a34015802f1bae1794760402f80de35d401780551a1a003c08f8f9e805f03b47568f168057))) (q (q (ReplayFast.packedGroup 3 0x1546864001800201a2006c00b000206bc79c80051a3201a400d80068013000400940058062000600580110156003400780bd00120274746829d000a3c6c0178001035e018c0208045000e04740f481670219002600780bd000a00340558f1b0022101401780010146002c0318f1d053e00240128d6d1a190016006801f0022003c01786d50006095c05e8005211a005c2c68f1c800b003400f8011001e00bc36a80030002002c01c8004803f003400f8001017a00cc78a4017805e003c22f80110002102c2148016803f05fc00680bd003e00a400880231e36009c7604023801a02f400f8f1d00221bf4017401f805e) (ReplayFast.packedGroup 2 0x6bc0db80010bca007400383570022377c05a8002800306bc0db8f0906ae000400340058036007c2f28009000a33b2004c02b003e148400d8cf7001200da00fc01b000a342a00dc1bb006a0eb40c483330a9a061413980d0802f00ec7464013800200fa008c1b7203214843188e951a2601546ef400f9bae)) (q (ReplayFast.packedGroup 1 0x40028097032208640d64007800241740014005807a000600080038026002a000c001000a005c0f685e51bae003c02a8015001a008400c40018016) (ReplayFast.packedGroup 0 0x180050002001c04b80090302011c10f40098006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28841 : (runProg 6 (evenMask 217) (s28841,get4 s28841 0) p28841).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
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
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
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
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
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
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [15] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [63] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h66 h68 h75 h82 h83 h85 h89 h99 h110 h111 h115 h118 h127
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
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
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s28841 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z4590,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1219 32),Z5477,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2076 112),(R Z6288 u75 75),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3101,Z7271,Z3101,Z3101⟩⟩,⟨⟨Z356,Z4906,Z356,Z356⟩,⟨(R u96 Z1444 96),Z5683,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2261 48),(R Z6508 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3437,(R Z7405 u82 82),Z3437,Z3437⟩⟩,⟨⟨Z645,Z5132,Z645,Z645⟩,⟨(R u32 Z1629 32),Z5847,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2508 113),(R Z6951 u82 82),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3876,(R (R Z7578 u83 83) u89 89),Z3876,Z3876⟩⟩,⟨⟨Z894,Z5265,Z894,Z894⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z6116 u82 82),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R Z2887 u118 118),(R Z7105 u83 83),(R Z2887 u118 118),(R Z2887 u118 118)⟩,Z4274⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z4714,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨Z1307,Z5504,Z1307,Z1307⟩,⟨(R Z2131 u97 97),Z6336,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3156,(R (R Z7312 u75 75) u82 82),Z3156,Z3156⟩⟩,⟨⟨(R u65 Z450 65),Z4935,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1485,Z5721,Z1485,Z1485⟩,⟨Z2307,Z6564,Z2307,Z2307⟩,⟨Z3569,(R Z7437 u89 89),Z3569,Z3569⟩⟩,⟨⟨Z669,Z5173,Z669,Z669⟩,⟨(R u96 Z1653 96),Z5869,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z7037 u75 75),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z3998,(R Z7608 u83 83),Z3998,Z3998⟩⟩,⟨⟨(R u68 Z1035 68),Z5305,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1931,Z6160,Z1931,Z1931⟩,⟨Z2965,Z7155,Z2965,Z2965⟩,Z4374⟩⟩,⟨⟨⟨Z277,Z4761,Z277,Z277⟩,⟨(R (R Z1358 u82 82) u89 89),Z5561,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2170,(R Z6364 u82 82),Z2170,Z2170⟩,⟨Z3228,(R (R Z7343 u75 75) u89 89),Z3228,Z3228⟩⟩,⟨⟨Z498,Z5051,Z498,Z498⟩,⟨(R u32 Z1530 32),(R Z5749 u127 127),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2350 48),Z6664,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3680,(R (R Z7491 u82 82) u83 83),Z3680,Z3680⟩⟩,⟨⟨(R Z719 u110 110),Z5209,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6037 u75 75),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u54 Z2748 54),(R Z7058 u75 75),(R u54 Z2748 54),(R u54 Z2748 54)⟩,⟨Z4102,(R Z7706 u89 89),Z4102,Z4102⟩⟩,⟨⟨(R u54 Z1115 54),Z5413,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨Z1991,Z6196,Z1991,Z1991⟩,⟨Z2995,(R Z7189 u83 83),Z2995,Z2995⟩,Z4442⟩⟩,⟨⟨⟨Z309,Z4811,Z309,Z309⟩,⟨(R (R Z1408 u83 83) u89 89),Z5603,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R Z2214 u35 35),(R Z6410 u83 83),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3333,(R Z7375 u75 75),Z3333,Z3333⟩⟩,⟨⟨Z565,Z5068,Z565,Z565⟩,⟨(R u32 Z1574 32),Z5805,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2411 48),(R Z6888 u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3827,(R Z7525 u82 82),Z3827,Z3827⟩⟩,⟨⟨Z749,(R Z5234 u127 127),Z749,Z749⟩,⟨(R u99 Z1847 99),Z6080,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z7081,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,⟨Z4194,Z7816,Z4194,Z4194⟩⟩,⟨⟨Z1173,Z5440,Z1173,Z1173⟩,⟨(R u48 Z2035 48),(R (R Z6241 u75 75) u83 83),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z3046 u115 115) u127 127),(R Z7224 u83 83),(R (R Z3046 u115 115) u127 127),(R (R Z3046 u115 115) u127 127)⟩,(R Z4510 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z4614,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R u96 Z1235 96),Z5484,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z6294 u82 82),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z3108,(R (R Z7296 u75 75) u89 89),Z3108,Z3108⟩⟩,⟨⟨(R Z378 u4 4),Z4915,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1451 96),(R Z5697 u127 127),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2275 112),(R Z6522 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3454,(R Z7410 u82 82),Z3454,Z3454⟩⟩,⟨⟨Z651,Z5140,Z651,Z651⟩,⟨(R u32 Z1639 32),(R Z5852 u127 127),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u113 Z2519 113),(R Z6956 u82 82),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3880,(R (R Z7584 u83 83) u89 89),Z3880,Z3880⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5281,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1905,(R Z6127 u89 89),Z1905,Z1905⟩,⟨(R Z2892 u118 118),(R Z7121 u89 89),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4730 u127 127),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1316,(R Z5508 u127 127),Z1316,Z1316⟩,⟨Z2136,Z6346,Z2136,Z2136⟩,⟨(R u54 Z3166 54),(R (R Z7317 u75 75) u82 82),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z472,(R Z4965 u127 127),Z472,Z472⟩,⟨Z1508,Z5728,Z1508,Z1508⟩,⟨Z2315,Z6606,Z2315,Z2315⟩,⟨Z3614,Z7445,Z3614,Z3614⟩⟩,⟨⟨Z677,Z5183,Z677,Z677⟩,⟨(R u96 Z1657 96),Z5887,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2671,(R Z7042 u89 89),Z2671,Z2671⟩,⟨Z4018,(R Z7612 u83 83),Z4018,Z4018⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R Z5309 u127 127),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1937,(R Z6170 u75 75),Z1937,Z1937⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7172,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,Z4390⟩⟩,⟨⟨⟨Z287,Z4769,Z287,Z287⟩,⟨Z1363,(R Z5565 u127 127),Z1363,Z1363⟩,⟨Z2177,(R Z6376 u82 82),Z2177,Z2177⟩,⟨Z3234,(R (R Z7350 u75 75) u89 89),Z3234,Z3234⟩⟩,⟨⟨(R Z509 u66 66),(R Z5056 u127 127),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u32 Z1535 32),Z5759,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2360 48),Z6692,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3710,(R (R Z7497 u82 82) u83 83),Z3710,Z3710⟩⟩,⟨⟨Z724,Z5215,Z724,Z724⟩,⟨(R u99 Z1796 99),Z6044,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R Z7065 u75 75),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩,⟨Z4134,(R Z7712 u89 89),Z4134,Z4134⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5420,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2006,Z6204,Z2006,Z2006⟩,⟨Z2999,(R (R Z7204 u82 82) u89 89),Z2999,Z2999⟩,Z4462⟩⟩,⟨⟨⟨Z328,Z4850,Z328,Z328⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),Z5634,(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨(R u99 Z2229 99),(R Z6424 u83 83),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3340,(R Z7381 u75 75),Z3340,Z3340⟩⟩,⟨⟨(R Z590 u4 4),(R Z5072 u127 127),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u32 Z1578 32),Z5812,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2461 48),(R Z6901 u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3831,(R Z7543 u82 82),Z3831,Z3831⟩⟩,⟨⟨(R (R Z773 u75 75) u111 111),Z5247,(R (R Z773 u75 75) u111 111),(R (R Z773 u75 75) u111 111)⟩,⟨(R u99 (R u68 Z1853 68) 99),Z6098,(R u99 (R u68 Z1853 68) 99),(R u99 (R u68 Z1853 68) 99)⟩,⟨(R (R Z2834 u115 115) u127 127),(R Z7087 u82 82),(R (R Z2834 u115 115) u127 127),(R (R Z2834 u115 115) u127 127)⟩,Z4210⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z5455,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u48 Z2047 48),(R (R Z6252 u75 75) u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3051 u115 115) u127 127),(R Z7241 u89 89),(R (R Z3051 u115 115) u127 127),(R (R Z3051 u115 115) u127 127)⟩,Z4526⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),(R Z4646 u127 127),(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u96 Z1242 96),Z5492,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2110,Z6310,Z2110,Z2110⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),(R Z7301 u75 75),(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u68 Z385 68),Z4922,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u96 Z1458 96),(R Z5704 u127 127),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2285 112),(R Z6532 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3460,(R Z7416 u83 83),Z3460,Z3460⟩⟩,⟨⟨Z656,Z5145,Z656,Z656⟩,⟨(R u96 Z1645 96),Z5860,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2556 113),(R Z6964 u83 83),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3884,(R Z7589 u83 83),Z3884,Z3884⟩⟩,⟨⟨(R u3 Z953 3),Z5290,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R Z1918 u97 97),Z6138,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2930 113),(R Z7127 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4334⟩⟩,⟨⟨⟨Z247,Z4737,Z247,Z247⟩,⟨Z1325,Z5534,Z1325,Z1325⟩,⟨Z2145,(R (R Z6351 u82 82) u83 83),Z2145,Z2145⟩,⟨Z3181,(R (R Z7322 u75 75) u83 83),Z3181,Z3181⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),(R Z5001 u127 127),(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R Z1516 u85 85),Z5738,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2340,Z6624,Z2340,Z2340⟩,⟨Z3618,Z7461,Z3618,Z3618⟩⟩,⟨⟨Z693,Z5188,Z693,Z693⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z5930,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R Z2675 u115 115),Z7049,(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z4054,(R Z7619 u83 83),Z4054,Z4054⟩⟩,⟨⟨(R u21 Z1096 21),Z5368,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1954,(R Z6177 u82 82),Z1954,Z1954⟩,⟨Z2985,(R Z7178 u75 75),Z2985,Z2985⟩,Z4406⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4775,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1372,Z5584,Z1372,Z1372⟩,⟨(R Z2184 u110 110),(R Z6392 u82 82),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7355 u75 75),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z518,Z5060,Z518,Z518⟩,⟨(R u96 Z1549 96),(R Z5785 u127 127),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2364 48),Z6704,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3741,(R (R Z7512 u82 82) u89 89),Z3741,Z3741⟩⟩,⟨⟨Z738,(R Z5221 u127 127),Z738,Z738⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R Z6050 u83 83),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨Z2787,(R Z7069 u83 83),Z2787,Z2787⟩,⟨Z4150,(R Z7720 u89 89),Z4150,Z4150⟩⟩,⟨⟨(R u21 Z1149 21),Z5427,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2013,Z6222,Z2013,Z2013⟩,⟨Z3018,(R Z7213 u82 82),Z3018,Z3018⟩,Z4478⟩⟩,⟨⟨⟨Z336,Z4879,Z336,Z336⟩,⟨(R u32 Z1420 32),Z5647,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2247 48),(R Z6440 u83 83),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3394,(R Z7393 u75 75),Z3394,Z3394⟩⟩,⟨⟨(R Z614 u75 75),Z5100,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1599 96),Z5828,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2471 48),Z6914,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3860,(R Z7549 u82 82),Z3860,Z3860⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5257 u127 127),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u68 Z1860 68),Z6103,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2839 u115 115) u127 127),(R Z7092 u82 82),(R (R Z2839 u115 115) u127 127),(R (R Z2839 u115 115) u127 127)⟩,Z4226⟩,⟨⟨(R u32 Z1203 32),Z5461,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2061 112),(R Z6262 u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3061,(R Z7246 u89 89),Z3061,Z3061⟩,Z4542⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),(R Z4670 u127 127),(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨Z1255,Z5499,Z1255,Z1255⟩,⟨Z2121,Z6324,Z2121,Z2121⟩,⟨(R Z3152 u127 127),(R Z7306 u75 75),(R Z3152 u127 127),(R Z3152 u127 127)⟩⟩,⟨⟨(R u68 Z398 68),Z4928,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨(R u21 Z1477 21),Z5712,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2300,Z6548,Z2300,Z2300⟩,⟨Z3514,(R Z7421 u83 83),Z3514,Z3514⟩⟩,⟨⟨Z665,Z5158,Z665,Z665⟩,⟨(R u96 Z1649 96),(R Z5865 u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2646,(R Z6970 u83 83),Z2646,Z2646⟩,⟨Z3978,(R Z7594 u83 83),Z3978,Z3978⟩⟩,⟨⟨Z1002,Z5299,Z1002,Z1002⟩,⟨(R Z1923 u97 97),Z6148,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2946,Z7148,Z2946,Z2946⟩,Z4358⟩⟩,⟨⟨⟨Z267,(R Z4750 u127 127),Z267,Z267⟩,⟨(R (R Z1354 u82 82) u89 89),(R Z5541 u127 127),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2162,(R (R Z6360 u82 82) u89 89),Z2162,Z2162⟩,⟨(R (R Z3210 u110 110) u118 118),(R (R Z7328 u75 75) u83 83),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨Z491,Z5027,Z491,Z491⟩,⟨(R u32 Z1520 32),Z5745,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R (R Z2344 u110 110) u111 111),Z6644,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3654,Z7467,Z3654,Z3654⟩⟩,⟨⟨Z702,Z5193,Z702,Z702⟩,⟨Z1749,Z6029,Z1749,Z1749⟩,⟨(R u113 Z2718 113),(R Z7053 u75 75),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z4078,(R Z7629 u83 83),Z4078,Z4078⟩⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),Z5388,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6184 u83 83),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2991,(R Z7184 u75 75),Z2991,Z2991⟩,Z4422⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4802,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1378,Z5595,Z1378,Z1378⟩,⟨Z2192,(R (R Z6405 u83 83) u89 89),Z2192,Z2192⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7361 u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u3 Z529 3),Z5064,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u96 Z1559 96),Z5794,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2407 48),Z6884,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3761,(R (R Z7518 u82 82) u89 89),Z3761,Z3761⟩⟩,⟨⟨Z742,Z5227,Z742,Z742⟩,⟨(R (R Z1843 u4 4) u35 35),Z6064,(R (R Z1843 u4 4) u35 35),(R (R Z1843 u4 4) u35 35)⟩,⟨Z2807,Z7076,Z2807,Z2807⟩,⟨Z4178,Z7755,Z4178,Z4178⟩⟩,⟨⟨(R u21 Z1161 21),Z5432,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u99 Z2022 99),Z6232,(R u99 Z2022 99),(R u99 Z2022 99)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z7219 u83 83),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,Z4494⟩⟩,⟨⟨⟨(R Z348 u67 67),(R Z4900 u127 127),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1430 32),Z5658,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2254 48),(R Z6496 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3432,(R (R Z7398 u82 82) u83 83),Z3432,Z3432⟩⟩,⟨⟨Z628,Z5116,Z628,Z628⟩,⟨(R u96 Z1604 96),Z5835,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2484 112),(R Z6935 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3864,(R Z7561 u82 82),Z3864,Z3864⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5261,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1873,Z6111,Z1873,Z1873⟩,⟨(R u54 Z2844 54),(R Z7100 u83 83),(R u54 Z2844 54),(R u54 Z2844 54)⟩,Z4242⟩,⟨⟨(R u32 Z1212 32),(R Z5472 u127 127),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2070 112),(R Z6272 u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3078,Z7265,Z3078,Z3078⟩,Z4570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4594,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1221 32),Z5478,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2079,(R Z6290 u75 75),Z2079,Z2079⟩,⟨Z3103,Z7280,Z3103,Z3103⟩⟩,⟨⟨Z357,Z4909,Z357,Z357⟩,⟨(R u96 Z1445 96),Z5684,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2269 112),(R Z6510 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3439,(R Z7407 u82 82),Z3439,Z3439⟩⟩,⟨⟨Z647,(R Z5137 u127 127),Z647,Z647⟩,⟨(R u32 Z1630 32),Z5848,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u113 Z2510 113),(R Z6952 u82 82),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3877,(R (R Z7580 u83 83) u89 89),Z3877,Z3877⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5266,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨Z1899,(R Z6120 u83 83),Z1899,Z1899⟩,⟨(R Z2888 u118 118),(R Z7106 u83 83),(R Z2888 u118 118),(R Z2888 u118 118)⟩,Z4298⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4718 u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1312,(R Z5505 u127 127),Z1312,Z1312⟩,⟨(R Z2133 u97 97),Z6338,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z3157 u127 127),(R (R Z7313 u75 75) u82 82),(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨(R (R Z455 u75 75) u89 89),(R Z4936 u127 127),(R (R Z455 u75 75) u89 89),(R (R Z455 u75 75) u89 89)⟩,⟨(R u21 Z1486 21),Z5722,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2312,Z6566,Z2312,Z2312⟩,⟨Z3572,(R Z7438 u89 89),Z3572,Z3572⟩⟩,⟨⟨Z670,Z5176,Z670,Z670⟩,⟨(R u96 Z1654 96),(R Z5870 u127 127),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7038,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z4002,(R Z7609 u83 83),Z4002,Z4002⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),(R Z5306 u127 127),(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R u54 Z1932 54),Z6164,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7157,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,Z4378⟩⟩,⟨⟨⟨Z281,Z4763,Z281,Z281⟩,⟨(R Z1359 u82 82),Z5562,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨Z2171,(R Z6369 u82 82),Z2171,Z2171⟩,⟨Z3229,(R (R Z7345 u75 75) u89 89),Z3229,Z3229⟩⟩,⟨⟨Z501,(R Z5053 u127 127),Z501,Z501⟩,⟨(R u32 Z1531 32),Z5750,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2351 48),Z6668,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3684,(R (R Z7493 u82 82) u83 83),Z3684,Z3684⟩⟩,⟨⟨(R Z720 u110 110),Z5211,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z6038 u75 75),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u54 Z2749 54),(R Z7060 u75 75),(R u54 Z2749 54),(R u54 Z2749 54)⟩,⟨(R Z4118 u127 127),(R Z7709 u89 89),(R Z4118 u127 127),(R Z4118 u127 127)⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z5414 u127 127),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1993,Z6201,Z1993,Z1993⟩,⟨Z2996,(R Z7191 u89 89),Z2996,Z2996⟩,Z4446⟩⟩,⟨⟨⟨Z310,(R Z4812 u127 127),Z310,Z310⟩,⟨(R (R Z1409 u75 75) u89 89),Z5615,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u99 Z2217 99),(R Z6411 u83 83),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3335,(R Z7376 u75 75),Z3335,Z3335⟩⟩,⟨⟨Z569,Z5069,Z569,Z569⟩,⟨(R u32 Z1575 32),Z5807,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2457 48),(R Z6890 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3828,(R Z7539 u82 82),Z3828,Z3828⟩⟩,⟨⟨Z764,Z5236,Z764,Z764⟩,⟨(R u99 (R u68 Z1848 68) 99),Z6088,(R u99 (R u68 Z1848 68) 99),(R u99 (R u68 Z1848 68) 99)⟩,⟨Z2817,(R (R Z7082 u82 82) u83 83),Z2817,Z2817⟩,⟨Z4198,Z7819,Z4198,Z4198⟩⟩,⟨⟨Z1194,Z5441,Z1194,Z1194⟩,⟨(R u48 Z2039 48),(R (R Z6243 u75 75) u83 83),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3047 u115 115) u127 127),(R Z7225 u83 83),(R (R Z3047 u115 115) u127 127),(R (R Z3047 u115 115) u127 127)⟩,Z4514⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R Z4618 u127 127),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u96 Z1236 96),(R Z5487 u127 127),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z6296 u82 82),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3109,(R Z7297 u75 75),Z3109,Z3109⟩⟩,⟨⟨(R Z379 u4 4),Z4916,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1452 96),Z5698,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2279 112),(R Z6524 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3455,(R (R Z7412 u83 83) u89 89),Z3455,Z3455⟩⟩,⟨⟨Z652,Z5141,Z652,Z652⟩,⟨(R u32 Z1642 32),Z5853,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u115 115),(R (R Z6960 u83 83) u89 89),(R (R u113 (R Z2521 u97 97) 113) u115 115),(R (R u113 (R Z2521 u97 97) 113) u115 115)⟩,⟨Z3881,(R (R Z7585 u83 83) u89 89),Z3881,Z3881⟩⟩,⟨⟨Z941,Z5283,Z941,Z941⟩,⟨Z1906,Z6129,Z1906,Z1906⟩,⟨(R u113 Z2921 113),(R Z7122 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4733,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1317,Z5521,Z1317,Z1317⟩,⟨Z2138,Z6348,Z2138,Z2138⟩,⟨(R u54 Z3167 54),(R (R Z7318 u75 75) u82 82),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z475,Z4980,Z475,Z475⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z5731 u127 127),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2319,Z6608,Z2319,Z2319⟩,⟨Z3615,Z7446,Z3615,Z3615⟩⟩,⟨⟨Z678,Z5184,Z678,Z678⟩,⟨(R u96 Z1658 96),Z5895,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2672,Z7043,Z2672,Z2672⟩,⟨Z4034,(R Z7614 u83 83),Z4034,Z4034⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5310,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u54 Z1941 54),(R Z6172 u75 75),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨Z2978,(R (R Z7174 u75 75) u82 82),Z2978,Z2978⟩,Z4394⟩⟩,⟨⟨⟨Z288,Z4770,Z288,Z288⟩,⟨Z1364,Z5581,Z1364,Z1364⟩,⟨Z2178,(R Z6377 u82 82),Z2178,Z2178⟩,⟨Z3235,(R (R Z7351 u75 75) u89 89),Z3235,Z3235⟩⟩,⟨⟨(R Z510 u66 66),Z5057,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1546 96),Z5772,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2361 48),Z6696,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3722,(R (R Z7498 u82 82) u83 83),Z3722,Z3722⟩⟩,⟨⟨Z735,Z5217,Z735,Z735⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),(R Z6045 u82 82),(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R Z7066 u75 75),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩,⟨Z4138,(R Z7714 u89 89),Z4138,Z4138⟩⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z5422,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z2007,Z6208,Z2007,Z2007⟩,⟨Z3005,(R Z7207 u82 82),Z3005,Z3005⟩,(R Z4466 u127 127)⟩⟩,⟨⟨⟨Z330,Z4852,Z330,Z330⟩,⟨Z1413,Z5636,Z1413,Z1413⟩,⟨(R (R Z2238 u75 75) u111 111),(R Z6428 u83 83),(R (R Z2238 u75 75) u111 111),(R (R Z2238 u75 75) u111 111)⟩,⟨Z3341,(R Z7382 u75 75),Z3341,Z3341⟩⟩,⟨⟨(R Z591 u4 4),Z5083,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u32 Z1579 32),(R Z5813 u127 127),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2466 48),(R Z6903 u82 82),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3832,(R Z7544 u82 82),Z3832,Z3832⟩⟩,⟨⟨(R Z774 u111 111),Z5253,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u99 (R u68 Z1854 68) 99),Z6100,(R u99 (R u68 Z1854 68) 99),(R u99 (R u68 Z1854 68) 99)⟩,⟨(R (R Z2835 u115 115) u127 127),(R Z7088 u82 82),(R (R Z2835 u115 115) u127 127),(R (R Z2835 u115 115) u127 127)⟩,Z4214⟩,⟨⟨(R Z1198 u85 85),Z5456,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2048 48),(R Z6253 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3052,(R Z7242 u89 89),Z3052,Z3052⟩,Z4530⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z4654,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u96 Z1244 96),(R Z5493 u127 127),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2113,Z6312,Z2113,Z2113⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z7303 u75 75),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u68 Z386 68),Z4923,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1466,Z5705,Z1466,Z1466⟩,⟨(R u112 Z2286 112),Z6540,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3464,(R Z7417 u83 83),Z3464,Z3464⟩⟩,⟨⟨Z657,Z5146,Z657,Z657⟩,⟨(R u96 Z1646 96),(R Z5862 u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2574 u82 82) u118 118),(R Z6967 u83 83),(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,⟨Z3885,(R Z7590 u83 83),Z3885,Z3885⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),(R Z5291 u127 127),(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R Z1919 u97 97),Z6140,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u113 Z2933 113),Z7129,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4338⟩⟩,⟨⟨⟨Z261,Z4740,Z261,Z261⟩,⟨Z1327,Z5537,Z1327,Z1327⟩,⟨Z2146,(R (R Z6352 u82 82) u83 83),Z2146,Z2146⟩,⟨Z3191,(R (R Z7324 u75 75) u83 83),Z3191,Z3191⟩⟩,⟨⟨Z486,Z5003,Z486,Z486⟩,⟨(R (R Z1517 u85 85) u89 89),Z5739,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2341,Z6628,Z2341,Z2341⟩,⟨Z3619,Z7462,Z3619,Z3619⟩⟩,⟨⟨Z694,(R Z5189 u127 127),Z694,Z694⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z5942,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R Z2676 u115 115),Z7050,(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z4062,(R Z7620 u83 83),Z4062,Z4062⟩⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),Z5371,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨Z1957,(R Z6178 u82 82),Z1957,Z1957⟩,⟨Z2988,(R Z7180 u75 75),Z2988,Z2988⟩,Z4410⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4779,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1374,(R Z5585 u127 127),Z1374,Z1374⟩,⟨(R Z2185 u110 110),(R Z6396 u82 82),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7356 u75 75),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z519,Z5061,Z519,Z519⟩,⟨(R u96 Z1556 96),Z5786,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2403 48),Z6708,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3758,(R (R Z7514 u82 82) u89 89),Z3758,Z3758⟩⟩,⟨⟨Z739,Z5224,Z739,Z739⟩,⟨Z1818,(R Z6058 u89 89),Z1818,Z1818⟩,⟨Z2795,(R Z7071 u89 89),Z2795,Z2795⟩,⟨Z4154,Z7741,Z4154,Z4154⟩⟩,⟨⟨(R u21 Z1152 21),Z5428,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u99 Z2015 99),Z6224,(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z7214 u82 82),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,Z4482⟩⟩,⟨⟨⟨Z342,(R Z4888 u127 127),Z342,Z342⟩,⟨(R u32 Z1424 32),Z5648,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2248 48),(R Z6444 u83 83),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3395,(R Z7395 u75 75),Z3395,Z3395⟩⟩,⟨⟨Z618,(R Z5101 u127 127),Z618,Z618⟩,⟨(R u96 Z1600 96),Z5832,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2481 112),(R Z6917 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3861,(R Z7550 u82 82),Z3861,Z3861⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5258,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u68 Z1863 68),(R Z6106 u75 75),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2840,(R (R Z7096 u83 83) u89 89),Z2840,Z2840⟩,Z4230⟩,⟨⟨(R u32 Z1206 32),Z5462,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2064 112),(R Z6264 u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3068,Z7251,Z3068,Z3068⟩,Z4546⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z4682,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5501,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2122,Z6326,Z2122,Z2122⟩,⟨(R Z3153 u127 127),(R (R (R Z7307 u75 75) u82 82) u83 83),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨Z403,Z4929,Z403,Z403⟩,⟨(R u21 Z1480 21),Z5715,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2303,Z6556,Z2303,Z2303⟩,⟨Z3515,(R Z7422 u83 83),Z3515,Z3515⟩⟩,⟨⟨Z666,Z5161,Z666,Z666⟩,⟨(R u96 Z1650 96),Z5866,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2647,(R Z6985 u89 89),Z2647,Z2647⟩,⟨Z3982,(R Z7595 u83 83),Z3982,Z3982⟩⟩,⟨⟨(R Z1014 u4 4),Z5301,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1924,Z6154,Z1924,Z1924⟩,⟨Z2958,Z7149,Z2958,Z2958⟩,Z4362⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4751,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5551,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2164,(R Z6361 u82 82),Z2164,Z2164⟩,⟨Z3222,(R (R Z7329 u75 75) u83 83),Z3222,Z3222⟩⟩,⟨⟨Z492,Z5045,Z492,Z492⟩,⟨(R u32 Z1521 32),(R Z5746 u127 127),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R (R Z2345 u110 110) u111 111),Z6648,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3656,Z7484,Z3656,Z3656⟩⟩,⟨⟨Z703,Z5197,Z703,Z703⟩,⟨Z1750,Z6030,Z1750,Z1750⟩,⟨(R u113 Z2719 113),(R (R Z7054 u75 75) u82 82),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z4082,(R Z7630 u83 83),Z4082,Z4082⟩⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z5408,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z6190 u89 89),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2992,(R Z7185 u75 75),Z2992,Z2992⟩,Z4426⟩⟩,⟨⟨⟨Z300,Z4804,Z300,Z300⟩,⟨Z1380,(R Z5597 u127 127),Z1380,Z1380⟩,⟨Z2193,(R (R Z6406 u83 83) u89 89),Z2193,Z2193⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7370 u75 75),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u3 Z530 3),Z5065,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u96 Z1560 96),Z5799,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2408 48),(R Z6885 u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3762,(R (R Z7519 u82 82) u89 89),Z3762,Z3762⟩⟩,⟨⟨Z743,Z5228,Z743,Z743⟩,⟨(R Z1844 u4 4),Z6070,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),Z7078,(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,⟨Z4182,Z7797,Z4182,Z4182⟩⟩,⟨⟨(R u21 Z1163 21),Z5434,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R Z2027 u111 111),(R Z6234 u75 75),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z3028,(R Z7220 u83 83),Z3028,Z3028⟩,Z4498⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4901,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1431 32),(R Z5662 u127 127),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2255 48),(R Z6501 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3433,(R (R Z7400 u82 82) u89 89),Z3433,Z3433⟩⟩,⟨⟨Z634,Z5120,Z634,Z634⟩,⟨(R u96 Z1606 96),(R Z5836 u127 127),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2485 112),(R (R Z6946 u82 82) u83 83),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3873,(R Z7562 u82 82),Z3873,Z3873⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5262,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z6112,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u54 Z2853 54),(R Z7101 u83 83),(R u54 Z2853 54),(R u54 Z2853 54)⟩,Z4246⟩,⟨⟨(R u32 Z1215 32),Z5473,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2071 112),(R Z6280 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3080,Z7266,Z3080,Z3080⟩,Z4574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4606,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1229 96),Z5479,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2083,(R Z6292 u75 75),Z2083,Z2083⟩,⟨Z3104,(R (R Z7293 u75 75) u82 82),Z3104,Z3104⟩⟩,⟨⟨(R Z375 u4 4),Z4910,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u96 Z1446 96),(R Z5692 u127 127),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2273 112),(R Z6512 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3451,(R Z7408 u82 82),Z3451,Z3451⟩⟩,⟨⟨Z648,Z5138,Z648,Z648⟩,⟨(R u32 Z1636 32),(R Z5849 u127 127),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2515 113),(R Z6953 u82 82),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3878,(R (R Z7581 u83 83) u89 89),Z3878,Z3878⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R Z5267 u127 127),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1900,(R Z6125 u89 89),Z1900,Z1900⟩,⟨(R Z2890 u118 118),(R Z7118 u89 89),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z4302⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4722,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1314,Z5506,Z1314,Z1314⟩,⟨(R Z2134 u97 97),Z6340,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3158,(R (R Z7314 u75 75) u82 82),Z3158,Z3158⟩⟩,⟨⟨Z459,Z4955,Z459,Z459⟩,⟨Z1489,Z5723,Z1489,Z1489⟩,⟨Z2313,Z6568,Z2313,Z2313⟩,⟨Z3589,(R Z7440 u89 89),Z3589,Z3589⟩⟩,⟨⟨Z671,(R Z5177 u127 127),Z671,Z671⟩,⟨(R u96 Z1655 96),(R Z5871 u127 127),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2668,(R Z7039 u82 82),Z2668,Z2668⟩,⟨Z4006,(R Z7610 u83 83),Z4006,Z4006⟩⟩,⟨⟨(R u21 Z1044 21),Z5307,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u54 Z1934 54),Z6166,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7167,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,Z4382⟩⟩,⟨⟨⟨Z282,(R Z4767 u127 127),Z282,Z282⟩,⟨Z1360,Z5563,Z1360,Z1360⟩,⟨Z2172,(R Z6370 u82 82),Z2172,Z2172⟩,⟨Z3232,(R (R Z7346 u75 75) u89 89),Z3232,Z3232⟩⟩,⟨⟨(R Z506 u66 66),Z5054,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u32 Z1532 32),(R Z5751 u127 127),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2352 48),Z6670,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3707,(R (R Z7494 u82 82) u83 83),Z3707,Z3707⟩⟩,⟨⟨(R Z721 u110 110),Z5212,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6040 u75 75),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u54 Z2750 54),(R Z7061 u75 75),(R u54 Z2750 54),(R u54 Z2750 54)⟩,⟨Z4122,(R Z7710 u89 89),Z4122,Z4122⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5415,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R Z2002 u35 35),Z6202,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z2997,Z7194,Z2997,Z2997⟩,Z4450⟩⟩,⟨⟨⟨(R u3 Z319 3),Z4831,(R u3 Z319 3),(R u3 Z319 3)⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),Z5621,(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨Z2218,(R Z6412 u83 83),Z2218,Z2218⟩,⟨Z3337,(R Z7377 u75 75),Z3337,Z3337⟩⟩,⟨⟨Z581,Z5070,Z581,Z581⟩,⟨(R u32 Z1576 32),Z5809,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2458 48),Z6897,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3829,(R Z7540 u82 82),Z3829,Z3829⟩⟩,⟨⟨(R Z771 u75 75),Z5240,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u99 Z1850 99),Z6090,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2823,(R (R Z7084 u82 82) u89 89),Z2823,Z2823⟩,⟨Z4202,Z7851,Z4202,Z4202⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z5442 u127 127),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u48 Z2041 48),(R (R Z6244 u75 75) u83 83),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3049 u115 115),(R Z7226 u83 83),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4518⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z4630,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u96 Z1238 96),Z5489,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z6306 u89 89),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3115,(R Z7299 u75 75),Z3115,Z3115⟩⟩,⟨⟨(R u68 Z380 68),(R Z4920 u127 127),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u96 Z1456 96),(R Z5701 u127 127),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2280 112),(R Z6528 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3456,(R Z7413 u83 83),Z3456,Z3456⟩⟩,⟨⟨Z653,Z5143,Z653,Z653⟩,⟨(R u96 Z1643 96),Z5858,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2550 113),(R Z6961 u83 83),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3882,(R (R Z7586 u83 83) u89 89),Z3882,Z3882⟩⟩,⟨⟨(R u3 Z942 3),Z5287,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1907,Z6130,Z1907,Z1907⟩,⟨(R u113 Z2924 113),(R Z7124 u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4326⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4734,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1321,Z5529,Z1321,Z1321⟩,⟨Z2140,(R (R Z6349 u82 82) u83 83),Z2140,Z2140⟩,⟨(R u54 Z3175 54),(R (R Z7319 u75 75) u82 82),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z478,Z4996,Z478,Z478⟩,⟨(R (R Z1514 u85 85) u89 89),Z5733,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2338,Z6616,Z2338,Z2338⟩,⟨Z3616,Z7449,Z3616,Z3616⟩⟩,⟨⟨Z679,Z5185,Z679,Z679⟩,⟨Z1712,Z5914,Z1712,Z1712⟩,⟨Z2673,Z7046,Z2673,Z2673⟩,⟨(R Z4046 u127 127),(R Z7615 u83 83),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R Z5312 u127 127),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u54 Z1943 54),Z6174,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2979,(R (R Z7175 u75 75) u83 83),Z2979,Z2979⟩,Z4398⟩⟩,⟨⟨⟨Z289,Z4771,Z289,Z289⟩,⟨Z1369,Z5582,Z1369,Z1369⟩,⟨Z2182,(R Z6380 u82 82),Z2182,Z2182⟩,⟨Z3236,(R (R Z7352 u75 75) u89 89),Z3236,Z3236⟩⟩,⟨⟨(R Z511 u66 66),Z5058,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1547 96),Z5779,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2362 48),Z6698,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3733,(R (R Z7499 u82 82) u83 83),Z3733,Z3733⟩⟩,⟨⟨Z736,Z5218,Z736,Z736⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R Z6046 u82 82),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R Z7067 u75 75),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩,⟨Z4142,(R Z7715 u89 89),Z4142,Z4142⟩⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z5423,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R u99 Z2009 99),Z6210,(R u99 Z2009 99),(R u99 Z2009 99)⟩,⟨Z3006,(R Z7208 u82 82),Z3006,Z3006⟩,Z4470⟩⟩,⟨⟨⟨Z334,Z4854,Z334,Z334⟩,⟨(R u32 Z1414 32),Z5643,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2242,(R Z6433 u83 83),Z2242,Z2242⟩,⟨Z3392,(R Z7385 u75 75),Z3392,Z3392⟩⟩,⟨⟨(R u68 Z605 68),Z5093,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u32 Z1581 32),Z5814,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2467 48),(R Z6904 u83 83),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3858,(R Z7545 u82 82),Z3858,Z3858⟩⟩,⟨⟨(R (R Z775 u75 75) u111 111),Z5254,(R (R Z775 u75 75) u111 111),(R (R Z775 u75 75) u111 111)⟩,⟨Z1856,Z6101,Z1856,Z1856⟩,⟨(R Z2836 u115 115),(R Z7089 u82 82),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z4218⟩,⟨⟨(R Z1199 u83 83),Z5459,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R u48 Z2050 48),(R Z6254 u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3054,(R Z7244 u89 89),Z3054,Z3054⟩,Z4534⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z4662,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u96 Z1245 96),Z5496,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2115,Z6318,Z2115,Z2115⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z7304 u75 75),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u68 Z391 68),Z4924,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u21 Z1471 21),(R Z5706 u127 127),(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u112 Z2287 112),Z6542,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3465,(R Z7419 u83 83),Z3465,Z3465⟩⟩,⟨⟨Z660,(R Z5147 u127 127),Z660,Z660⟩,⟨(R u96 Z1647 96),Z5863,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2628,(R Z6968 u83 83),Z2628,Z2628⟩,⟨Z3886,(R Z7591 u83 83),Z3886,Z3886⟩⟩,⟨⟨Z989,Z5293,Z989,Z989⟩,⟨(R Z1920 u97 97),Z6142,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u113 Z2936 113),Z7133,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4342⟩⟩,⟨⟨⟨Z262,Z4742,Z262,Z262⟩,⟨Z1333,Z5538,Z1333,Z1333⟩,⟨Z2156,(R (R Z6357 u82 82) u89 89),Z2156,Z2156⟩,⟨(R Z3206 u118 118),(R (R Z7325 u75 75) u83 83),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z488,Z5007,Z488,Z488⟩,⟨(R (R Z1518 u85 85) u89 89),Z5743,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R (R Z2342 u110 110) u111 111),Z6632,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3620,Z7465,Z3620,Z3620⟩⟩,⟨⟨Z695,(R Z5191 u127 127),Z695,Z695⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z5946,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R Z2678 u115 115),Z7051,(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z4066,(R Z7627 u83 83),Z4066,Z4066⟩⟩,⟨⟨(R u21 Z1101 21),(R Z5372 u127 127),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z6180 u82 82),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2989,(R Z7181 u75 75),Z2989,Z2989⟩,Z4414⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4783 u127 127),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1375,(R Z5586 u127 127),Z1375,Z1375⟩,⟨(R Z2188 u110 110),(R Z6398 u82 82),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7359 u75 75),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u3 Z520 3),Z5062,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u96 Z1557 96),(R Z5788 u127 127),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2404 48),Z6710,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3759,(R (R Z7515 u82 82) u89 89),Z3759,Z3759⟩⟩,⟨⟨Z740,Z5225,Z740,Z740⟩,⟨(R Z1839 u35 35),Z6061,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨Z2796,Z7072,Z2796,Z2796⟩,⟨Z4162,Z7747,Z4162,Z4162⟩⟩,⟨⟨(R u21 Z1159 21),Z5429,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u99 Z2016 99),Z6228,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R Z7216 u83 83) u89 89),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,Z4486⟩⟩,⟨⟨⟨Z346,Z4898,Z346,Z346⟩,⟨(R u32 Z1425 32),(R Z5649 u127 127),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2249 48),(R Z6448 u83 83),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3397,(R Z7396 u75 75),Z3397,Z3397⟩⟩,⟨⟨Z621,Z5104,Z621,Z621⟩,⟨(R u96 Z1601 96),Z5833,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2482 112),(R (R Z6918 u75 75) u82 82),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3862,(R Z7551 u82 82),Z3862,Z3862⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5259,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u68 Z1864 68),(R Z6108 u75 75),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u54 Z2841 54),(R Z7097 u83 83),(R u54 Z2841 54),(R u54 Z2841 54)⟩,Z4234⟩,⟨⟨(R u32 Z1209 32),(R Z5463 u127 127),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2065 112),(R Z6266 u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3075,Z7253,Z3075,Z3075⟩,(R Z4550 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),(R Z4690 u127 127),(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z5502 u127 127),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2125,Z6328,Z2125,Z2125⟩,⟨(R Z3154 u127 127),(R (R (R Z7309 u75 75) u82 82) u89 89),(R Z3154 u127 127),(R Z3154 u127 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4932,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u21 Z1483 21),(R Z5716 u127 127),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2304,Z6558,Z2304,Z2304⟩,⟨Z3543,(R Z7434 u89 89),Z3543,Z3543⟩⟩,⟨⟨Z667,Z5163,Z667,Z667⟩,⟨(R u96 Z1651 96),(R Z5867 u127 127),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2648,(R Z6989 u89 89),Z2648,Z2648⟩,⟨Z3990,(R Z7596 u83 83),Z3990,Z3990⟩⟩,⟨⟨(R Z1015 u4 4),Z5303,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u54 Z1927 54),Z6156,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2959,Z7151,Z2959,Z2959⟩,(R Z4366 u127 127)⟩⟩,⟨⟨⟨Z275,Z4753,Z275,Z275⟩,⟨(R Z1356 u89 89),Z5555,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2165,(R Z6362 u82 82),Z2165,Z2165⟩,⟨Z3223,(R (R Z7330 u75 75) u83 83),Z3223,Z3223⟩⟩,⟨⟨Z495,Z5047,Z495,Z495⟩,⟨(R u32 Z1522 32),Z5747,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2346 u110 110),Z6652,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3658,Z7485,Z3658,Z3658⟩⟩,⟨⟨Z705,Z5203,Z705,Z705⟩,⟨Z1755,Z6032,Z1755,Z1755⟩,⟨(R u113 Z2724 113),(R (R Z7055 u75 75) u83 83),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z4086,(R Z7632 u83 83),Z4086,Z4086⟩⟩,⟨⟨(R u54 Z1113 54),Z5410,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z1977,(R Z6192 u89 89),Z1977,Z1977⟩,⟨Z2993,(R Z7186 u75 75),Z2993,Z2993⟩,Z4434⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4806,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨Z1385,Z5601,Z1385,Z1385⟩,⟨Z2201,(R (R Z6408 u83 83) u89 89),Z2201,Z2201⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7373 u75 75),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z531,Z5066,Z531,Z531⟩,⟨(R u96 Z1561 96),Z5800,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2409 48),Z6886,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3763,(R (R Z7521 u82 82) u89 89),Z3763,Z3763⟩⟩,⟨⟨Z745,Z5230,Z745,Z745⟩,⟨(R u99 Z1845 99),Z6074,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z7079,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,⟨(R Z4186 u127 127),Z7813,(R Z4186 u127 127),(R Z4186 u127 127)⟩⟩,⟨⟨(R u21 Z1164 21),Z5436,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2030,(R (R Z6237 u75 75) u82 82),Z2030,Z2030⟩,⟨Z3035,(R Z7221 u83 83),Z3035,Z3035⟩,Z4502⟩⟩,⟨⟨⟨(R Z351 u67 67),(R Z4903 u127 127),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1432 32),(R Z5671 u127 127),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2259 48),(R Z6502 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3434,(R Z7403 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5122,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R Z1624 u127 127),(R Z5837 u127 127),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),(R (R Z6948 u82 82) u89 89),(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,⟨Z3874,(R Z7563 u82 82),Z3874,Z3874⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5263,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z6113 u82 82),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2865,(R Z7103 u83 83),Z2865,Z2865⟩,Z4258⟩,⟨⟨(R u32 Z1216 32),Z5475,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2073 112),(R Z6282 u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3081,Z7269,Z3081,Z3081⟩,Z4578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z4610,(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,⟨(R u96 Z1232 96),(R Z5480 u127 127),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2084,(R Z6293 u82 82),Z2084,Z2084⟩,⟨Z3105,(R (R Z7294 u75 75) u83 83),Z3105,Z3105⟩⟩,⟨⟨Z377,Z4912,Z377,Z377⟩,⟨(R u96 Z1450 96),Z5696,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2274 112),(R Z6520 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3452,(R Z7409 u82 82),Z3452,Z3452⟩⟩,⟨⟨Z650,Z5139,Z650,Z650⟩,⟨(R u32 Z1637 32),Z5850,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u113 Z2517 113),(R Z6955 u82 82),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3879,(R (R Z7582 u83 83) u89 89),Z3879,Z3879⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5272,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1901,(R Z6126 u89 89),Z1901,Z1901⟩,⟨Z2891,(R Z7120 u89 89),Z2891,Z2891⟩,Z4314⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4726 u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1315,(R Z5507 u127 127),Z1315,Z1315⟩,⟨(R Z2135 u97 97),Z6344,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u54 Z3163 54),(R (R Z7316 u75 75) u82 82),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨Z471,Z4957,Z471,Z471⟩,⟨Z1502,Z5727,Z1502,Z1502⟩,⟨Z2314,Z6604,Z2314,Z2314⟩,⟨Z3596,(R Z7441 u89 89),Z3596,Z3596⟩⟩,⟨⟨Z676,Z5179,Z676,Z676⟩,⟨(R u96 Z1656 96),(R Z5872 u127 127),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2670,(R Z7040 u83 83),Z2670,Z2670⟩,⟨Z4014,(R Z7611 u83 83),Z4014,Z4014⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5308,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨(R u54 Z1936 54),Z6168,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7169,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,Z4386⟩⟩,⟨⟨⟨Z283,Z4768,Z283,Z283⟩,⟨Z1362,Z5564,Z1362,Z1362⟩,⟨Z2176,(R Z6372 u82 82),Z2176,Z2176⟩,⟨Z3233,(R (R Z7349 u75 75) u89 89),Z3233,Z3233⟩⟩,⟨⟨(R Z507 u66 66),(R Z5055 u127 127),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u32 Z1533 32),(R Z5752 u127 127),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2359 48),Z6672,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3708,(R (R Z7495 u82 82) u83 83),Z3708,Z3708⟩⟩,⟨⟨(R Z723 u110 110),Z5213,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R (R Z1763 u66 66) u97 97),Z6042,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u54 Z2754 54),(R Z7064 u75 75),(R u54 Z2754 54),(R u54 Z2754 54)⟩,⟨Z4130,(R Z7711 u89 89),Z4130,Z4130⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R Z5417 u127 127),(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u99 Z2004 99),Z6203,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨Z2998,(R (R Z7202 u82 82) u83 83),Z2998,Z2998⟩,Z4458⟩⟩,⟨⟨⟨Z320,(R Z4848 u127 127),Z320,Z320⟩,⟨(R (R Z1411 u75 75) u83 83),Z5623,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨(R u99 Z2223 99),(R Z6420 u83 83),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3339,(R Z7380 u75 75),Z3339,Z3339⟩⟩,⟨⟨Z588,Z5071,Z588,Z588⟩,⟨(R u32 Z1577 32),Z5811,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2460 48),Z6898,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3830,(R Z7542 u82 82),Z3830,Z3830⟩⟩,⟨⟨(R (R Z772 u75 75) u111 111),Z5242,(R (R Z772 u75 75) u111 111),(R (R Z772 u75 75) u111 111)⟩,⟨(R u99 (R u68 Z1851 68) 99),Z6096,(R u99 (R u68 Z1851 68) 99),(R u99 (R u68 Z1851 68) 99)⟩,⟨Z2829,(R Z7085 u82 82),Z2829,Z2829⟩,Z4206⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z5453 u127 127),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u48 Z2045 48),(R (R Z6250 u75 75) u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3050 u115 115) u127 127),(R Z7240 u89 89),(R (R Z3050 u115 115) u127 127),(R (R Z3050 u115 115) u127 127)⟩,Z4522⟩⟩⟩,⟨⟨⟨⟨(R (R (R u3 Z113 3) u4 4) u35 35),Z4634,(R (R (R u3 Z113 3) u4 4) u35 35),(R (R (R u3 Z113 3) u4 4) u35 35)⟩,⟨(R u96 Z1241 96),Z5491,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z6308 u89 89),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3121,(R Z7300 u75 75),Z3121,Z3121⟩⟩,⟨⟨Z383,Z4921,Z383,Z383⟩,⟨(R u96 Z1457 96),Z5702,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2281 112),(R Z6530 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3458,(R Z7415 u83 83),Z3458,Z3458⟩⟩,⟨⟨Z654,Z5144,Z654,Z654⟩,⟨(R u96 Z1644 96),(R Z5859 u127 127),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2551 113),(R Z6963 u83 83),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3883,(R (R Z7587 u83 83) u89 89),Z3883,Z3883⟩⟩,⟨⟨(R u3 Z944 3),Z5288,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z1911,Z6132,Z1911,Z1911⟩,⟨(R u113 Z2927 113),(R Z7125 u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4330⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4736,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1322,(R Z5531 u127 127),Z1322,Z1322⟩,⟨Z2144,(R (R Z6350 u82 82) u83 83),Z2144,Z2144⟩,⟨(R u54 Z3176 54),(R (R (R Z7321 u75 75) u83 83) u89 89),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5000,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R Z1515 u89 89),Z5734,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2339,Z6620,Z2339,Z2339⟩,⟨Z3617,Z7452,Z3617,Z3617⟩⟩,⟨⟨Z680,(R Z5186 u127 127),Z680,Z680⟩,⟨Z1723,Z5922,Z1723,Z1723⟩,⟨Z2674,Z7047,Z2674,Z2674⟩,⟨Z4050,(R Z7617 u83 83),Z4050,Z4050⟩⟩,⟨⟨Z1095,(R Z5362 u127 127),Z1095,Z1095⟩,⟨Z1951,Z6176,Z1951,Z1951⟩,⟨Z2984,(R (R Z7177 u75 75) u89 89),Z2984,Z2984⟩,Z4402⟩⟩,⟨⟨⟨Z293,Z4773,Z293,Z293⟩,⟨Z1370,(R Z5583 u127 127),Z1370,Z1370⟩,⟨(R Z2183 u110 110),(R Z6388 u82 82),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3264,(R Z7354 u75 75),Z3264,Z3264⟩⟩,⟨⟨(R u3 Z517 3),Z5059,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u96 Z1548 96),Z5784,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2363 48),Z6700,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3735,(R (R Z7500 u82 82) u83 83),Z3735,Z3735⟩⟩,⟨⟨Z737,Z5220,Z737,Z737⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R Z6048 u82 82),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R Z7068 u82 82),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩,⟨Z4146,(R Z7717 u89 89),Z4146,Z4146⟩⟩,⟨⟨Z1148,Z5426,Z1148,Z1148⟩,⟨(R u99 Z2010 99),Z6212,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨Z3009,(R Z7211 u82 82),Z3009,Z3009⟩,Z4474⟩⟩,⟨⟨⟨Z335,(R Z4858 u127 127),Z335,Z335⟩,⟨(R u32 Z1419 32),Z5645,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2243 48),(R Z6436 u83 83),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3393,(R Z7392 u75 75),Z3393,Z3393⟩⟩,⟨⟨(R u68 Z606 68),Z5097,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u32 Z1582 32),(R Z5816 u127 127),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2469 48),(R Z6906 u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3859,(R Z7548 u82 82),Z3859,Z3859⟩⟩,⟨⟨Z777,Z5256,Z777,Z777⟩,⟨(R u68 Z1857 68),Z6102,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R Z2838 u115 115) u127 127),(R Z7091 u82 82),(R (R Z2838 u115 115) u127 127),(R (R Z2838 u115 115) u127 127)⟩,Z4222⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z5460,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u112 Z2058 112),(R Z6256 u75 75),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3060,(R Z7245 u89 89),Z3060,Z3060⟩,Z4538⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z4666,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u96 Z1247 96),(R Z5498 u127 127),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2116,Z6320,Z2116,Z2116⟩,⟨Z3150,(R Z7305 u75 75),Z3150,Z3150⟩⟩,⟨⟨(R u68 Z392 68),Z4926,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u21 Z1474 21),(R Z5707 u127 127),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2295,Z6544,Z2295,Z2295⟩,⟨Z3510,(R Z7420 u83 83),Z3510,Z3510⟩⟩,⟨⟨Z663,(R Z5156 u127 127),Z663,Z663⟩,⟨(R u96 Z1648 96),Z5864,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2645,(R Z6969 u83 83),Z2645,Z2645⟩,⟨Z3974,(R Z7593 u83 83),Z3974,Z3974⟩⟩,⟨⟨Z993,Z5298,Z993,Z993⟩,⟨(R Z1922 u97 97),Z6144,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R Z2942 u89 89),Z7145,(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z4354⟩⟩,⟨⟨⟨Z263,Z4744,Z263,Z263⟩,⟨Z1349,Z5540,Z1349,Z1349⟩,⟨Z2159,(R (R Z6359 u82 82) u89 89),Z2159,Z2159⟩,⟨(R (R Z3208 u110 110) u118 118),(R (R Z7326 u75 75) u83 83),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨Z489,Z5025,Z489,Z489⟩,⟨Z1519,Z5744,Z1519,Z1519⟩,⟨(R (R Z2343 u110 110) u111 111),Z6640,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3652,Z7466,Z3652,Z3652⟩⟩,⟨⟨Z697,(R Z5192 u127 127),Z697,Z697⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z5950,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R Z2679 u115 115),Z7052,(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z4070,(R Z7628 u83 83),Z4070,Z4070⟩⟩,⟨⟨(R u54 (R u21 Z1102 21) 54),Z5386,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨(R Z1972 u110 110),(R Z6182 u83 83),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2990,(R Z7182 u75 75),Z2990,Z2990⟩,(R Z4418 u127 127)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4800,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1376,Z5592,Z1376,Z1376⟩,⟨Z2189,(R Z6400 u82 82),Z2189,Z2189⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7360 u75 75),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z522,Z5063,Z522,Z522⟩,⟨(R u96 Z1558 96),Z5792,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2405 48),Z6712,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3760,(R (R Z7516 u82 82) u89 89),Z3760,Z3760⟩⟩,⟨⟨Z741,Z5226,Z741,Z741⟩,⟨(R (R Z1840 u4 4) u35 35),Z6062,(R (R Z1840 u4 4) u35 35),(R (R Z1840 u4 4) u35 35)⟩,⟨Z2797,Z7075,Z2797,Z2797⟩,⟨Z4170,Z7753,Z4170,Z4170⟩⟩,⟨⟨(R u21 Z1160 21),(R Z5430 u127 127),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2019,Z6230,Z2019,Z2019⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z7217 u83 83),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,Z4490⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4899,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1426 32),(R Z5652 u127 127),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2253 48),(R Z6494 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3399,(R Z7397 u75 75),Z3399,Z3399⟩⟩,⟨⟨Z622,Z5110,Z622,Z622⟩,⟨(R u96 Z1603 96),(R Z5834 u127 127),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2483 112),(R Z6933 u83 83),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3863,(R Z7556 u82 82),Z3863,Z3863⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5260,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1871,Z6110,Z1871,Z1871⟩,⟨(R u54 Z2843 54),(R Z7099 u83 83),(R u54 Z2843 54),(R u54 Z2843 54)⟩,Z4238⟩,⟨⟨(R u32 Z1210 32),Z5470,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2067 112),(R Z6268 u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3077,Z7254,Z3077,Z3077⟩,Z4558⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z4710,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5503,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R Z2130 u97 97),Z6334,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R Z3155 u127 127),(R (R Z7310 u75 75) u82 82),(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4933,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u21 Z1484 21),Z5718,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2306,Z6560,Z2306,Z2306⟩,⟨Z3564,(R Z7436 u89 89),Z3564,Z3564⟩⟩,⟨⟨Z668,Z5167,Z668,Z668⟩,⟨(R u96 Z1652 96),(R Z5868 u127 127),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z6997,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z3994,(R Z7605 u83 83),Z3994,Z3994⟩⟩,⟨⟨(R u68 Z1034 68),Z5304,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u54 Z1930 54),Z6158,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2962,Z7154,Z2962,Z2962⟩,Z4370⟩⟩,⟨⟨⟨Z276,Z4757,Z276,Z276⟩,⟨(R (R Z1357 u82 82) u89 89),Z5557,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2166,(R Z6363 u82 82),Z2166,Z2166⟩,⟨Z3225,(R (R Z7331 u75 75) u83 83),Z3225,Z3225⟩⟩,⟨⟨Z497,(R Z5050 u127 127),Z497,Z497⟩,⟨(R u32 Z1523 32),Z5748,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2349 48),Z6660,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3660,(R (R (R Z7490 u82 82) u83 83) u89 89),Z3660,Z3660⟩⟩,⟨⟨Z718,Z5208,Z718,Z718⟩,⟨(R Z1759 u97 97),Z6034,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R (R Z2731 u85 85) u118 118),(R (R Z7057 u75 75) u89 89),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,⟨Z4094,(R Z7705 u89 89),Z4094,Z4094⟩⟩,⟨⟨(R u54 Z1114 54),(R Z5411 u127 127),(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1980,Z6194,Z1980,Z1980⟩,⟨Z2994,(R Z7188 u82 82),Z2994,Z2994⟩,Z4438⟩⟩,⟨⟨⟨Z308,Z4808,Z308,Z308⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),Z5602,(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨Z2205,(R Z6409 u83 83),Z2205,Z2205⟩,⟨Z3331,(R Z7374 u75 75),Z3331,Z3331⟩⟩,⟨⟨(R u3 Z532 3),Z5067,(R u3 Z532 3),(R u3 Z532 3)⟩,⟨Z1572,Z5803,Z1572,Z1572⟩,⟨(R u48 Z2410 48),(R Z6887 u82 82),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3764,(R Z7524 u82 82),Z3764,Z3764⟩⟩,⟨⟨Z748,Z5231,Z748,Z748⟩,⟨(R u99 Z1846 99),Z6076,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z7080,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,⟨Z4190,Z7815,Z4190,Z4190⟩⟩,⟨⟨Z1167,Z5439,Z1167,Z1167⟩,⟨(R u48 Z2032 48),(R (R Z6238 u75 75) u82 82),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3041,(R Z7223 u83 83),Z3041,Z3041⟩,Z4506⟩⟩,⟨⟨⟨(R Z352 u67 67),Z4904,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1440 96),(R Z5679 u127 127),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2260 48),(R Z6504 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3436,(R Z7404 u82 82),Z3436,Z3436⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5125,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1628 32),(R Z5846 u127 127),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2507 113),(R Z6949 u82 82),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3875,(R Z7566 u82 82),Z3875,Z3875⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5264,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z6114 u82 82),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2872,(R Z7104 u83 83),Z2872,Z2872⟩,Z4270⟩,⟨⟨(R u32 Z1218 32),Z5476,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2074 112),(R Z6284 u75 75),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3094,Z7270,Z3094,Z3094⟩,(R Z4586 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28841 ok28841)
