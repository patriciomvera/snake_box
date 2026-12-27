import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s41428 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3391773) (lf 9224281854147646013476) (lf 1106053)) (node (lf 8560118005452542083208) (lf 9150296715071022415900) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 120410416455883) (lf 9150485880549023481910) (lf 120410416455883) (lf 120410416455883)) (node (lf 1108016365787996326) (lf 1157560357318737988) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 112711552868493) (lf 3244363) (lf 9076897073632771997770) (lf 112711552868493)) (node (lf 1491124) (lf 9297978755151535980574) (lf 1491124) (lf 1491124)) (node (lf 14027448525) (lf 8855419052257054507084) (lf 14027448525) (lf 14027448525)) (node (lf 7584210993) (lf 7453223270889304653832) (lf 7584210993) (lf 7584210993))) (node (node (lf 10330573028833030774792) (lf 3449251) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 67624193450011) (lf 7896134297435675148328) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973385289) (lf 1071945231127920648) (lf 5973385289) (lf 5973385289)) (node (lf 140204310192311) (lf 8560172032700990390284) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 160532187676709) (lf 6715389541134645952528) (lf 160532187676709) (lf 160532187676709)) (node (lf 2105533) (lf 9298239971626505338924) (lf 2105533) (lf 2105533)) (node (lf 16980353237) (lf 909811795781828634) (lf 16980353237) (lf 16980353237)) (node (lf 2089087) (lf 7231862351899992031258) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221798021) (lf 3260711) (lf 7453367402570055188518) (lf 13221798021)) (node (lf 97318390243469) (lf 8855220867485170778140) (lf 97318390243469) (lf 97318390243469)) (node (lf 6241755211) (lf 8855364999165921312826) (lf 6241755211) (lf 6241755211)) (node (lf 136904835670185) (lf 1157559258746617938) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1187857) (lf 3539291) (lf 1187857) (lf 1187857)) (node (lf 16443154597) (lf 8855364983772758523934) (lf 16443154597) (lf 16443154597)) (node (lf 7718215763) (lf 9298276019115222040654) (lf 7718215763) (lf 7718215763)) (node (lf 2007157) (lf 7748542312855034740744) (lf 2007157) (lf 2007157))) (node (node (lf 87421711769739) (lf 3441023) (lf 87421711769739) (lf 87421711769739)) (node (lf 4094074909) (lf 9372080988917983051816) (lf 4094074909) (lf 4094074909)) (node (lf 51133398278219) (lf 945844441829752844) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554793) (lf 1098962979258581006) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1324087980348211239) (lf 7379517363785671557136) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 178126521466949) (lf 9297996778346138517550) (lf 178126521466949) (lf 178126521466949)) (node (lf 17114587355) (lf 1125984577425514522) (lf 17114587355) (lf 17114587355)) (node (lf 9445881521099197104318) (lf 7453367395972985421850) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 110510650499205) (lf 3424565) (lf 9076743931454231822374) (lf 110510650499205)) (node (lf 61026049777679) (lf 9298140883638609985564) (lf 61026049777679) (lf 61026049777679)) (node (lf 990904631520952460) (lf 7600977402648716738632) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 200119438671916) (lf 1157562559697469558) (lf 200119438671916) (lf 200119438671916))) (node (node (lf 679963) (lf 3178857) (lf 679963) (lf 679963)) (node (lf 12416639143) (lf 8043555127638289121320) (lf 12416639143) (lf 12416639143)) (node (lf 64327672045637) (lf 9372026973210245202010) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028021) (lf 693631310173945868) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10478164998020239958042) (lf 927848737836482614) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4228341807) (lf 8043618180232095678508) (lf 4228341807) (lf 4228341807)) (node (lf 138003542139083) (lf 107762944606222) (lf 138003542139083) (lf 138003542139083)) (node (lf 69827243499579) (lf 1071947978161569806) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1035927981531652230) (lf 9371873810140984098832) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 21878128712) (lf 9150539919346505515054) (lf 21878128712) (lf 21878128712)) (node (lf 1826977) (lf 1157555957124677668) (lf 1826977) (lf 1826977)) (node (lf 3416479) (lf 9076743924857162055706) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1155085) (lf 3178821) (lf 8781596042767016542276) (lf 1155085)) (node (lf 7583703081) (lf 8043555122140730982430) (lf 7583703081) (lf 7583703081)) (node (lf 122059751022794) (lf 9150566955237920948296) (lf 122059751022794) (lf 122059751022794)) (node (lf 132507191861423) (lf 1071931485486956552) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 12282224793) (lf 3375473) (lf 12282224793) (lf 12282224793)) (node (lf 8120639529) (lf 9150422822457658785832) (lf 8120639529) (lf 8120639529)) (node (lf 16443416773) (lf 1157502079175065608) (lf 16443416773) (lf 16443416773)) (node (lf 66528440377399) (lf 9076491715581447454732) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 999903581619609754) (lf 7895909104260166680592) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 12819226783) (lf 8855364991469339918380) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956382669815962) (lf 135250735710222) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1144052860663316666) (lf 1044950569250865166) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 128104447402149) (lf 7600842268271616311320) (lf 128104447402149) (lf 128104447402149)) (node (lf 119310502109321) (lf 8043618184630142189620) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892547) (lf 1157559255793827878) (lf 1892547) (lf 1892547)) (node (lf 3293455) (lf 8781397866791225835556) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1597575) (lf 3522845) (lf 9076743930354720194596) (lf 1597575)) (node (lf 163831125229612) (lf 6420241642551826022428) (lf 163831125229612) (lf 163831125229612)) (node (lf 120410282221707) (lf 7896134305132256542774) (lf 120410282221707) (lf 120410282221707)) (node (lf 62129453998121) (lf 1044946175029739594) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7526974222789667537028) (lf 3195219) (lf 9003056058540317540434) (lf 7526974222789667537028)) (node (lf 64325255864357) (lf 7600896314765679738910) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027432137) (lf 9372026965513663807564) (lf 14027432137) (lf 14027432137)) (node (lf 132507192074417) (lf 9002749773083725561864) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14563877001) (lf 3187075) (lf 14563877001) (lf 14563877001)) (node (lf 16845873339) (lf 9298113868637915480104) (lf 16845873339) (lf 16845873339)) (node (lf 5973286937) (lf 1125988426656464904) (lf 5973286937) (lf 5973286937)) (node (lf 1144050661371592886) (lf 9002956940865608237068) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 125906229469349) (lf 7895981161854204739600) (lf 125906229469349) (lf 125906229469349)) (node (lf 1450145) (lf 9372080991117006307372) (lf 1450145) (lf 1450145)) (node (lf 16980353181) (lf 945840592800858138) (lf 16980353181) (lf 16980353181)) (node (lf 69826975227967) (lf 8781388854094412939290) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 1122313) (lf 3457321) (lf 9002893904764476096550) (lf 1122313)) (node (lf 96768634421388) (lf 8043618171436002656284) (lf 96768634421388) (lf 96768634421388)) (node (lf 6241755149) (lf 8855392020763685584954) (lf 6241755149) (lf 6241755149)) (node (lf 9150634525732254580904) (lf 1157555961688080488) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 26939175854089) (lf 3408225) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685058213) (lf 8855419026968287068190) (lf 12685058213) (lf 12685058213)) (node (lf 7718264915) (lf 9150666041026793046100) (lf 7718264915) (lf 7718264915)) (node (lf 68727329415253) (lf 9076707886164538376200) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 120409073885339) (lf 927848735823216664) (lf 120409073885339) (lf 120409073885339)) (node (lf 8389107741) (lf 7600842279266732589100) (lf 8389107741) (lf 8389107741)) (node (lf 67626341195851) (lf 1157555955514064908) (lf 67626341195851) (lf 67626341195851)) (node (lf 9445854497302812229816) (lf 882795691481792526) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 161631833538599) (lf 7896044212248988041232) (lf 161631833538599) (lf 161631833538599)) (node (lf 125908377215173) (lf 9150485876150976970798) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967038111) (lf 747687708901818404) (lf 14967038111) (lf 14967038111)) (node (lf 1056893) (lf 9002893898167406329882) (lf 1056893) (lf 1056893)))) (node (node (node (lf 110512261177481) (lf 3391803) (lf 9076843010646034153510) (lf 110512261177481)) (node (lf 104465417232550) (lf 9372026939125384740892) (lf 104465417232550) (lf 104465417232550)) (node (lf 5436465167) (lf 9371864833728054919240) (lf 5436465167) (lf 5436465167)) (node (lf 69826572574799) (lf 7231754255613330292744) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12147957893) (lf 3178861) (lf 12147957893) (lf 12147957893)) (node (lf 1499303) (lf 7379481348182792060968) (lf 1499303) (lf 1499303)) (node (lf 119311307530437) (lf 9298276037806919712880) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664461493) (lf 945832893064790028) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12684861595) (lf 1144027568137027662) (lf 12684861595) (lf 12684861595)) (node (lf 4228309023) (lf 7896107278036934131756) (lf 4228309023) (lf 4228309023)) (node (lf 138003676356819) (lf 111059332055054) (lf 138003676356819) (lf 138003676356819)) (node (lf 13946297033705831219258) (lf 909834881834975246) (lf 13946297033705831219258) (lf 13946297033705831219258))) (node (node (lf 22542605918217) (lf 9372080975723843518480) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436416069) (lf 9298122879135705120814) (lf 5436416069) (lf 5436416069)) (node (lf 1810593) (lf 1157562554194542628) (lf 1810593) (lf 1810593)) (node (lf 3547567) (lf 9076843004048964386842) (lf 3547567) (lf 3547567)))) (node (node (node (lf 42334217805837) (lf 3293509) (lf 8781695121958818873412) (lf 42334217805837)) (node (lf 11879702673) (lf 6715398556030482104350) (lf 11879702673) (lf 11879702673)) (node (lf 130856783569098) (lf 9372026963314640552008) (lf 130856783569098) (lf 130856783569098)) (node (lf 140203773452463) (lf 6051225685288554807304) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429905049) (lf 3506545) (lf 14429905049) (lf 14429905049)) (node (lf 12416639129) (lf 7600959370658021179432) (lf 12416639129) (lf 12416639129)) (node (lf 6376054867) (lf 693629111620550664) (lf 6376054867) (lf 6376054867)) (node (lf 69826975260759) (lf 8781388846397831544844) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 270361) (lf 6420178585559972954128) (lf 270361) (lf 270361)) (node (lf 516145) (lf 8855392013067104190508) (lf 516145) (lf 516145)) (node (lf 8389369947) (lf 141304022384654) (lf 8389369947) (lf 8389369947)) (node (lf 8389615733) (lf 1126015363751493646) (lf 8389615733) (lf 8389615733))) (node (node (lf 128105521160359) (lf 8855419023669752184856) (lf 128105521160359) (lf 128105521160359)) (node (lf 1044953874766045380) (lf 9371864822732938641460) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 15638241477) (lf 1125991174965772326) (lf 15638241477) (lf 15638241477)) (node (lf 3440913) (lf 7453367401470543560740) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1122437) (lf 3178789) (lf 9076843009546522525732) (lf 1122437)) (node (lf 19998916654) (lf 9297933718055750565916) (lf 19998916654) (lf 19998916654)) (node (lf 8634058124478226456770) (lf 9298239977124063477814) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1621357445551554600) (lf 1107996569813041226) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 7527046286980976582788) (lf 3391829) (lf 9076870056433054236754) (lf 7527046286980976582788)) (node (lf 11363716799950966136868) (lf 9150422816960100646942) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027399313) (lf 8855392031758801862734) (lf 14027399313) (lf 14027399313)) (node (lf 1153054011731607728) (lf 7453232278088559411208) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 50029859676187) (lf 3342715) (lf 50029859676187) (lf 50029859676187)) (node (lf 138001528610971) (lf 8855419032465845207080) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711885015) (lf 725164211797442572) (lf 16711885015) (lf 16711885015)) (node (lf 66528440393833) (lf 9224470992137856385036) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 125906229436549) (lf 6715398548333900709904) (lf 125906229436549) (lf 125906229436549)) (node (lf 1614019) (lf 7600878309163263246382) (lf 1614019) (lf 1614019)) (node (lf 6376054863) (lf 1071945232335880218) (lf 6376054863) (lf 6376054863)) (node (lf 115457138711701987074490430) (lf 7231871359099246788634) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 40134926082057) (lf 3195179) (lf 8560199068592405823526) (lf 40134926082057)) (node (lf 1433647) (lf 9371783744745506291740) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 9298140900131284402234) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 1099009161767583854) (lf 16040943819) (lf 16040943819))) (node (node (lf 82209907429036952849072136) (lf 3514795) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65424767508519) (lf 9150666011339979096094) (lf 65424767508519) (lf 65424767508519)) (node (lf 117661972979906) (lf 9372081013107238862932) (lf 117661972979906) (lf 117661972979906)) (node (lf 68727597867061) (lf 9076743914961557405704) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 837756402579759242) (lf 878304192522305566) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 16980091067) (lf 9150368781461153497132) (lf 16980091067) (lf 16980091067)) (node (lf 67626072694811) (lf 1125988426924900364) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827377979507) (lf 1071946878649925646) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 100616656707719) (lf 7600959357463881646096) (lf 100616656707719) (lf 100616656707719)) (node (lf 125908377182341) (lf 9371864819434403758126) (lf 125908377182341) (lf 125908377182341)) (node (lf 761937) (lf 909817289648668705) (lf 761937) (lf 761937)) (node (lf 2105597) (lf 8560199061995336056858) (lf 2105597) (lf 2105597)))) (node (node (node (lf 7379454313395251101828) (lf 3350935) (lf 9224443984833743274022) (lf 7379454313395251101828)) (node (lf 1071961176731410598) (lf 6862945487022662680606) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 61028197556239) (lf 7896161336625625464904) (lf 61028197556239) (lf 61028197556239)) (node (lf 1648386740367253582) (lf 9224002615577585745928) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 14295474309) (lf 3342701) (lf 14295474309) (lf 14295474309)) (node (lf 16577388711) (lf 9297942731852075089960) (lf 16577388711) (lf 16577388711)) (node (lf 134705007206611) (lf 88521021857818) (lf 134705007206611) (lf 134705007206611)) (node (lf 1135043461982748852) (lf 6051225687487578062860) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 8117414157133615939724) (lf 1144052856904466556) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8523341855) (lf 7600977387255553949740) (lf 8523341855) (lf 8523341855)) (node (lf 120410684874907) (lf 127550328414222) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067163867) (lf 1098986069003108366) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 57727649128485) (lf 6420178589958019465240) (lf 57727649128485) (lf 57727649128485)) (node (lf 7047094345) (lf 9371927869829187059758) (lf 7047094345) (lf 7047094345)) (node (lf 2105553) (lf 1157536166049300518) (lf 2105553) (lf 2105553)) (node (lf 3293449) (lf 9224443978236673507354) (lf 3293449) (lf 3293449)))) (node (node (node (lf 86321394720907) (lf 3227975) (lf 8560235117180634153034) (lf 86321394720907)) (node (lf 16174686381) (lf 7895990176750040891422) (lf 16174686381) (lf 16174686381)) (node (lf 7583965263) (lf 8855365009061525962828) (lf 7583965263) (lf 7583965263)) (node (lf 9372026984762366017710) (lf 7748326140072920563720) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14429905031) (lf 3342709) (lf 14429905031) (lf 14429905031)) (node (lf 12416524441) (lf 8855337967672552390696) (lf 12416524441) (lf 12416524441)) (node (lf 14564384979) (lf 747686057956655112) (lf 14564384979) (lf 14564384979)) (node (lf 13798732086666477846614) (lf 7231871351402665394188) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 1319065) (lf 7600770206279531741200) (lf 1319065) (lf 1319065)) (node (lf 1564861) (lf 9150548925446248644652) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 747686059164614682) (lf 8389369933) (lf 8389369933)) (node (lf 8389566557) (lf 1126027458379579406) (lf 8389566557) (lf 8389566557))) (node (node (lf 101716168319113) (lf 6420178592157042720796) (lf 101716168319113) (lf 101716168319113)) (node (lf 1044953874766045320) (lf 8855419039062914973748) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 15369543845) (lf 945863684692525124) (lf 15369543845) (lf 15369543845)) (node (lf 3358995) (lf 9002893903664964468772) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 11074117765) (lf 3326245) (lf 9224443983734231646244) (lf 11074117765)) (node (lf 368677) (lf 7527055294175667142684) (lf 368677) (lf 368677)) (node (lf 8634058124478159274122) (lf 8043681238323460374586) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 128108608430249) (lf 1157552661676752978) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 43433863667727) (lf 3539285) (lf 9076897090125446414440) (lf 43433863667727)) (node (lf 12685058213) (lf 9150485867354883948574) (lf 12685058213) (lf 12685058213)) (node (lf 63227757764691) (lf 9371927887421373104206) (lf 63227757764691) (lf 63227757764691)) (node (lf 7852679251) (lf 9076545756577952743432) (lf 7852679251) (lf 7852679251))) (node (node (lf 3959676955) (lf 3441021) (lf 3959676955) (lf 3959676955)) (node (lf 4094124077) (lf 9298239969427482083368) (lf 4094124077) (lf 4094124077)) (node (lf 14564368537) (lf 882794047046451212) (lf 14564368537) (lf 14564368537)) (node (lf 66528306077785) (lf 909811792090447886) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1026919682362613892) (lf 7895990169053459496976) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 46734412161093) (lf 7600896323561772761134) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523603999) (lf 1107970178647597082) (lf 8523603999) (lf 8523603999)) (node (lf 140204578824383) (lf 8781397861293667696666) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 92918464454791) (lf 3326251) (lf 9224281855247157641254) (lf 92918464454791)) (node (lf 7449468967) (lf 8043744272225569259548) (lf 7449468967) (lf 7449468967)) (node (lf 990906280989769924) (lf 9372026955618059157562) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8389533741) (lf 1157560360539963508) (lf 8389533741) (lf 8389533741))) (node (node (lf 936836693155217544) (lf 3228003) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 11437512784544570728486) (lf 9372062969021915398174) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 48933972369477) (lf 9372062999808240975958) (lf 48933972369477) (lf 48933972369477)) (node (lf 13724936103172250681396) (lf 9224416946743304585224) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 981886983952621706) (lf 1080971123556745246) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12684992669) (lf 9371765739143089799212) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608357357895706) (lf 90170758299662) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732068411) (lf 882796790993436686) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 819750800968704134) (lf 9371864802941729341456) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8412670170696942895236) (lf 9150512897748741242926) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1827037) (lf 945846087204503585) (lf 1827037) (lf 1827037)) (node (lf 3219847) (lf 9224281848650087874586) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10403029131) (lf 3473729) (lf 7748542345840383574084) (lf 10403029131)) (node (lf 3288719377) (lf 6715389548831227346974) (lf 3288719377) (lf 3288719377)) (node (lf 100949364644900102929465358) (lf 8855401035659521736776) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735787) (lf 882780298318823432) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 116560313417880) (lf 3260783) (lf 116560313417880) (lf 116560313417880)) (node (lf 3825639465) (lf 9371765736944066543656) (lf 3825639465) (lf 3825639465)) (node (lf 16443416787) (lf 141303216980001) (lf 16443416787) (lf 16443416787)) (node (lf 9298276040562678857908) (lf 7748326142271943819276) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 52231030431771) (lf 6420169578360718196752) (lf 52231030431771) (lf 52231030431771)) (node (lf 17114325179) (lf 9150503889449974857772) (lf 17114325179) (lf 17114325179)) (node (lf 8191345281055680184474) (lf 141303216979982) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140204578660539) (lf 1044946171204288526) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 89464347826477860678565896) (lf 9297870665461944008728) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 99135754527527676485861384) (lf 9298276001523035996206) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1892581) (lf 1071947978161569825) (lf 1892581) (lf 1892581)) (node (lf 3293453) (lf 7231871364596804927524) (lf 3293453) (lf 3293453)))) (node (node (node (lf 112710479093899) (lf 3457353) (lf 9224317903835385970762) (lf 112710479093899)) (node (lf 8855234388183685070992) (lf 9297942726354516951070) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436448785) (lf 9298113888429124780108) (lf 5436448785) (lf 5436448785)) (node (lf 9372022478413690945710) (lf 9076491713382424199176) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 117659959230598) (lf 3277175) (lf 117659959230598) (lf 117659959230598)) (node (lf 4094124059) (lf 8855355982071061905448) (lf 4094124059) (lf 4094124059)) (node (lf 16577716439) (lf 1157536164036034568) (lf 16577716439) (lf 16577716439)) (node (lf 140204444672215) (lf 8781397853597086302220) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1315079681447624741) (lf 9297870661063897497616) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 2105535) (lf 9150566939844758159404) (lf 2105535) (lf 2105535)) (node (lf 14832853197) (lf 882790198017556506) (lf 14832853197) (lf 14832853197)) (node (lf 1153060609606975676) (lf 1108019656671526926) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 128105521160329) (lf 7600770212876601507868) (lf 128105521160329) (lf 128105521160329)) (node (lf 1486237360290627659) (lf 9372080995515052818484) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 15638257831) (lf 1071964474259128388) (lf 15638257831) (lf 15638257831)) (node (lf 3473689) (lf 8560199067492894195748) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 1138821) (lf 3440925) (lf 8560235096289913225252) (lf 1138821)) (node (lf 8560118009301034123400) (lf 9297870667660967264284) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 129206509478091) (lf 9298059833138968330294) (lf 129206509478091) (lf 129206509478091)) (node (lf 1908841) (lf 1157562556342026308) (lf 1908841) (lf 1908841))) (node (node (lf 112711552835717) (lf 3293515) (lf 9224471026222716846154) (lf 112711552835717)) (node (lf 1523892) (lf 9371765731446508404766) (lf 1523892) (lf 1523892)) (node (lf 14027448521) (lf 9298140910026889052236) (lf 14027448521) (lf 14027448521)) (node (lf 7584161841) (lf 7748371176069194350600) (lf 7584161841) (lf 7584161841))) (node (node (lf 10330573028833030774792) (lf 3473785) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8254873627) (lf 8855364989270316662824) (lf 8254873627) (lf 8254873627)) (node (lf 8120901717) (lf 1157555955245629448) (lf 8120901717) (lf 8120901717)) (node (lf 135805189939383) (lf 8781532961585907662860) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 99517413531813) (lf 6862963493724590800912) (lf 99517413531813) (lf 99517413531813)) (node (lf 1515697) (lf 9372026947921477763116) (lf 1515697) (lf 1515697)) (node (lf 14832803997) (lf 1157536165243994138) (lf 14832803997) (lf 14832803997)) (node (lf 69827243729007) (lf 7453223280784909303834) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 1122439) (lf 3309863) (lf 7748515307749944885286) (lf 1122439)) (node (lf 103915460010125) (lf 9371729701549977747484) (lf 103915460010125) (lf 103915460010125)) (node (lf 5167996941) (lf 9298086856935755857978) (lf 5167996941) (lf 5167996941)) (node (lf 9150666052579048063176) (lf 1157560358258262098) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9346855575561) (lf 3318163) (lf 9346855575561) (lf 9346855575561)) (node (lf 2007221) (lf 9150512888952648220702) (lf 2007221) (lf 2007221)) (node (lf 63228026216531) (lf 9372062995410194464846) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727597867123) (lf 8560199052099731406856) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 102815008792731) (lf 3506559) (lf 102815008792731) (lf 102815008792731)) (node (lf 8389107765) (lf 6715398563727063498796) (lf 8389107765) (lf 8389107765)) (node (lf 67626206978123) (lf 1157540562351046668) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905641238713) (lf 1107970178647539726) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1324087980348211239) (lf 7527091316375616405520) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 117111747322053) (lf 9371783754641110941742) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070879) (lf 1125988427864424474) (lf 14967070879) (lf 14967070879)) (node (lf 9445881518900173848766) (lf 7748515301152875118618) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 110512261111941) (lf 3522869) (lf 9224317884044176670758) (lf 110512261111941)) (node (lf 91277957943850287122137102) (lf 9371927859933582409756) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 990906280989720716) (lf 8855355999663247949896) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 200118633070636) (lf 630578715562180616) (lf 200118633070636) (lf 200118633070636))) (node (node (lf 18388500506) (lf 3211625) (lf 18388500506) (lf 18388500506)) (node (lf 12819292327) (lf 8855211866882985787432) (lf 12819292327) (lf 12819292327)) (node (lf 12544200349672429731908) (lf 9298276025712291807322) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 136905641205941) (lf 738667307118739468) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 85837127663781805736280076) (lf 1144021519950659638) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228341791) (lf 9297996777246626889772) (lf 4228341791) (lf 4228341791)) (node (lf 121510733373595) (lf 141300398063630) (lf 121510733373595) (lf 121510733373595)) (node (lf 67627683373115) (lf 1098969576328445966) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 1384489) (lf 9298239956233342550032) (lf 1384489) (lf 1384489)) (node (lf 21878194248) (lf 9298113871936450363438) (lf 21878194248) (lf 21878194248)) (node (lf 1810649) (lf 1157559255659610148) (lf 1810649) (lf 1810649)) (node (lf 3449251) (lf 9224317877447106904090) (lf 3449251) (lf 3449251)))) (node (node (node (lf 24740957921293) (lf 3195205) (lf 9002956971651933814852) (lf 24740957921293)) (node (lf 7583703057) (lf 9150359766565317345310) (lf 7583703057) (lf 7583703057)) (node (lf 130855844045002) (lf 9298140907827865796680) (lf 130855844045002) (lf 130855844045002)) (node (lf 140203773485263) (lf 1098953083653832712) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14429708441) (lf 3408241) (lf 14429708441) (lf 14429708441)) (node (lf 8120639513) (lf 9297996775047603634216) (lf 8120639513) (lf 8120639513)) (node (lf 9003002018649834406084) (lf 74769005395976) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69827109511255) (lf 6125057699778824273932) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1318945) (lf 8043483056850111528976) (lf 1318945) (lf 1318945)) (node (lf 17114325151) (lf 9150512896649229615148) (lf 17114325151) (lf 17114325151)) (node (lf 1810525) (lf 135248588226574) (lf 1810525) (lf 1810525)) (node (lf 1135045110511911098) (lf 1071972167417741326) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 97318121824393) (lf 9371765728147973521432) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595131529) (lf 7527172400960118521908) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925315) (lf 1107976778603741222) (lf 1925315) (lf 1925315)) (node (lf 3326223) (lf 9002758795676143108132) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1597579) (lf 3359007) (lf 9224317882944665042980) (lf 1597579)) (node (lf 163831125229612) (lf 6862963500321660567580) (lf 163831125229612) (lf 163831125229612)) (node (lf 129206375243915) (lf 9371900852629469298742) (lf 129206375243915) (lf 129206375243915)) (node (lf 66527500509225) (lf 1157552661139882058) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7527046280383705464964) (lf 3227987) (lf 9076843034835289964626) (lf 7527046280383705464964)) (node (lf 64325524299813) (lf 7896044219945569435678) (lf 64325524299813) (lf 64325524299813)) (node (lf 16174948557) (lf 9298276018015710412876) (lf 16174948557) (lf 16174948557)) (node (lf 132507191877809) (lf 9076536749378697986056) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1269787) (lf 3219847) (lf 1269787) (lf 1269787)) (node (lf 138001394393243) (lf 8043744278822639026216) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901657) (lf 1157562552315494408) (lf 8120901657) (lf 8120901657)) (node (lf 1117028512710705334) (lf 9076743917160580661260) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 125905424130181) (lf 8043555114444149587984) (lf 125905424130181) (lf 125905424130181)) (node (lf 2105521) (lf 7600869301964008489006) (lf 2105521) (lf 2105521)) (node (lf 6376087631) (lf 1157540563290570778) (lf 6376087631) (lf 6376087631)) (node (lf 115457138711704186634747998) (lf 9002749782979330211866) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 22541666230281) (lf 3506473) (lf 9076680881059448520742) (lf 22541666230281)) (node (lf 103365905588364) (lf 8855274910680699322396) (lf 103365905588364) (lf 103365905588364)) (node (lf 114912724082885) (lf 8855401027962940342330) (lf 114912724082885) (lf 114912724082885)) (node (lf 9150666052579047833768) (lf 1157559260223012968) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 44531361898505) (lf 3440993) (lf 44531361898505) (lf 44531361898505)) (node (lf 16443220149) (lf 9150566932148176764958) (lf 16443220149) (lf 16443220149)) (node (lf 12470512453668972429395) (lf 9298239993616737894484) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 68727329415221) (lf 8560235080896750436360) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 102815008776331) (lf 878288799225069596) (lf 102815008776331) (lf 102815008776331)) (node (lf 12685107381) (lf 7895990184446622285868) (lf 12685107381) (lf 12685107381)) (node (lf 67626341195803) (lf 1157559254048997388) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445854497302006923448) (lf 909817289648668686) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 100617059377319) (lf 8043618164838932889616) (lf 100617059377319) (lf 100617059377319)) (node (lf 125908377247941) (lf 9371846805035894243374) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114587343) (lf 1157516374705487908) (lf 17114587343) (lf 17114587343)) (node (lf 1056889) (lf 9076680874462378754074) (lf 1056889) (lf 1056889)))) (node (node (node (lf 110512261243017) (lf 3440955) (lf 9224416963235979001894) (lf 110512261243017)) (node (lf 1071961176731410598) (lf 9372080982320913285148) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6375989323) (lf 8855365006862502707272) (lf 6375989323) (lf 6375989323)) (node (lf 69826572574767) (lf 7748263089678137262088) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14295441541) (lf 3195245) (lf 14295441541) (lf 14295441541)) (node (lf 16577388711) (lf 7600842277067709333544) (lf 16577388711) (lf 16577388711)) (node (lf 134704738771155) (lf 9372063014101892137072) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664330421) (lf 1044912086343335948) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 121506572230797) (lf 1135039060579942512) (lf 121506572230797) (lf 121506572230797)) (node (lf 8523341879) (lf 8855337969871575646252) (lf 8523341879) (lf 8523341879)) (node (lf 138003676356811) (lf 141300800765966) (lf 138003676356811) (lf 138003676356811)) (node (lf 13946306040905085960250) (lf 945863679390810126) (lf 13946306040905085960250) (lf 13946306040905085960250))) (node (node (lf 57727112241189) (lf 5829873772398985314328) (lf 57727112241189) (lf 57727112241189)) (node (lf 5973286981) (lf 9371909855430677545006) (lf 5973286981) (lf 5973286981)) (node (lf 1777873) (lf 882796797234806822) (lf 1777873) (lf 1777873)) (node (lf 3383707) (lf 9224416956638909235226) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1206988891270283277) (lf 3342661) (lf 9224416979728653418564) (lf 1206988891270283277)) (node (lf 16174686383) (lf 6862972508620426952734) (lf 16174686383) (lf 16174686383)) (node (lf 1712209) (lf 9298276015816687157320) (lf 1712209) (lf 1712209)) (node (lf 131407143362735) (lf 6125012661583527231496) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 12282224775) (lf 3539313) (lf 12282224775) (lf 12282224775)) (node (lf 16711622839) (lf 7822320299542938452008) (lf 16711622839) (lf 16711622839)) (node (lf 7986667603) (lf 725164211529007112) (lf 7986667603) (lf 7986667603)) (node (lf 69826975260727) (lf 9002749775282748817420) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 270353) (lf 6862900443329807499280) (lf 270353) (lf 270353)) (node (lf 1056831) (lf 9298113870836938735660) (lf 1056831) (lf 1056831)) (node (lf 6241869853) (lf 738678859909857306) (lf 6241869853) (lf 6241869853)) (node (lf 68727732084797) (lf 1071984262045827086) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 128104447402121) (lf 9372026936926361485336) (lf 128104447402121) (lf 128104447402121)) (node (lf 972891882211803272) (lf 8855364995867386429492) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15638241445) (lf 1157562554328760358) (lf 15638241445) (lf 15638241445)) (node (lf 3457297) (lf 7748515306650433257508) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 11074084997) (lf 3195173) (lf 9224416962136467374116) (lf 11074084997)) (node (lf 1417261) (lf 9371720694350722990108) (lf 1417261) (lf 1417261)) (node (lf 8043708269824413548682) (lf 9372026953419035902006) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1621361843598065704) (lf 1157560357721391178) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 25840603766799) (lf 3424597) (lf 9076897078030818508882) (lf 25840603766799)) (node (lf 12416622757) (lf 9297996769550045495326) (lf 12416622757) (lf 12416622757)) (node (lf 16174948497) (lf 8855401038958056620110) (lf 16174948497) (lf 16174948497)) (node (lf 1153054011328954544) (lf 7748380183268449107976) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 3959660571) (lf 3375485) (lf 3959660571) (lf 3959660571)) (node (lf 16845856923) (lf 9150566937645734903848) (lf 16845856923) (lf 16845856923)) (node (lf 14564384921) (lf 1157515273583230988) (lf 14564384921) (lf 14564384921)) (node (lf 66528440393817) (lf 738675003700232206) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 810742502202318980) (lf 7379481334988652527632) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1663171) (lf 7896026214343152943150) (lf 1663171) (lf 1663171)) (node (lf 6376054815) (lf 1157555956453589018) (lf 6376054815) (lf 6376054815)) (node (lf 140204578889967) (lf 7453232287984164061210) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 1188989886728896521) (lf 3244331) (lf 8781559997477323096102) (lf 1188989886728896521)) (node (lf 3288719399) (lf 8043681221830785957916) (lf 3288719399) (lf 3288719399)) (node (lf 121509793849485) (lf 9371927876426256826426) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846250187) (lf 1157559260625666158) (lf 16846250187) (lf 16846250187))) (node (node (lf 82209907429036952849055752) (lf 3539297) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 65425170161703) (lf 9298239963929923944478) (lf 65425170161703) (lf 65425170161703)) (node (lf 119860996235458) (lf 9150666042126304673878) (lf 119860996235458) (lf 119860996235458)) (node (lf 66528305913909) (lf 9224317867551502254088) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 981871590655615114) (lf 918841536971112478) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12685058221) (lf 9297942734051098345516) (lf 12685058221) (lf 12685058221)) (node (lf 67626072629275) (lf 1157562552583929868) (lf 67626072629275) (lf 67626072629275)) (node (lf 69827377979483) (lf 1098968476816801806) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 127005875314855) (lf 9150485859658302554128) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172896167502018) (lf 7896134300734210031662) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 729169) (lf 909817295487451172) (lf 729169) (lf 729169)) (node (lf 2105593) (lf 8781559990880253329434) (lf 2105593) (lf 2105593)))) (node (node (node (lf 7379454317793297612932) (lf 3375425) (lf 9076897053841562697766) (lf 7379454317793297612932)) (node (lf 130854635823270) (lf 7379454321087469649950) (lf 130854635823270) (lf 130854635823270)) (node (lf 7449862223) (lf 8855392028460266979400) (lf 7449862223) (lf 7449862223)) (node (lf 1648386740367253550) (lf 693629111150690312) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 14295670941) (lf 3162479) (lf 14295670941) (lf 14295670941)) (node (lf 3825655849) (lf 7379517376979811090472) (lf 3825655849) (lf 3825655849)) (node (lf 14832804051) (lf 141300398063649) (lf 14832804051) (lf 14832804051)) (node (lf 1135043461982617780) (lf 6125012663782550487052) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1302559) (lf 6715299469142098378768) (lf 1302559) (lf 1302559)) (node (lf 12819325111) (lf 7896125292435443646508) (lf 12819325111) (lf 12819325111)) (node (lf 138003407855771) (lf 127554154201102) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067163835) (lf 1107993268392067086) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 31338833158153) (lf 6715326495137909162008) (lf 31338833158153) (lf 31338833158153)) (node (lf 7047159881) (lf 9150666020136072118318) (lf 7047159881) (lf 7047159881)) (node (lf 1712289) (lf 945847192018108454) (lf 1712289) (lf 1712289)) (node (lf 3326217) (lf 9076897047244492931098) (lf 3326217) (lf 3326217)))) (node (node (node (lf 95117487743115) (lf 3260743) (lf 8781596046065551425610) (lf 95117487743115)) (node (lf 11879653521) (lf 8043564129339985739806) (lf 11879653521) (lf 11879653521)) (node (lf 5436465169) (lf 9150512914241415659596) (lf 5436465169) (lf 5436465169)) (node (lf 8855513644349823500462) (lf 8559982879317617229832) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 100066162573446) (lf 3162487) (lf 100066162573446) (lf 100066162573446)) (node (lf 16711622825) (lf 9150485872852442087464) (lf 16711622825) (lf 16711622825)) (node (lf 135804653068499) (lf 882794046778015752) (lf 135804653068499) (lf 135804653068499)) (node (lf 13798732086666477846582) (lf 7453232280287582666764) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 1319057) (lf 7895918111459421437968) (lf 1319057) (lf 1319057)) (node (lf 1564857) (lf 9298122878036193493036) (lf 1564857) (lf 1564857)) (node (lf 6241755165) (lf 1157516374034399258) (lf 6241755165) (lf 6241755165)) (node (lf 8389566525) (lf 1099009158747635726) (lf 8389566525) (lf 8389566525))) (node (node (lf 128105521160357) (lf 6641539521041959993372) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560262142083443753096) (lf 9150666023434607001652) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1099005867796758692) (lf 1157540566109143108) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3375385) (lf 9076680879959936892964) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 13221601413) (lf 3162407) (lf 9076897052742051069988) (lf 13221601413)) (node (lf 499757) (lf 7600842270470639566876) (lf 499757) (lf 499757)) (node (lf 1679437) (lf 8855337977568157040698) (lf 1679437) (lf 1679437)) (node (lf 128108474212521) (lf 1071972167417741345) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1215997190170869775) (lf 3424599) (lf 9224471042715391262824) (lf 1215997190170869775)) (node (lf 1548469) (lf 7600977379558972555294) (lf 1548469) (lf 1548469)) (node (lf 5839167571) (lf 9150666037728258162766) (lf 5839167571) (lf 5839167571)) (node (lf 8255365235) (lf 9224119709167897591816) (lf 8255365235) (lf 8255365235))) (node (node (lf 6107160603) (lf 3506557) (lf 6107160603) (lf 6107160603)) (node (lf 4094124061) (lf 9372026945722454507560) (lf 4094124061) (lf 4094124061)) (node (lf 16711885001) (lf 1157532865769537548) (lf 16711885001) (lf 16711885001)) (node (lf 113643749955258445950812216) (lf 945840589646282766) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1026919682631049348) (lf 8855220860888101011472) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1459212463857270853) (lf 7896044228741662457902) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 105785658223678075989245982) (lf 1107974029354909722) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 140204310388927) (lf 9002758790178584969242) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 110510650499207) (lf 3359023) (lf 8560235097389424853030) (lf 110510650499207)) (node (lf 4228243471) (lf 8855401011470265925660) (lf 4228243471) (lf 4228243471)) (node (lf 8117504253868195217548) (lf 9298276008120105762874) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7583932461) (lf 1126034055449444385) (lf 7583932461) (lf 7583932461))) (node (node (lf 936845490254913676) (lf 3260771) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12416639143) (lf 9372080983420424912926) (lf 12416639143) (lf 12416639143)) (node (lf 51132995625029) (lf 9372081014206750490710) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724918087124272185396) (lf 9224443968341068857352) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 1286173) (lf 1135014319085289502) (lf 1286173) (lf 1286173)) (node (lf 16980091053) (lf 7379535393577343860780) (lf 16980091053) (lf 16980091053)) (node (lf 121510733439179) (lf 141298250317838) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727731871803) (lf 909818389160312846) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1035927981531660455) (lf 7896134284241535614992) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8412670172895966150788) (lf 9298086850338686091310) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1827033) (lf 945846092506480676) (lf 1827033) (lf 1827033)) (node (lf 3252619) (lf 8560235090792355086362) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13624254603) (lf 3506497) (lf 9002920942854914785348) (lf 13624254603)) (node (lf 7583703087) (lf 6862963501421172195358) (lf 7583703087) (lf 7583703087)) (node (lf 131405666967755) (lf 9150548940839411433544) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203907735783) (lf 909801896485699592) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 116560313385092) (lf 3285391) (lf 116560313385092) (lf 116560313385092)) (node (lf 3825639449) (lf 7379535391378320605224) (lf 3825639449) (lf 3825639449)) (node (lf 14564368581) (lf 141303753916449) (lf 14564368581) (lf 14564368581)) (node (lf 2023543) (lf 8559982881516640485388) (lf 2023543) (lf 2023543))) (node (node (lf 10551960982613844549658) (lf 6715317483540607893520) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 12819292335) (lf 9298077842039919706156) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956933029675162) (lf 134148203487246) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 138004481663163) (lf 1071967769371164686) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 97318121824421) (lf 6862963498122637312024) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107132035269) (lf 9372062977818008420398) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925349) (lf 1071947981584711718) (lf 1925349) (lf 1925349)) (node (lf 3326221) (lf 7453232293481722200100) (lf 3326221) (lf 3326221)))) (node (node (node (lf 112711552835723) (lf 3539273) (lf 8781695125257353756746) (lf 112711552835723)) (node (lf 12550856885) (lf 9371729702649489375262) (lf 12550856885) (lf 12550856885)) (node (lf 7583965257) (lf 9371900864724097204300) (lf 7583965257) (lf 7583965257)) (node (lf 1974385) (lf 9224065665972369047560) (lf 1974385) (lf 1974385))) (node (node (lf 117659959279750) (lf 3375481) (lf 117659959279750) (lf 117659959279750)) (node (lf 8254890043) (lf 9150503887250951602216) (lf 8254890043) (lf 8254890043)) (node (lf 1108007568621101266) (lf 945844441561317384) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 140204444672183) (lf 9002758782482003574796) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1315079681447624741) (lf 6715371526736136437776) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1548473) (lf 9298140892434703007788) (lf 1548473) (lf 1548473)) (node (lf 16980353243) (lf 1157532866709061658) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345000124) (lf 1126034055449444366) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6789194545579406164104) (lf 7822131141761518780444) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 181424653697099) (lf 8043618185729653817398) (lf 181424653697099) (lf 181424653697099)) (node (lf 16577847527) (lf 1157555959272161348) (lf 16577847527) (lf 16577847527)) (node (lf 3490073) (lf 8781559996377811468324) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 1597573) (lf 3473693) (lf 8781596025174830497828) (lf 1597573)) (node (lf 8560118009301034107016) (lf 9371657643955939688476) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 113813212455051) (lf 9371846809433940754486) (lf 113813212455051) (lf 113813212455051)) (node (lf 66528037642313) (lf 945866983227408458) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112711552966797) (lf 3342667) (lf 9224480033421971603530) (lf 112711552966797)) (node (lf 1523894) (lf 7379535385880762466334) (lf 1523894) (lf 1523894)) (node (lf 16174948559) (lf 9150666036628746534988) (lf 16174948559) (lf 16174948559)) (node (lf 111225898279995991730552880) (lf 8560027915313891016712) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1253513) (lf 3506553) (lf 1253513) (lf 1253513)) (node (lf 11585104751533025091610) (lf 9150512894450206359592) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973385241) (lf 1157559253780561928) (lf 5973385241) (lf 5973385241)) (node (lf 1144050661371723990) (lf 8560235083095773691916) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 125905692598437) (lf 7527046280379342618640) (lf 125905692598437) (lf 125905692598437)) (node (lf 1515681) (lf 9298276000423524368428) (lf 1515681) (lf 1515681)) (node (lf 16980353229) (lf 945840589646340122) (lf 16980353229) (lf 16980353229)) (node (lf 69827243728991) (lf 7748371185964799000602) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 11208302727) (lf 3326247) (lf 8560172046994641551398) (lf 11208302727)) (node (lf 846773498580074636) (lf 9371765730346996776988) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6241755205) (lf 9371873833230728282170) (lf 6241755205) (lf 6241755205)) (node (lf 9150666052579048063144) (lf 1157562557281550418) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 26939175854093) (lf 3342687) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416622757) (lf 9298086841542593069086) (lf 12416622757) (lf 12416622757)) (node (lf 6107619411) (lf 9372081009808703979598) (lf 6107619411) (lf 6107619411)) (node (lf 66528306159701) (lf 8781559980984648679432) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 102814874558603) (lf 3539327) (lf 102814874558603) (lf 102814874558603)) (node (lf 4094009373) (lf 6862972516317008347180) (lf 4094009373) (lf 4094009373)) (node (lf 67626206978075) (lf 1157552656979132428) (lf 67626206978075) (lf 67626206978075)) (node (lf 9445854497302812360920) (lf 1125984577425457166) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 161631296618535) (lf 9150404794865009737744) (lf 161631296618535) (lf 161631296618535)) (node (lf 125907840344261) (lf 7600959373956556062766) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967038159) (lf 1125984577896005658) (lf 14967038159) (lf 14967038159)) (node (lf 2105473) (lf 8560172040397571784730) (lf 2105473) (lf 2105473)))) (node (node (node (lf 92919001391241) (lf 3359031) (lf 8781695105466144456742) (lf 92919001391241)) (node (lf 131403519221927) (lf 9150666010240467468316) (lf 131403519221927) (lf 131403519221927)) (node (lf 1695823) (lf 9150503904843137646664) (lf 1695823) (lf 1695823)) (node (lf 200119438377004) (lf 5682227753418909384712) (lf 200119438377004) (lf 200119438377004))) (node (node (lf 12147990681) (lf 3309929) (lf 12147990681) (lf 12147990681)) (node (lf 1564855) (lf 9150359772062875484200) (lf 1564855) (lf 1564855)) (node (lf 12544308438262711230546) (lf 9372063002007264231514) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 136905641074869) (lf 747674506507698188) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10478164998020239958028) (lf 981891933633462330) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8523341883) (lf 9371783753541599313964) (lf 8523341883) (lf 8523341883)) (node (lf 138003542139035) (lf 111055640731662) (lf 138003542139035) (lf 138003542139035)) (node (lf 13946306041455445950554) (lf 1107976775717404686) (lf 13946306041455445950554) (lf 13946306041455445950554))) (node (node (lf 26940786663461) (lf 9372026932528314974224) (lf 26940786663461) (lf 26940786663461)) (node (lf 21878194254) (lf 8855401021365870575662) (lf 21878194254) (lf 21878194254)) (node (lf 1810641) (lf 1157560355171254308) (lf 1810641) (lf 1810641)) (node (lf 3482023) (lf 8781695098869074690074) (lf 3482023) (lf 3482023)))) (node (node (node (lf 42333143965709) (lf 3227973) (lf 9076743947946906239044) (lf 42333143965709)) (node (lf 11879702701) (lf 9297933719155262193694) (lf 11879702701) (lf 11879702701)) (node (lf 1071978771065200842) (lf 9371927884122838220872) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 140203773485231) (lf 1107960283042791432) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12282175623) (lf 3457393) (lf 12282175623) (lf 12282175623)) (node (lf 12416639157) (lf 9371783751342576058408) (lf 12416639157) (lf 12416639157)) (node (lf 1761367) (lf 88519812956168) (lf 1761367) (lf 1761367)) (node (lf 69827109511223) (lf 7231862344203410636812) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 270367) (lf 9371648630159615164432) (lf 270367) (lf 270367)) (node (lf 516157) (lf 9298086849239174463532) (lf 516157) (lf 516157)) (node (lf 6241869909) (lf 141303753916430) (lf 6241869909) (lf 6241869909)) (node (lf 1144052309766652090) (lf 1098993765584617486) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 128104984289447) (lf 8043618169236979400728) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035209) (lf 8855355988668131672116) (lf 128107132035209) (lf 128107132035209)) (node (lf 128658297356482) (lf 1157560355305472038) (lf 128658297356482) (lf 128658297356482)) (node (lf 3375377) (lf 9076545771971115532324) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 106661890015364) (lf 3408159) (lf 8781695104366632828964) (lf 106661890015364)) (node (lf 19998818348) (lf 7527046286976412385308) (lf 19998818348) (lf 19998818348)) (node (lf 129207314800843) (lf 8855401025763917086774) (lf 129207314800843) (lf 129207314800843)) (node (lf 1621361844068098120) (lf 1157555959674814538) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 7527046286980976582794) (lf 3277139) (lf 9224416987425234813010) (lf 7527046286980976582794)) (node (lf 1387141674337476644) (lf 8043618172535514284062) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 14027432081) (lf 9372062994310682837068) (lf 14027432081) (lf 14027432081)) (node (lf 132506789224625) (lf 9224110701968642834440) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2080612379) (lf 3244411) (lf 2080612379) (lf 2080612379)) (node (lf 12819325083) (lf 8855401018067335692328) (lf 12819325083) (lf 12819325083)) (node (lf 14564384981) (lf 88520081391628) (lf 14564384981) (lf 14564384981)) (node (lf 1144050110474928310) (lf 9224416948942327840780) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 125906229502117) (lf 9297933711458680799248) (lf 125906229502117) (lf 125906229502117)) (node (lf 2105505) (lf 7379517380278345973806) (lf 2105505) (lf 2105505)) (node (lf 8523604059) (lf 1044923634571608090) (lf 8523604059) (lf 8523604059)) (node (lf 115457138711704186634616894) (lf 9076536759274302636058) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 40133852274697) (lf 3522857) (lf 9224254833649393369126) (lf 40133852274697)) (node (lf 103365704188044) (lf 9150422815860589019164) (lf 103365704188044) (lf 103365704188044)) (node (lf 114912724082829) (lf 8855419042361449857082) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052578913616040) (lf 1157560359734657128) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 44533509398537) (lf 3473761) (lf 44533509398537) (lf 44533509398537)) (node (lf 16443154597) (lf 9298140884738121613342) (lf 16443154597) (lf 16443154597)) (node (lf 120410953392339) (lf 9372026969911710318676) (lf 120410953392339) (lf 120410953392339)) (node (lf 64329148440629) (lf 8781596009781667708936) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 120409073901723) (lf 878296495940796446) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107373) (lf 8043564137036567134252) (lf 12685107373) (lf 12685107373)) (node (lf 67626072694859) (lf 1107974028415385612) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445854496202495295672) (lf 945846087204503566) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 96218610196615) (lf 9150422809263519252496) (lf 96218610196615) (lf 96218610196615)) (node (lf 117111747289221) (lf 8855355985369596788782) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114587295) (lf 882795697723179044) (lf 17114587295) (lf 17114587295)) (node (lf 1056881) (lf 9224254827052323602458) (lf 1056881) (lf 1056881)))) (node (node (node (lf 6198790635083801870468) (lf 3473723) (lf 9003083055948826001446) (lf 6198790635083801870468)) (node (lf 130853696299174) (lf 6346436652957855711262) (lf 130853696299174) (lf 130853696299174)) (node (lf 7449731147) (lf 9150512912042392404040) (lf 7449731147) (lf 7449731147)) (node (lf 62129856700463) (lf 8559919828922833928200) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14295670937) (lf 3244397) (lf 14295670937) (lf 14295670937)) (node (lf 2023607) (lf 8855220874082240544808) (lf 2023607) (lf 2023607)) (node (lf 14564368595) (lf 9372081028500401651824) (lf 14564368595) (lf 14564368595)) (node (lf 134705544077493) (lf 1098955282677088268) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12684861581) (lf 1144046259834699888) (lf 12684861581) (lf 12684861581)) (node (lf 4228243487) (lf 9150485875051465343020) (lf 4228243487) (lf 4228243487)) (node (lf 122610245001371) (lf 115459526115342) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204713140459) (lf 1044942872669356046) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 57727112241161) (lf 6862891440528599253016) (lf 57727112241161) (lf 57727112241161)) (node (lf 7047028805) (lf 8855419035764380090414) (lf 7047028805) (lf 7047028805)) (node (lf 2105561) (lf 1157532867514368038) (lf 2105561) (lf 2105561)) (node (lf 3178761) (lf 9003083049351756234778) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1207006484530069517) (lf 3162439) (lf 9003083072441500418116) (lf 1207006484530069517)) (node (lf 11879686313) (lf 7379481342685233922078) (lf 11879686313) (lf 11879686313)) (node (lf 5436465229) (lf 9372062992111659581512) (lf 5436465229) (lf 5436465229)) (node (lf 140203773255855) (lf 7231817306008113594376) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14429708423) (lf 3178869) (lf 14429708423) (lf 14429708423)) (node (lf 12416622761) (lf 7896107275837910876200) (lf 12416622761) (lf 12416622761)) (node (lf 12618104422856315822162) (lf 1157509775756574728) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 65428660084791) (lf 9076536751577721241612) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1319071) (lf 7379409277394614468624) (lf 1319071) (lf 1319071)) (node (lf 466993) (lf 8043744281021662281772) (lf 466993) (lf 466993)) (node (lf 8389369941) (lf 1157515274522755098) (lf 8389369941) (lf 8389369941)) (node (lf 8389615709) (lf 1099005860212703246) (lf 8389615709) (lf 8389615709))) (node (node (lf 97318121808009) (lf 9372080980121890029592) (lf 97318121808009) (lf 97318121808009)) (node (lf 1044949476249731208) (lf 9298086853637220974644) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16443547845) (lf 909834887673495620) (lf 16443547845) (lf 16443547845)) (node (lf 3490065) (lf 8560172045895129923620) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 13221568645) (lf 3227941) (lf 9003083054849314373668) (lf 13221568645)) (node (lf 401453) (lf 6715398554930970476572) (lf 401453) (lf 401453)) (node (lf 8634004080183119200394) (lf 9372062982216054931510) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136905372803303) (lf 1157562556744679498) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 43432789811215) (lf 3473749) (lf 9224471030620763357266) (lf 43432789811215)) (node (lf 1515701) (lf 9371783745845017919518) (lf 1515701) (lf 1515701)) (node (lf 1728595) (lf 9150548944137946316878) (lf 1728595) (lf 1728595)) (node (lf 7986913395) (lf 8560036922513145774088) (lf 7986913395) (lf 7986913395))) (node (node (lf 6107144219) (lf 3391869) (lf 6107144219) (lf 6107144219)) (node (lf 1126004373065261210) (lf 9298140890235679752232) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564368585) (lf 747686058225090572) (lf 14564368585) (lf 14564368585)) (node (lf 66528440295513) (lf 747682203089190926) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1026919682631073957) (lf 7527055287578597376016) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1728707) (lf 9150404811357684154414) (lf 1728707) (lf 1728707)) (node (lf 8523604047) (lf 1098966830100152346) (lf 8523604047) (lf 8523604047)) (node (lf 140204578889951) (lf 7748380193164053757978) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 1188989886728962057) (lf 3260715) (lf 9002920926362240368678) (lf 1188989886728962057)) (node (lf 4228243495) (lf 9371864809538799108124) (lf 4228243495) (lf 4228243495)) (node (lf 114912724033677) (lf 9150666026733141884986) (lf 114912724033677) (lf 114912724033677)) (node (lf 137454927306954) (lf 1157560360137310318) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 97316510998665) (lf 3162467) (lf 97316510998665) (lf 97316510998665)) (node (lf 1396149973103861798) (lf 9372026940224896368670) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 119861130453186) (lf 9372026971011221946454) (lf 119861130453186) (lf 119861130453186)) (node (lf 68727329169461) (lf 9003056017858387312648) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 981886983952629915) (lf 927848736225869854) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685058205) (lf 9371729710346070769708) (lf 12685058205) (lf 12685058205)) (node (lf 104575551798932480008470554) (lf 88521021014030) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 69827377979451) (lf 1107975676205760526) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 127004935774343) (lf 7600977371862391160848) (lf 127004935774343) (lf 127004935774343)) (node (lf 7822338331541218279556) (lf 8043708253324154880046) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 729121) (lf 909817293339967524) (lf 729121) (lf 729121)) (node (lf 2105585) (lf 9002920919765170602010) (lf 2105585) (lf 2105585)))) (node (node (node (lf 7379454317793767399558) (lf 3408193) (lf 9224471006431507546150) (lf 7379454317793767399558)) (node (lf 3288719405) (lf 9150341752166807830558) (lf 3288719405) (lf 3288719405)) (node (lf 6375989263) (lf 9150539933640156676168) (lf 6375989263) (lf 6375989263)) (node (lf 1648379043718479918) (lf 738665108095483912) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 98966516727940) (lf 3211631) (lf 98966516727940) (lf 98966516727940)) (node (lf 3825655833) (lf 8855256902879259574312) (lf 3825655833) (lf 3825655833)) (node (lf 134704470319301) (lf 141300800765985) (lf 134704470319301) (lf 134704470319301)) (node (lf 1117027413064843444) (lf 7231817308207136849932) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 34636696870927) (lf 5829873768000938803216) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819325103) (lf 8043699245025388494892) (lf 12819325103) (lf 12819325103)) (node (lf 138003407790235) (lf 141302814277646) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067032763) (lf 1126007667169984526) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 57727112224777) (lf 6862900447727854010392) (lf 57727112224777) (lf 57727112224777)) (node (lf 7047028745) (lf 9298239972726016966702) (lf 7047028745) (lf 7047028745)) (node (lf 9445732885817342951584) (lf 1157540564095877158) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3178765) (lf 9224470999834437779482) (lf 3178765) (lf 3178765)))) (node (node (node (lf 112709673787531) (lf 3293511) (lf 9002956974950468698186) (lf 112709673787531)) (node (lf 16174686377) (lf 8855220868584682405918) (lf 16174686377) (lf 16174686377)) (node (lf 5436448841) (lf 9298086866831360507980) (lf 5436448841) (lf 5436448841)) (node (lf 9372026984762365821102) (lf 8781343808202534502408) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 117658348617862) (lf 3211639) (lf 117658348617862) (lf 117658348617862)) (node (lf 16711622809) (lf 9298059825442386935848) (lf 16711622809) (lf 16711622809)) (node (lf 14967038163) (lf 1157532865501102088) (lf 14967038163) (lf 14967038163)) (node (lf 13798705064518622036022) (lf 7748380185467472363532) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 1351717) (lf 8043492064049366286352) (lf 1351717) (lf 1351717)) (node (lf 1564849) (lf 9371909854331165917228) (lf 1564849) (lf 1564849)) (node (lf 8389369885) (lf 882790193923629082) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792889672658288700) (lf 1108016358136594446) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 128104447385737) (lf 6715326497336932417564) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663051) (lf 9298239976024551850036) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 1044942876494856260) (lf 16040927463) (lf 16040927463)) (node (lf 3408153) (lf 9224254832549881741348) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1351813) (lf 3211559) (lf 9224471005331995918372) (lf 1351813)) (node (lf 368653) (lf 7895990175650529263644) (lf 368653) (lf 368653)) (node (lf 5167996997) (lf 9150485882748046737466) (lf 5167996997) (lf 5167996997)) (node (lf 136905372803273) (lf 1071972168693039186) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1216014783430656015) (lf 3359067) (lf 9224471046013926146158) (lf 1216014783430656015)) (node (lf 16443220149) (lf 9371864810638310735902) (lf 16443220149) (lf 16443220149)) (node (lf 63228026200147) (lf 9298239990318203011150) (lf 63228026200147) (lf 63228026200147)) (node (lf 7986896979) (lf 7748515291257270468616) (lf 7986896979) (lf 7986896979))) (node (node (lf 50031738740763) (lf 3359103) (lf 50031738740763) (lf 50031738740763)) (node (lf 8389107771) (lf 9298275998224501112872) (lf 8389107771) (lf 8389107771)) (node (lf 16711884953) (lf 909815644810723340) (lf 16711884953) (lf 16711884953)) (node (lf 113643749955258445145505848) (lf 1044919782924828686) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1368103) (lf 9297942718657935556624) (lf 1368103) (lf 1368103)) (node (lf 178125984563269) (lf 8043618181331607306286) (lf 178125984563269) (lf 178125984563269)) (node (lf 14967070935) (lf 1107970179386490906) (lf 14967070935) (lf 14967070935)) (node (lf 9445881521099734106334) (lf 9076545766473557393434) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 92919001325703) (lf 3457327) (lf 8781596026274342125606) (lf 92919001325703)) (node (lf 7449600047) (lf 8855419025868775440412) (lf 7449600047) (lf 7449600047)) (node (lf 936861435992506508) (lf 9372062984415078187066) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8389238829) (lf 1126034055919255668) (lf 8389238829) (lf 8389238829))) (node (node (lf 936845490254913672) (lf 3309923) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 1515703) (lf 6420241649148895789096) (lf 1515703) (lf 1515703)) (node (lf 64327135158341) (lf 9150666044325327929434) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936101522781667380) (lf 9224470989938833129480) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 33537051025421) (lf 878297596391964716) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091037) (lf 7527109346167288709164) (lf 16980091037) (lf 16980091037)) (node (lf 138003542139091) (lf 91270269943822) (lf 138003542139091) (lf 138003542139091)) (node (lf 69827243696219) (lf 945847186716147726) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 1035923583082487942) (lf 8855364976076177129488) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5839118409) (lf 9371873826633658515502) (lf 5839118409) (lf 5839118409)) (node (lf 1827025) (lf 1157540563961659428) (lf 1827025) (lf 1827025)) (node (lf 3318163) (lf 8781596019677272358938) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13624369291) (lf 3522881) (lf 9224281871739832057924) (lf 13624369291)) (node (lf 3288702993) (lf 7379472335485979164702) (lf 3288702993) (lf 3288702993)) (node (lf 131406606491851) (lf 9371909869724328706120) (lf 131406606491851) (lf 131406606491851)) (node (lf 140203907735759) (lf 945830694041534472) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 116560313417860) (lf 3309935) (lf 116560313417860) (lf 116560313417860)) (node (lf 8120639541) (lf 8043618178033072422952) (lf 8120639541) (lf 8120639541)) (node (lf 16443449557) (lf 137449759055994) (lf 16443449557) (lf 16443449557)) (node (lf 69827109511283) (lf 8781343810401557757964) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 86441664369572614550798350) (lf 6862891436130552741904) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819292319) (lf 9371864818334892130348) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029609626) (lf 141303619682318) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1144052860663447770) (lf 1098989367538040846) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 101716168335525) (lf 7895981166252251250712) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455598217) (lf 9372080992216517935150) (lf 114912455598217) (lf 114912455598217)) (node (lf 1876163) (lf 1071947979437228070) (lf 1876163) (lf 1876163)) (node (lf 3211535) (lf 7748380198661611896868) (lf 3211535) (lf 3211535)))) (node (node (node (lf 95118293082253) (lf 3162443) (lf 9003056054142271029322) (lf 95118293082253)) (node (lf 12483739828) (lf 7379517371482252951582) (lf 12483739828) (lf 12483739828)) (node (lf 5436416017) (lf 8855401037858544992332) (lf 5436416017) (lf 5436416017)) (node (lf 7584211049) (lf 6125057697579801018376) (lf 7584211049) (lf 7584211049))) (node (node (lf 1253401) (lf 3408249) (lf 1253401) (lf 1253401)) (node (lf 67624059232283) (lf 9298077839840896450600) (lf 67624059232283) (lf 67624059232283)) (node (lf 1777753) (lf 1044923633363648520) (lf 1777753) (lf 1777753)) (node (lf 136905775440055) (lf 9224119711366920847372) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 160531650773029) (lf 9150341744470226436112) (lf 160531650773029) (lf 160531650773029)) (node (lf 1548465) (lf 9371927868729675431980) (lf 1548465) (lf 1548465)) (node (lf 14832853149) (lf 909811792090505242) (lf 14832853149) (lf 14832853149)) (node (lf 1153060609606779068) (lf 1126035154961088526) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 8560118009301034123428) (lf 8043492070646436053020) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 181425459003467) (lf 8855274924974350483510) (lf 181425459003467) (lf 181425459003467)) (node (lf 16040911015) (lf 1098986072023400516) (lf 16040911015) (lf 16040911015)) (node (lf 3522841) (lf 9002920925262728740900) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 1138823) (lf 3490077) (lf 9002956954059747770404) (lf 1138823)) (node (lf 3959808045) (lf 6346436651858344083484) (lf 3959808045) (lf 3959808045)) (node (lf 129207314784459) (lf 9371864823832450269238) (lf 129207314784459) (lf 129207314784459)) (node (lf 66528037642281) (lf 1157540566511796298) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 6346382602072256233604) (lf 3457359) (lf 8781695129655400267858) (lf 6346382602072256233604)) (node (lf 1482805) (lf 7527109338470707314718) (lf 1482805) (lf 1482805)) (node (lf 14027448465) (lf 9298239989218691383372) (lf 14027448465) (lf 14027448465)) (node (lf 132507192074449) (lf 8781388844198808289288) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1777817) (lf 3539321) (lf 1777817) (lf 1777817)) (node (lf 12685107355) (lf 9298086847040151207976) (lf 12685107355) (lf 12685107355)) (node (lf 8120901705) (lf 1157560353292206088) (lf 8120901705) (lf 8120901705)) (node (lf 1144050661371723958) (lf 8781596011980690964492) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 99517145063557) (lf 7600833256674315042832) (lf 99517145063557) (lf 99517145063557)) (node (lf 2105529) (lf 9372062976718496792620) (lf 2105529) (lf 2105529)) (node (lf 14832738461) (lf 945844442769276954) (lf 14832738461) (lf 14832738461)) (node (lf 69827243663455) (lf 8560027925209495666714) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 1368199) (lf 3424553) (lf 8781532975879558823974) (lf 1368199)) (node (lf 103365905588388) (lf 7600896313666168111132) (lf 103365905588388) (lf 103365905588388)) (node (lf 5167947789) (lf 8043735281518988918842) (lf 5167947789) (lf 5167947789)) (node (lf 8855486620552901755048) (lf 1071984265468428392) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 44531361898509) (lf 3375457) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702591025317) (lf 9371873817837565493278) (lf 134702591025317) (lf 134702591025317)) (node (lf 7718232147) (lf 9298140914424935563348) (lf 7718232147) (lf 7718232147)) (node (lf 66528306159669) (lf 9002920909869565952008) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 120407060603019) (lf 878288798419763216) (lf 120407060603019) (lf 120407060603019)) (node (lf 8389107757) (lf 7527055302971760164908) (lf 8389107757) (lf 8389107757)) (node (lf 52232909905995) (lf 1071945231396356108) (lf 52232909905995) (lf 52232909905995)) (node (lf 9445854497302812360888) (lf 747687700647411726) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 161631833489447) (lf 9371765723749927010320) (lf 161631833489447) (lf 161631833489447)) (node (lf 112713432342661) (lf 8855337970971087274030) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587351) (lf 1157562553523453978) (lf 17114587351) (lf 17114587351)) (node (lf 1056895) (lf 8781532969282489057306) (lf 1056895) (lf 1056895)))) (node (node (node (lf 110511187435657) (lf 3359035) (lf 9003056034351061729318) (lf 110511187435657)) (node (lf 131404458746023) (lf 9298239962830412316700) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436465227) (lf 9298077857433082495048) (lf 5436465227) (lf 5436465227)) (node (lf 1957999) (lf 6124949611188743929864) (lf 1957999) (lf 1957999))) (node (node (lf 14295474329) (lf 3342697) (lf 14295474329) (lf 14295474329)) (node (lf 16577454263) (lf 6715398561528040243240) (lf 16577454263) (lf 16577454263)) (node (lf 12544308438262711230532) (lf 9372081016405773746266) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 139104664461525) (lf 882782497342078988) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10537361549) (lf 1117005970372755534) (lf 10537361549) (lf 10537361549)) (node (lf 4228309039) (lf 7527172396562072010796) (lf 4228309039) (lf 4228309039)) (node (lf 122610245066955) (lf 111061479538702) (lf 122610245066955) (lf 122610245066955)) (node (lf 13946306041455445950522) (lf 1125991174495322126) (lf 13946306041455445950522) (lf 13946306041455445950522))) (node (node (lf 31338833174565) (lf 9372062961325334003728) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646665) (lf 9150548926545760272430) (lf 1646665) (lf 1646665)) (node (lf 2105565) (lf 1125990077601628196) (lf 2105565) (lf 2105565)) (node (lf 3514795) (lf 9003056027753991962650) (lf 3514795) (lf 3514795)))) (node (node (node (lf 42334217707533) (lf 3260741) (lf 9224317900536851087428) (lf 42334217707533)) (node (lf 11879702697) (lf 6641611579735509680158) (lf 11879702697) (lf 11879702697)) (node (lf 130856783577295) (lf 9298239987019668127816) (lf 130856783577295) (lf 130856783577295)) (node (lf 140203773452495) (lf 1125974681820708872) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14429659271) (lf 3482023) (lf 14429659271) (lf 14429659271)) (node (lf 12416639145) (lf 7527172394363048755240) (lf 12416639145) (lf 12416639145)) (node (lf 7986683991) (lf 141296371089416) (lf 7986683991) (lf 7986683991)) (node (lf 66528440148023) (lf 7748371178268217606156) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 270365) (lf 6346391609265000529936) (lf 270365) (lf 270365)) (node (lf 516153) (lf 9371873825534146887724) (lf 516153) (lf 516153)) (node (lf 6241869901) (lf 137449758998542) (lf 6241869901) (lf 6241869901)) (node (lf 2072701) (lf 1108000964973576206) (lf 2072701) (lf 2072701))) (node (node (lf 101716168335497) (lf 9371864807339775852568) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107668906121) (lf 9150503893848021368884) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443580645) (lf 1125991177113255974) (lf 16443580645) (lf 16443580645)) (node (lf 3408145) (lf 9224119724561060380708) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 9463472261) (lf 3490079) (lf 9003056033251550101540) (lf 9463472261)) (node (lf 19998916652) (lf 8043555121041219354652) (lf 19998916652) (lf 19998916652)) (node (lf 120410416439435) (lf 9150666024534118629430) (lf 120410416439435) (lf 120410416439435)) (node (lf 1621361844068098088) (lf 1157559258209747018) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 7527046286980775231620) (lf 3293523) (lf 9003083080138081812562) (lf 7527046286980775231620)) (node (lf 1387172460931514421) (lf 8855274911780210950174) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 16174948553) (lf 9372081008709192351820) (lf 16174948553) (lf 16174948553)) (node (lf 1153054011731804368) (lf 7231871349203642138632) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 32437673631771) (lf 3277179) (lf 32437673631771) (lf 32437673631771)) (node (lf 16845889723) (lf 9150548923247225389096) (lf 16845889723) (lf 16845889723)) (node (lf 14564384969) (lf 141296639524876) (lf 14564384969) (lf 14564384969)) (node (lf 2039929) (lf 9224443970540092112908) (lf 2039929) (lf 2039929))) (node (node (lf 125905692565637) (lf 9371720687753653223440) (lf 125905692565637) (lf 125905692565637)) (node (lf 9445588753034933305504) (lf 7527091332868290822190) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087583) (lf 1157552657918656538) (lf 6376087583) (lf 6376087583)) (node (lf 115457138711704186097745982) (lf 9224110711864247484442) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 40134926016521) (lf 3162411) (lf 7748542329347709157414) (lf 40134926016521)) (node (lf 846773498580074636) (lf 9297996768450533867548) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793849541) (lf 9150566947541339553850) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846282987) (lf 1157562558757945448) (lf 16846282987) (lf 16846282987))) (node (node (lf 82209907429036952849072140) (lf 3490145) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1499191) (lf 9371927861033094037534) (lf 1499191) (lf 1499191)) (node (lf 981902380739748034) (lf 9298276022413756923988) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 68727597867093) (lf 9002956938666584981512) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 120409073868939) (lf 878297595452440606) (lf 120409073868939) (lf 120409073868939)) (node (lf 12685107357) (lf 8855220876281263800364) (lf 12685107357) (lf 12685107357)) (node (lf 50033349713947) (lf 1157560353560641548) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056315) (lf 1044925280483049486) (lf 2056315) (lf 2056315))) (node (node (lf 127005338443943) (lf 9371783738148436525072) (lf 127005338443943) (lf 127005338443943)) (node (lf 125907840311429) (lf 9298077843139431333934) (lf 125907840311429) (lf 125907840311429)) (node (lf 778329) (lf 1157532867380150308) (lf 778329) (lf 778329)) (node (lf 2105599) (lf 7748542322750639390746) (lf 2105599) (lf 2105599)))) (node (node (node (lf 7379382255801213173892) (lf 3506491) (lf 9076870032243798425638) (lf 7379382255801213173892)) (node (lf 130854635831471) (lf 6715371534432717832222) (lf 130854635831471) (lf 130854635831471)) (node (lf 5302214671) (lf 9371873840927309676616) (lf 5302214671) (lf 5302214671)) (node (lf 69826438094895) (lf 8781280757807751200776) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12147990661) (lf 3309933) (lf 12147990661) (lf 12147990661)) (node (lf 16577454263) (lf 9150368779262130241576) (lf 16577454263) (lf 16577454263)) (node (lf 121510330785989) (lf 9372081032898448162936) (lf 121510330785989) (lf 121510330785989)) (node (lf 1135043461982748884) (lf 1125976880843964428) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 14832345229) (lf 1144050657881211000) (lf 14832345229) (lf 14832345229)) (node (lf 8523341871) (lf 9298059827641410191404) (lf 8523341871) (lf 8523341871)) (node (lf 138003407855819) (lf 141301337702414) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204713140443) (lf 1071964470836232206) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 26940786647049) (lf 8043483061248158040088) (lf 26940786647049) (lf 26940786647049)) (node (lf 4899512329) (lf 9298140893534214635566) (lf 4899512329) (lf 4899512329)) (node (lf 1777825) (lf 909818394999078950) (lf 1777825) (lf 1777825)) (node (lf 3211529) (lf 9076870025646728658970) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1207006484530167821) (lf 3211591) (lf 9076870048736472842308) (lf 1207006484530167821)) (node (lf 11879686289) (lf 7600842271570151194654) (lf 11879686289) (lf 11879686289)) (node (lf 5436465225) (lf 9372081006510169096264) (lf 5436465225) (lf 5436465225)) (node (lf 9372026984762366017742) (lf 7453178234893030866952) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14429905055) (lf 3277173) (lf 14429905055) (lf 14429905055)) (node (lf 16711622837) (lf 8043681228427855724584) (lf 16711622837) (lf 16711622837)) (node (lf 135804250415315) (lf 738678858701897736) (lf 135804250415315) (lf 135804250415315)) (node (lf 69826975031351) (lf 9224110704167666089996) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1319069) (lf 7526983229984559317008) (lf 1319069) (lf 1319069)) (node (lf 96718788214909369626001440) (lf 8855401020266358947884) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820701) (lf 747682203089248282) (lf 6241820701) (lf 6241820701)) (node (lf 8389615677) (lf 1108013059601661966) (lf 8389615677) (lf 8389615677))) (node (node (lf 128104984289445) (lf 6346391615862070296604) (lf 128104984289445) (lf 128104984289445)) (node (lf 1044953874296242312) (lf 8855392017465150701620) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16443547813) (lf 1157536168062566468) (lf 16443547813) (lf 16443547813)) (node (lf 3522833) (lf 8781532974780047196196) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1155205) (lf 3309861) (lf 9076870031144286797860) (lf 1155205)) (node (lf 3020201997) (lf 6862972507520915324956) (lf 3020201997) (lf 3020201997)) (node (lf 8634058123378647646346) (lf 9372080996614564446262) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136904835915945) (lf 1044950573076250706) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 43433863553039) (lf 3490133) (lf 9224480037820018114642) (lf 43433863553039)) (node (lf 16443187381) (lf 7600959365160463040542) (lf 16443187381) (lf 16443187381)) (node (lf 50033618231379) (lf 9371909873022863589454) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255348851) (lf 9002758780282980319240) (lf 8255348851) (lf 8255348851))) (node (node (lf 50031738724379) (lf 3416479) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124085) (lf 9371927866530652176424) (lf 4094124085) (lf 4094124085)) (node (lf 16711885013) (lf 1157516373094875148) (lf 16711885013) (lf 16711885013)) (node (lf 66528440295481) (lf 882790193923571726) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1026915284316102788) (lf 7600842263873569800208) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1613893) (lf 7527109347266800336942) (lf 1613893) (lf 1613893)) (node (lf 6375989279) (lf 1157559254988521498) (lf 6375989279) (lf 6375989279)) (node (lf 140204578824415) (lf 8560036932408750424090) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 84122371432583) (lf 3309867) (lf 9076707902657212792870) (lf 84122371432583)) (node (lf 3154436111) (lf 8043708243428550230044) (lf 3154436111) (lf 3154436111)) (node (lf 121509793800333) (lf 9298239979323086733370) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389533773) (lf 1157562559160598638) (lf 8389533773) (lf 8389533773))) (node (node (lf 114910844559497) (lf 3195235) (lf 114910844559497) (lf 114910844559497)) (node (lf 1396180759832100919) (lf 9298275992726942973982) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 1744981) (lf 9298276023513268551766) (lf 1744981) (lf 1744981)) (node (lf 13724936103172250681428) (lf 9076842994153359736840) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 981886983818403978) (lf 981891931754414110) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 16980091061) (lf 7527091331768779194412) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608357357961242) (lf 141297579147278) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732068443) (lf 1125990074983677966) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 100617059360903) (lf 7896125277042280857616) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412634141899923931268) (lf 8855364992568851546158) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106390194915959185433296928) (lf 1157536165915082788) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3187075) (lf 9076707896060143026202) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7379454317793767399556) (lf 3440961) (lf 9224480013630762303526) (lf 7379454317793767399556)) (node (lf 3288719401) (lf 6420241643651337650206) (lf 3288719401) (lf 3288719401)) (node (lf 7449731087) (lf 9298113886230101524552) (lf 7449731087) (lf 7449731087)) (node (lf 1648386740299874350) (lf 747672307484442632) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 116558702772356) (lf 3244399) (lf 116558702772356) (lf 116558702772356)) (node (lf 8120639543) (lf 9150404808059149271080) (lf 8120639543) (lf 8120639543)) (node (lf 14295916741) (lf 141302814277665) (lf 14295916741) (lf 14295916741)) (node (lf 1135041811574325428) (lf 7453178237092054122508) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 52228882915343) (lf 6346382602065745772560) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325087) (lf 8855355984270085161004) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029675210) (lf 130852689133582) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204578791611) (lf 945866977925742606) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 89464347826477860678582280) (lf 8043492068447412797464) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 57729259970569) (lf 9372026949020989390894) (lf 57729259970569) (lf 57729259970569)) (node (lf 2900082) (lf 1157552658723962918) (lf 2900082) (lf 2900082)) (node (lf 3244301) (lf 9224480007033692536858) (lf 3244301) (lf 3244301)))) (node (node (node (lf 95118293049483) (lf 3342663) (lf 9076743951245441122378) (lf 95118293049483)) (node (lf 16174686353) (lf 9150368773764572102686) (lf 16174686353) (lf 16174686353)) (node (lf 7583965261) (lf 8855392030659290234956) (lf 7583965261) (lf 7583965261)) (node (lf 9372026984762097385646) (lf 9002704737087451774984) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 117659959279768) (lf 3252619) (lf 117659959279768) (lf 117659959279768)) (node (lf 1531963) (lf 9371846801737359360040) (lf 1531963) (lf 1531963)) (node (lf 16577650899) (lf 909815644542287880) (lf 16577650899) (lf 16577650899)) (node (lf 13798732086116386258998) (lf 8560036924712169029644) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 29140078370853) (lf 8855148803294062952464) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564833) (lf 8855419034664868462636) (lf 1564833) (lf 1564833)) (node (lf 14832853205) (lf 882794047985975322) (lf 14832853205) (lf 14832853205)) (node (lf 1153060609606975708) (lf 1126030756914511886) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 128104984289417) (lf 6862900449926877265948) (lf 128104984289417) (lf 128104984289417)) (node (lf 50033081294923) (lf 9372026952319524274228) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577798375) (lf 1157552660737228868) (lf 16577798375) (lf 16577798375)) (node (lf 3424537) (lf 7748542328248197529636) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1613957) (lf 3227943) (lf 9224480012531250675748) (lf 1613957)) (node (lf 3020201997) (lf 8043564128240474112028) (lf 3020201997) (lf 3020201997)) (node (lf 42336231399437) (lf 8043708259921224646714) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803241) (lf 1157555960211685458) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1216014783430770703) (lf 3490139) (lf 9224480056511715786868) (lf 1216014783430770703)) (node (lf 1482917) (lf 8043708244528061857822) (lf 1482917) (lf 1482917)) (node (lf 6107603027) (lf 9372026966613175435342) (lf 6107603027) (lf 6107603027)) (node (lf 8255332435) (lf 8560172030501967134728) (lf 8255332435) (lf 8255332435))) (node (node (lf 6107389979) (lf 3383707) (lf 6107389979) (lf 6107389979)) (node (lf 4094074925) (lf 9372062974519473537064) (lf 4094074925) (lf 4094074925)) (node (lf 1794139) (lf 1157536164304470028) (lf 1794139) (lf 1794139)) (node (lf 113643749955257345633878072) (lf 1071941381091704846) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 30239724216359) (lf 9371729694952907980816) (lf 30239724216359) (lf 30239724216359)) (node (lf 178126521434181) (lf 8855274920576303972398) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967070927) (lf 1157560354500165658) (lf 14967070927) (lf 14967070927)) (node (lf 9445881521099733975230) (lf 9224119719063502241818) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 110512261111943) (lf 3391797) (lf 9002956955159259398182) (lf 110512261111943)) (node (lf 7449468943) (lf 9150566931048665137180) (lf 7449468943) (lf 7449468943)) (node (lf 990906280989769868) (lf 9372080998813587701818) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 200119438671948) (lf 1157562559563251828) (lf 200119438671948) (lf 200119438671948))) (node (node (lf 7674638256168252833928) (lf 3342691) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16577405111) (lf 7527046293573482151976) (lf 16577405111) (lf 16577405111)) (node (lf 64327403610181) (lf 9298239996915272777818) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104933028053) (lf 9224479997138087886856) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10478020867438799962124) (lf 927848737299611694) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1564735) (lf 7600896322462261133356) (lf 1564735) (lf 1564735)) (node (lf 121510733439131) (lf 141298384551950) (lf 121510733439131) (lf 121510733439131)) (node (lf 69827243696187) (lf 1044926379994693646) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 1035927981128999046) (lf 9150512881256066826256) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 179226167328840) (lf 8855392014166615818286) (lf 179226167328840) (lf 179226167328840)) (node (lf 2105567) (lf 1157552658589745188) (lf 2105567) (lf 2105567)) (node (lf 3350935) (lf 9002956948562189631514) (lf 3350935) (lf 3350935)))) (node (node (node (lf 111061010317451) (lf 3547567) (lf 8560235113882099269700) (lf 111061010317451)) (node (lf 3288670225) (lf 7527046288075924013086) (lf 3288670225) (lf 3288670225)) (node (lf 1071978771065200842) (lf 8855419050058031251528) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 140203907735727) (lf 1044909887320080392) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10671562887) (lf 3342703) (lf 10671562887) (lf 10671562887)) (node (lf 3825541145) (lf 8855274917277769089064) (lf 3825541145) (lf 3825541145)) (node (lf 14832804037) (lf 725156514947497992) (lf 14832804037) (lf 14832804037)) (node (lf 66528440377431) (lf 9002704739286475030540) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 10551960982613844549646) (lf 7600761199080276983824) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 17114325175) (lf 8043708252224643252268) (lf 17114325175) (lf 17114325175)) (node (lf 9224362949183415074970) (lf 135247849332750) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1144052860663447738) (lf 1107996566926999566) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 92919941079177) (lf 6715398552731947221016) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668906181) (lf 9371765743541136310324) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925351) (lf 1157555957258895398) (lf 1925351) (lf 1925351)) (node (lf 3244303) (lf 8560036937906308562980) (lf 3244303) (lf 3244303)))) (node (node (node (lf 112710479126669) (lf 3195211) (lf 9076843030437243453514) (lf 112710479126669)) (node (lf 12483739828) (lf 9150404802561591132190) (lf 12483739828) (lf 12483739828)) (node (lf 7583965201) (lf 9150548943038434689100) (lf 7583965201) (lf 7583965201)) (node (lf 7584211025) (lf 7231862342004387381256) (lf 7584211025) (lf 7584211025))) (node (node (lf 1261056277933719577) (lf 3424633) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 8254906427) (lf 9371864816135868874792) (lf 8254906427) (lf 8254906427)) (node (lf 8120901719) (lf 1157552656710696968) (lf 8120901719) (lf 8120901719)) (node (lf 136905775308983) (lf 7748515293456293724172) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 160532187643941) (lf 6420241635954756255760) (lf 160532187643941) (lf 160532187643941)) (node (lf 1548449) (lf 9150666019036560490540) (lf 1548449) (lf 1548449)) (node (lf 14832804045) (lf 909815645750247450) (lf 14832804045) (lf 14832804045)) (node (lf 1153060609204125884) (lf 6125057707475405668378) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 8560081976655523119240) (lf 8855148809891132719132) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 181425459019851) (lf 8855337975369133785142) (lf 181425459019851) (lf 181425459019851)) (node (lf 16577781927) (lf 1157559257807093828) (lf 16577781927) (lf 16577781927)) (node (lf 3375389) (lf 9076707901557701165092) (lf 3375389) (lf 3375389)))))))
set_option maxRecDepth 524288 in
private def p41428 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15643da85cd220e138c86e85eb047203046cb8d7b1b1e12f433e8bbea2af03046b650dd833a0de41c5824b22ae1a642eb80c1117243746b687bb043220cc105515787020e2c11382391786455c8acc2191b85455e3da87af22ae2cd2883c5e70bde03041c0838b044e0e1c0ce81fd0f6a35b48838d8ea2af2cbc3248b2708022ca2877d0f10b8e16fc35285590726432c2f250c3a196171c2df86a50ab2430c1c990f10bc9430e86586a50b8e16fc2ac839321e2455c3d887af0ebe0bdc2f485ed21de38ac8618e28a1df0bdc2f883810716089c0ce8379049617b48ac8e330d3242f487751598bd20e1c1c5819d0be207f43da87b30cfa08e45e98acd1786182c5d683a5174d455e0ce87b507160e1c1c08e1f0bca17c42f48dbd03fa089c70c91078396086433e8ac2a1e31a94865819d0f621ebc1c583790bb21d7c17b824b21e2387c11c90ad10661eec45c90f31c42455c8838e18a2af17dc860514d8726006c21883baa1e3432c3d887af0ebe17643d990f12299454e8a9820aa2ab08648a9c18122a3443c417514f8182364a8a6d14d0d3203046cb514d85ee175c45c87bb1066030486e8210a29712f41d05149804600328a3c8a3111d45162eb88bb111b236c4465143847208328a0c5d7227f207448588b6a27b072c0bf513b848206a289cce39097a3802352d0cb0f621ebc2a786a50ebd44de2268e34a26b0f341e0513380360032898c01d01b944be211910ca2531354367510f921220423eac9090fa9443688683fca1fb42e444050c98f661ec426c86ce95a300ec05e46a585ee147c35285d915a2383486490fd0426083c41b87bd11060ffc882c44f1ab143f61ca90fd041e20dc3de888307fa108c20e8d291bf6006c26b83baa1fb087410c8d2921fa3702864ce0d08360ff444187bd106e43241084ad18d4a0bdc28f8ad0a18b1bbc5ed50a7859a1c22568d0c50bb22b44884819d06f20e2c12591050bee08e485688370f7a220c8538e0f1c16441e33e9106a20b06741bc838b0496176411c90ad220a20dc2268bd8a2131ecc3d882a10da143d645e8bd9a2020ffa568c5d9033a0de41c5824b047242b441987bb11722f6488285f722122b425ecd0ad106e1ef4441823907020e2c113819d06f2092c1fe8bc38f6a1ec488790f4958b22e487346a586f206741c5824b05ee0e5428f85d10b8e179456286a50bd617a421c8bd922520e041c582270f6a1ec45e18db6a25b0ff4895d115073944a68568bc1221720dc880c8a311052f661c0838b044e1ed43d88daf178708e488046a5833a0de41c5824b0a3e43e45e18239215a20cc41b87bb0f7a22e4441910917822f642f686a5221544266db81cb1c152f666d781cb1bed2f0e28f85ef0be208e48568833106e1eec3de88b911061a947078dff178310741fe46a58f661ec43d790e717822f642eb91090d4a1c142568bc297831ecc3d791290bae44243548705095a2f02894c6a30bad441e3da87b30f62441a893c6a3221b220c2eb87bd11792b460ce83790716092c3da87b1070e0e0411381fd04722b3456886391579442e6e181cb1c552b161ca85e51c1a0bdc28f87b30f5e44340ce87b307160e1c1c08e3522160ff420e8dfb0be217b42f482271b8207f47198e2904321c440e58ac4a21738d444088830f761ef445c883721ce43bc2f78e32a1971ec43d786332196442c3b05125a2260a12891c44d22430ffc88fc3c5223b438443f511b883a44661fe83a1222b21f4888c90910c1442e885851f033a0de41c5824b222a445c0ce83790716092c86490cd2221445e1578284a22b147c142823922221ee440e9113855e06a2888c83110fe08341fe910f8f6a1ec431d863d17a9442e2e385bf0ab206741bc838b0496177c2ed87b30f5e383411c910b220a443627b8704a20b4414709510b916e22e43dc87bb103a20cc1068213043208746db8d1f00320a140cb82af0386068a882c7b50f661ec42e885c707160e048738e0f0d9e1b4426a8439054236dc113910184322c9c87acb330c6e2cba865c6330bbe176c3d987b10f5e0bdc865870721ea383470990ad105e20cc3db87bb102222e48738e0f0da20a1c15090e91b6d43d62ed82f706f2177c3d787b321961c1c0ce838b04961ed487a9101047242b487c88311066070c3dc87bb0c4a235445c910522131ed43d987b11c7238b433e91078bae2f4c3518bd4a20b439c715867d2207113432a510185ee176c7198e3521ce22e43dd8833041e43bc10990ff843a34a487ec01921f70a7c0cd50f9847242b487bc8310f7220740d250f58bb643ce3d987b121e30a8c36850efa15a083c876c2191b8143ae20e83a0a1d308640c050e78d2a175a86bd0b10421432e86590d6a1cb175c1e290e3916e4386485886ea1bf20cc10750dd8472364a86dc5d72176084286cc8f71065435e15782f7216742cc10850d5855e0bdc85b50d390661a54868c7bb219f22e42eb4b8b8f661ec45c58bb90d622eea866c7b9103a06a2865c239219308dc6ac50c78c7618f465f50c591721eec41990aca18742b434c90bca18338847118e1f0d2a42fe85690bd8bae42ee41990b991ee22e285bc239216b42b4859c1a9216320c4857c90b103942b611c8210a15708e40d450a9847238a2853c44d07fd42962ff8706a147387c11c8dd4a14311ec13086090d09) (ReplayFast.packedGroup 6 0x20a447f87c30fd21ed46098637180e18e459c85d10b8e0e2c1c0923b246a110c11783a507c605d471581d90db2060c56c523580c202044d3816b2469490e1e19241873e48fe888886ca47b0b841718ad90096278a91dc26104c62b6402489a6a4731ebc3da8c130f62305c1d192378c6e301a91ac47f016548ce2998e06a4631fd407f4915922e2452917d0bd041d48b62e8838d0716020405f522ba4520e823dbc7b710220602914c86b244f20640c05225a2de069a911c81710d3228c43452218f5e1ecc60a87b518261814602860715b2012c8db80da8ffb1f243fe521f822e1cec6d3521d8aea051290dc39d2433175c4308677921222d233ac6770bbe19d290bc313050948562268e36a42717bc8845211859a1c1a907c5fb0cdd48361898130a4171ecc3d785fb0e09482602c800ca25b107c89647cd8066206c48487cca40f1ec43d7875d0aa61a92889c82522260f0a902c38b06f2009c12452038afa049c0a8412b86ae04ac0b0520184da060c0fd51e9891247a28ffd1c5028947462df87af23a147f6241800d07220faa8fdc3790b7e05828fcc125001947de2f483baa3eb016404551f38f4e15943a0891d8b6e1e3448e88a6a3c305bc2be91e0a3e320fc14851ef82de0cbc1a9838ea3db17ac0cc51eb84ca08aa8f4c3a307d5479e1338059001a04c48f2c355238547862cf85d4952f0e44241859f23c22a5c2ea84010a2a0eea349c7b5091e1a4a68dc1ad03f5346668c8d1b071d478e3da8692a3c315dc2bc83baa3bf100423051dd90aa0dba85dc5d7217608328edc67d0ca92a5e241846094db2a5c04b809514d92a5e54b8093174947660fd82050bf207028ebc391077147560c18204a3a7201c18287c7109d47462308467239f18c433851cd8c6a17928e5c059010d47263e488b2a38f1f0c47f51c58b6e200448b88a8a38706b412451c18eaa15728dfc917112122be3e388af0b6d16ee2dd8460923b247c48e51bda01614bc80051bb8a361caa6d7cdaf1b5a0e3a8dcc5e907710b0e18782c305091886310872ca36f09b419991b5830608926e3cdc71b920e3a8d9c1450522200c8d8c901108146be2fc85e4a35b17c421c51ab8b0a1dfa8d4c7990ce146361c8918ca34f1a2433951a5853e03528d1c3fb2216083a8d0c2c3071d2226444881ca27f175c89f81a4a33f027c8cec7df10e1464e1949192a33717ec2f25199813e207c3efc8f70fbd465e3c985fb0e19211e48f8846a32b18bc2f247918f4e1e428c9c7a90aea0dbc0a288552323245c40048598f5a1a141b788e511ce21628c7c7a90f5a19028c6c4d70965462e47b890ca31316dc44e891f114d461e14f82a31dd546162f785e4a30720bc464c9091191460688583fca2ff1edc464863ea2fb0ab40cd517b8f6a1ec43d78ca50c9632725d7c7b117862eba5d8c7b50f621ebc5ee8bd70c6e2ec28bcc38b06f218c41254ae18ba2171c011800d002a003c2214adf87160e04010801b045d1ee63da87b315c22b6c3028ade8d4b06743da87af07160de4352862f0f7209243385177a1e20f028bac8a310e9458e27280faa1bf139415780fa8f731a9431787b10f5e1d7c17b85d90bf617d48b18d9f1b1e1ee40e181cd039633b46b680132212065c6cb821321ce1ef645c87bb8f76437a3dcc6a50bf6458c6cf862f0f621ebc3ae87b50f7a360c2a78d8b09d645dc41887b9103a21bc0d29175078945de35291630c5e1ec43d7875f05ee459c69b5173846208428b3c23704211ef635291630bf6367c31787b10f5e1d7c2ec82f70eba147c3da87bd0422083c1188675088a0ffc10c88811ada1eec88488b921ce365a8b1c6a50bea17ec2ec862f0f621ebc3af82f70eba147c8b191671c2638b48b987bd042208dc6b247bd8f6a1ebc41888370f721ef440e8883034a0ffc8bac231088a19d28b9c1c3039a072c6838dc5002645ae14f8198a2cf1a9431787b10f5e1d742e385bf22c615642fa85d90ebe0bdc28f87b50f66459c8b586750462084441888330f721eec40e886f117206a40d2917322ea182466586eb0bad45d6352862f0f621ebc3af82f70f6a45ac33a8231042220c43dc886f103a06a441987bb11720f0c37685d6a2e71b9c30583c2a2e306940bf916fa21e206a8b6c10501ad45ae8b191698b7e174423051678f6a1ebc70591670422083c1188675088a0ffc10c88811b7e1eec88488b921ce38aa8b3c7b30f6220cc41b87bb0f7a22e444183fd21ce107471591291bed458e0609162a1871ed43d990c28f7f1efc41c51638d4a18bc3d887af0eba153c2fd85d90ebe0bdc7119163046e353a8b2c839073a1efc4355163842220cc3dd88b921e6439c710516187fe442c108515fa23a0f028aec7bf1049456e41283c522271efc43b47dd92161f72883c013032d43d622790a2a1e321d44518822a1df17d431150dd878e0f341ea8e011a0e00541db50cb802a0032607c7b50f6618243058c0ea18343041e250c38c12182c65950c190de22264858888a14743d42eb4bbf91ee2202352c7b10f5e432c3ae90cb0f621ebc35290f1218643bc3af8bbf1b26030470f48198f7e20625dfc2f7177e067485183790716092c3da83872182179c2f78e1903fa36f433e81cb159943060ce90a3042220c43dc881d0f661ebc86091130e0d2efe0ce83790716092c17b85c70b7e)) (q (ReplayFast.packedGroup 6 0xf3470084eb1be537366e683cd2152375a6e6cdfb0472373265dc6091975497e705844d1c514976168870698f70ca40a2494398f6250c1ea8df6a45b188c01f8624a36b1ed43d791b50c0a48b28dac7b50f5e46d463451d587160e1c8ea524f8b8e0e341c0924f01ad496e3fb89011155496625b80d6a4af1f143f55255923e202a929c5b7114e1f2c405815aa4a304144f651f7803e47da925c103144a051247ac90b11e9491e151924585920a0291ec7e72426269c624523b80b247ea91bc10501f1302e1c88c0a98f70f3c4a14c498f6a1ec43d78c4918f6333291ac0192463016c006522382f2488c1cf522d8c162c6a90ec5ef033147c6700841d1c2546d63038af6a3671ecc3d880c7018a1b4a65dc02f19fd32363d987b10f5e333c3738cba99131ec43d787b5199a0e2c1c0822f18f718ec5c44c498f6a1ebc31b8c158c7a2e0a609c7b50f6617442e6838b070e07ec1f585f90c45302e270923a97d3009c0064b5d87c60eda57fc3a1153b488c0bf47ef8f6a1ecc2fc81eb0c491f263e487ee8fcf1f9c4d38c0a93cf0efc4dcd0e30bad1ef62eb82f70f791f9e14f87b30f5e32343da8c890fce2bfc3038c0500321ec46478be903321ac42f785eb1c551f9e0ba87af0f6632343d88c8f0f6a32243d287e71892141c302863916ba060c5f486b106460b7438f88fd0f8247c23f3c7af0f62323c3da8c89182a1ebc3f3804b13ce01244dc87b3191a1ec464786b123691f9e60280190f5e1ecc64687b1191e1f9c35886af17d231ec0c180d30ba20e341c580bd01211f9e3d785d1071a0e2c3f380bd137128d60b391b28fcf1ebc3d88c8f0f6a322460987b50f5e322423f826302d6301403081750f6632343d88c8f0f4a2fa419182dd236a279c148883f10821f043e187e710aa200c057836f153a487451a4a9d8f661ec43d7838d028e031c8fd86d3153a05546cb51b58f661ebc646850b05ba1ec4647832302d605d4148883f0f8248c287ec50b020533d62e885cd007e0fc2605c7af0f6a32243d88c0b191d30565f48c138306302e31c8b5c980f17ac3da87b30bf207843124c0587020e2c3d787b519121ec4647863904562d725efc5d721fa0fea59cc39d15b3488c0be4a259002245c3fa49e38f8a23924d3c38b0702089a316c62d0bb218aa4a1ccf5079a33fa47fc71f07b2240c43cc8e710f121ee01086d9802a081203ec7af0f6a304c3d88c1711fe1ebc3da8c130f62305c91b87af0f6630544a189e305c605a436c8c050a0e1ed46098a2500fa02044d38263248e48d203eca250f5e1ecc60a87b1182e01f43588bdf1286278c17187b518261b6460286050a0e11ec2e885c707160e04221822f072e05d40c183d915b221ec13081d915071f24416407d8f5e1ecc60a894313c60b8c3da8c130db23014302850708f61ec460b87a50ba2171c38f86371206301c3e28879144a0f6403e8397088528963d7894313c61b646028029005a48b44d3494392861ebc3da8c130f66305436c8c050c0a141c3d88c170f4a0e2c1c08c0b167203340638bdf144a0c8c16e871f150623f411787c102ea47c259cc9430f5e1ecc60a87b11672305a605c7af0f6a304c3d888ff182d2ce635880cd17bd23fe31c8b3880fb01843d787b518261ecc60a86d9180a1814283847b0f4a0b8c38f88ff0f862a0c0b487e9144a01f44d3826301652a0e03087af0f6a304c3d98c150db2301430285070f62305c5418637134e020460349438f5e1ed460987b3182a1b6460286050f62305c4a18c0b0d5e46d400f9201877246e42f68e2aa36b1ec43d78c170f66305460587b518261b646028605128617442e383870c6e301c21c844300b6018431c8b390102020c04289a7144a46d417082e305ba2b644f18bdf001a00f401392008db31ebc3da8c130f62305c36c9236a47717b4910c01f077520a600b800c8db31b6401485d10b9a20a41f54a838f621ebc60b83290aea1ed4609847f04c605ac3d98c150f4a0e3454151b58f621ebc60b83290aea1ed4609847f04c605ac3d98c150f4a0e34357850315071c7c47e88ff0f821f0c40087e91156050c05785b70216055c8fd8a8290531ebc3d88c17248a1ecc60a87a5072e0e8c60586af0a0615b441486030e3e23f43e08891098d20a636c80290ba217341f846d98f5e1ecc60a87b518261ec460b85d10b9a0e2c1c388290c06181c56c91b507e6081431c86370be22ce4603818307462f7c36c86b11a0946d63d791b5180e1ebc3da8c130f6218dc60b51b58f5e1ed460987b3182a20a43038ad90092269c02589e3008600fc91e923b128617442e3838d0702492c221843f07460e948da92211672018c512924f82a2493602e800ca36b1ec43d78c170f66305460586af0f6a304c1c583811a5618e436c91b51671492e3d787b5182611fc3d98c150a1605a403092498166491e3f487c324731fdc08048298f5e1ed460987b1182e17442e386390c6e2ce46039245105248e42218061010202144d38a2502d6098c2ba8329246a1f9c3e08801028949163d787b518261ec460b8637180e18e459c87b3182a250c1c5838707020b8417182dd247a2b644f18bdf03064804064822f004e01ec00648298f5e1ecc60a8c0b0f62305c357882919fe34142f386ce90531ebc3d98c151816140c3d88c170d5e1e9438f89030f8a) (q (ReplayFast.packedGroup 6 0x30f43038ae48f83045c0878aae8c3317b42f244798f5e11e451145af8606083a23cc7b10f5e2f745e8921f17450ee608b8da6817f067c6eb40ad815a2594034898e815b01940338a12814b02fc0118381015a171c1c687af0f6a029452480bf002205444a682918522003205fc479015a0ee405f8d2a8773186405685c70f621ecc2e883b90da6138422143b98f6a1ebc05685c7014a29240698cad1a3616bc3d98ccb236627ac171850b0c3211e44a687a50ba2173422183970bda131c1dc889107e21f0430188fd0e3d16be3d987b1019e034436940bf8f5e1ed42e8838b071a02b405f89c508f216ba30cc0ad071a1ebc3da923d08f234ac2e8838b017e27142d7cd050146357223cc7af0f6a029452487b1199a1ecc66586af0d6211e227fc013001902a643083a0814f0e041bc86330629029605287c11002029c3d787b5015a0e041c580a9045e08745c143f387160e043f3822f18910db62f883b8852317442e3838b070201740a2c22b087e038662487e6815305d405287c1107e1ec43d787b5199a0ca43d98ccb01520a7c5fb40c789ee429a054c6b105ba0a42053c7af0f6a1ec466683290aea059c0a240a58f5e1ed40b387b319961fd405289eb0a160b8c07f40a5815a1ebc3da85d1071a0e2c05289c5020a02fa052c7af0f661ed466580c7196a13fc454880d0f6233342ba8167015a1e94052836705ae01f40708105156a164c2db815f0156029c67040a591fa1ebc3da80a517ee1ecc66580c7196a13fc05488550f62333419481670f4a0dbc934871b0dce01f40708ab5068609ec61c40a98f6a1ebc1b6825f04ba2c6c5c187af0f661ed466587a524d20414054871e818f1ebc3da80a517ee23f442a87b1199a0ca40b380ad0f66332c3d285d1071a0e2c07180e9156a01f416b834906de49a408280cd017e32b44e2850304be097438f8b1b170602a630191d4814b215440687f50f621ebc3da8ccd0652059c05687b319961e942e8838d07160b7406389eb07e616bc27f8cb501c603a455a807d06920dbc05d89c5014a02a21b4c0e7001902963da87af06d202940af80e3156902a63d787b50f66332c1f9850718d213fc65a85af0fea031c4f582dd10aa20343d88ccd0652059c05687a501c603a455a807d06920dbc0af825f01522c6c0258ce087e71ebc3d987b519960b743d88ccd0d621e9447e871f0fea031c4f588a9144a180c3d787b30f6a332c16e87b1199a1ac414383290aea059c09d80ad129a1e942e885c70b7e0e341c58387020a02fc4e28065180a0fcc63491b508fa080c10285b7004e05d400e9131001a0a44932884109ae1f0c401891902821dd4085852b0c310fce2e885cd07e6007c1d180dc944b180c3d787b30f6a332c16e87b1199a1ac41948575015a0e2c1c38a35020a05d4670820503aa2c6a063c2dd02ce142c07f40ad8f621ebc3da8ccd0f66332c03080ad13d605a428582e3144a1ebc3da8017018e253460a800ca3ff1ecc3d785ff24b944a60b4924a9a371ec43d787b5199a15d42b68a4901a632b2660c7b30f6244a264fc9010fed31ee2e8838d071602f25ebc89710512896524857518f6289407f485790ae0dba44bc38d24751866397855b1981031e06385d1071a0e2c01180bc818f008c06345718f6a1ebc2e891d10ce9031e44b87af0f6a271405689eb0ba20e2c1c380c718d200b423e86190f8a080c4a181ad036a47442b847c58f6a1ecc3d7838b070e17d431185db0bd6346c338461999ce1ed43d785d10b7e119c6818457193d031e3da88970b9a17441f58cf50c320e2c1bc80c70ae2470c8e84571912e1ebc3da89c50f66332c05689eb0a1605a403087b1199a1e9464f919317ae19d404b82591ab202bc229844d0fd6352c3e28431115a1f9c2b885b6a3270e2c1bc91c2912f1ebc3da89c5015a27ac0b48061163600ac12f8023112e1f0c3f480c70165225e01587af0f661ed466582e30a1605a491c47c782d2492223cccad01a62fda15ac7c7112d031e3d787b50ba20e2c1c680bd138a17342df847308fa11e464f8c690fce118421883ea815b01843d887af0f6a33343d98ccb0f4a17441c6838b056a037c01180e501ce031c55a807d0e1232d405e8a4902ca0b5c1a484ff0b261b9c4e285750652464c8ff80ad1a0d0ad603080170f6a1ebc3d88ccd129a1ecc66585d10b8e0e34006805900b630548fd8a49156a059c2ba8c7b10061f0c4499269056a499c03e923d01d210e465a839709c213fc2638caca4d31ec43d787b5199a1ecc66586af0d6232b40668bf68f9708fc6ef42b58f621ebc3da8ccd065215d40b387a50b8e16fc1a482b502861ffc40387cb0f8e202c48d815b0eea163c397855d19810ad61a487af0f661ed466582d70f62333419485750f4a171c2df81111982157439786a50eea0ad44898845923e2112933c7b10f5e1ed466683290aea0e348fd8ab50f66332c3d285c70b7e365c6ae811102aa33042ae872f0d4a1dd46f0891305921f2c03e884505ae0ad2063c7b10f5e1ed466687b31996031c8d98cad0d5e1ebc3d987b519960394073807d0e1232d43738e38982b1ec43d787b5199a01e403b8c150fcd47168e28142a4cb1ed43d785d10b8e0e341c583810876102402e8405198202ec0a891fb193e27145248ab5012a044469b5263920a498645887faa153) (ReplayFast.packedGroup 6 0x15602b800100a9040e0b382df02050976016825d00c61f1a363c6c70bc9263e32a83fb12cb440446e49518b421e8a47fc5a709f523a65ca90c5178d0fbe162828506ae03ca1f6c3ed0b960fba472c33d0ef9218624091de905b12242bc85d48d0b1eb4342482b892202ea3bdc6cb0b021dea414c38f052608923fdc0150bd22d723fcc5b90b7a10fa3fbc50f0b4a120c2ea47ed803a47b23e2c39509b212ca2d9c2e30a1616dc92d80fe8b63016c20941458ba2171c1c583810289140e11a88588987444c0d34471887e0ed21f9c29f24890a4656c839e835b0b2407d413f802e036a038cd5d1aaa1c446b2404ba282069a021c8bf0bad010602587af0f6217441c5838d008202f44e487b50f6601c44b285e9027e17e40d680430c4506b61c583790f5e1ec42e8838d008202f44e485bf08ce093c51a40438f6a1ebc3d885d107160e3402080bd139201c44b2804b0bd21ecc09f85f90c4a180c1cb8043014a11fc131816b199e1e942e685bf0c8e15c434281ab11ca305c47382d707e6240c3fc889523d232c4281871d0e3e1b6c64686b309f62fe424a80ff098627b42b780c5149504fe02587af0f6217441c5838d008202f44e489650bd21ed43d983870f8a07ec03fc5f50c4901c63d787b10ba20e2c1c68041017a27242e6837900e20fc460387c50bea09242b8407180861ebc3d885d107160e3402080bd13921ecc66780a518de18140388d5519fe028c6924071809617c43d787b10ba20e2c1c68041017a27243da87b3180e01c2025c0430f5e1ec42e8838b071a010405e89c90f6a1ecc2e683eb009631bc4a18c070bd601c687787c4809717443d887af0b8e110c6448c8e808706b43d887af12a2010c5eb8aba808706b43d887af12a2005c91887b10f5e010c5258061014a17441c5838d008202f44e4847f04c61ed42e385bf08c2329404a813f1a96042c088810f198e30fc2ae844d0d4a1d6c6ac8d3f0bfa19ba024c43100b60222021c1ad0f621ebc4a888290f5e1ec4052807700f22e2431d8c8e80831ec43d787b3199e029401480410c0a181c6378b211486012c02489ed139205a4171850b08fe49243d787b1014a1ecc66780410c0a31bc3038b210092272402580430ba2173430183e9035a01c403087b10f5e254403f8a4b10c201945c48c8f03060e8c06d407f871a171c1c0829102a101c603080a50f5e1ec43d98ccf008218146378607164201244e4847f009627b428582e302d2010c2e885cd0c060fa45218029035a25441c685c70b7e0e0408187f712021fa40588071001a035c927815108c204844c78ca480e301843d887af07160e041d185b080831ec43d787b3199e284c47f8a13148611c41f1807f0f5e1ec402089c902d600a403888b10fda02c4059882b11d6217c41687fb0f66333c2d98b21009643f44f6482b814a1e9451186848b6701843d887af0ba2171c1c5838103b205d422185b1845e323c0338b8880e31ebc3d880411392284c238807f148600a43d98ccf014a1e9441588e90d0a191c3e2819d03d62c84023c2e103ad01065098029035a1ec43d787b3199e0e342e8838b008202ec0248047164227b417087af0f6216c464787b3199e142c0308951001a01c40398a4b171215cc52445b18f621ebc4a889c480ff00a43d887af0f66333c052838d0ba20e2c2d985b108fe11dc4e48c8f01760124023808100fe018459089ed1712292c1708a49864a44a2238ca13148602943d887af0f4a0e342e885cd0b7e0e2c6aa83e914462924342847f08e211dc4e48ca5191e02ec2188460949300a43d887af11ca239c92887f919ae1ec43d787b3199e0b8c87e4a43814a1ec43d7826104c62c8402489c894271ec43d78a1324a1288e3d887af0ba216fc323845708ce32923e2c5d10b7e0e2c1bc87c494271ec43d781ad12a203f4008804f001a17441c5838d01761ec43d7807500e6312464741ad804606b23e2c46704a228d20d6c0a50f621ebc3d98ccf142631bc30285d10b7e06b46aa8a231c1611842278ca4835b1ebc3d885d107160e3405e89c914261ed43d985bf06f218b43e28467146a06b41284a358f621ebc65280a517ba193451a4a238f5e1ec42e8838b071a02f44e480a50f66333c5098c6f0c0a00044a88d5519fe25944a180a30be20edc2188d248f8b1ed43d987c50c59284e3da85d10b9a284c4f5802307e217d48e887b50f6617442e6838b06f20fc41f585e923861892509c7af0f62288c4e48ca51426481451ac7b10f5e32943da8bdd0cea025c6ac4a3191d2289645887ec94470e342e8838b15a1284e3d887af014a0e2c1bc86470c9a2f74013825093d717442df846680771ed43d9838d0ba20e2c05e803b007218b2057c26308fe02ba080c1690201271603a800c91ff0b841718b21009627b2405c47b0c0a141c47f40c9819200323f5c0290f8d1f962f383658bee179209fc16b012a165c05787e50fd6247c473880b100a05741b2813e931f025455d4965814a1ec43d785d10b9a0e2c1c3820507e22c8465d8c6e929b08646df48fd80b220a2448c01f0019218605287b10f5e18e40318a4a90ab17b4660484182d20b8c28580ff24c61c7a403c8b1100d1f063e08a431462047450247c18f822a540888c32907f364c33e8d8e90070a8c14148018746110a3fac11d1b4d1f0e05287b30f5e)))) (q (q (ReplayFast.packedGroup 6 0x1a6c89b85ff04962e7439e8ba28feb0e041bc831507162d74181844d0fea20fc2fc85f70496367c4cbc78308f1220e4e4838106f20c544cb8211106e228c44187b50f6217442df845f242a308c610863707f5265e4e48da70b8e16fc2ae8e370f661ebc2e885bf07160de422f92150fea19f471785f90bee092c7208bb9177a2ed437186e5023a2ecc5c880ef14dd1fd63da87b10caa263c64e88d50c7a242c418820c8cd7003c8a443b98bc2176400d83b6825f1ec43d78c1f184a1ccc61140e1883a35ea039c86f078101c62ef87b50f621ebc1c685d10b7e0e2c1c0837900e204bc12783b90ebe1d74095807300b6103c20480bb045603844cd87b10bbe1ebc1dc875d00e6153c02d8a350d4a1d7c17b812f180a377c70f820f0bfe20cc71a88f70d3a433a039c3b9146a1a943d785df0f621d7c17b838b00e20de4097824f00e61ed43d98c391c1a374411f85f90422382c418845712162edc5dc886f0c0a0f021dcc38b00e20de4097824f00e61ed42e885c70772016402e8d1f1872383411f866b087e2ec410e8a488cd72e0c1dc44798f5e01045e8873b17450ee6038812f0ba216fc33587f508ce171c1c0838d00b605441c585d101760de418a91fb049e1ed43d88a430812282c11f83b908f229244cb8a1b1732320c0318d329417171c1c0838d02a2364c5ae8c051416296c0888b4094870e041c6838b0ba202ec1bc831523f6093c3da87b101c2290c4cdc23f1492266c597cbb70c722eea4cdc6491336025453a4a49965e19245944a438b8e0e041c6815116ba34a46028b3d141601944c147f58cd60e041bc8315071601c4097824f00e6360c61c8e0d1c2a017c11f8b4506062f0c03c8b968cd70e2c1c087f50cd630e23faca4907020de418a838d23f60e2c097824f0f62171c5a8805b02a22e5423c8ba10772290c5dd8bb50fea2e625d0c7b11c6e2d7460b43b988f21ed41dc864917992e56109812f00e208fc11b8e3716ba377c10785ff106638d447b869b219d2d461c08379062a0e2c097824f00e6383402f8077168929262e385bf07160e042ae866b80b608aa097c0710bbe1ed43d887af07160e041bc85fd1392015c335805b00ba1014207875d04560c54070812f149208dc5a88b9f0c722e825a8c0710bfa272402d87b10bbe015c202866b00ba103c3d7875d07160e041158379062a03840978a49046e111414282af0352208c45187e1013e2d4408e87411b4d2d463da87b1179a18e45e74a49843a345a097c12f046e2f0c593412f8f6237ac6348d7280e701c43d887af07160de41fa8c491392093c0398059146a04bc5ca8c6f028a301411f8a49177a2eec3998bb4828b1ebc5a88b66825f01c41c5807300b228d41bc83f51392093c62487b1025e2e540a28c6f16a230145248c83047e2e62641c2070e6a2eea5a8c5d107ea171c21f87b516a22d84594864b17b931be2278070972b01cc5c1c059172901ce1c5807106f20fd44e4824f1892177c3d987b10f5e017c5c186a50ebe1d7417b851f089e0ffc44188a3106e083c108823f1bbe01cc2ff86391c6a010465086dd21e92e0e1c58379049e0fd42e385bf07020c542ae8c6f19062e6460f823f1705320e1fa85c70b7e15741c691fb08a22e0c5468099173931be1fa85c70b7e15741c691fb0f621ebc5ae823f08a2290c5de8bbb176a1fd639a87f480e301c462485df0f621ebc1c5838106f2352c02d805d080a103c6878d370eba08ac6b4831501c20874634c30316421ccc5a14c4987ea30e261fc423043a2e2261cc5d10b7e27242324c3391721b742eb4b459b06385418185c70b7e15743d88b450f06384c2ff8dd10472305e5ce873317412d163d780a508f21934612407180e2177c3da87b10f5e0e342e885c707160e041bc8057049e35646a5805b00ba02ec6878151182e08746198b450eba1024070889716ad2d1669b87af07020de46b4831506062c945a2864f167d30ce3da87af015a2f0c327864b16c1305e1c0805b071608aa60ac3cd0739301610e8d2897f3077c0cb4bdd884634a25ebd18104212c865a0873516f52b962118d3280e31ed459083f50f660e2c1bc89c9049e3564572805917ae1a9469f85f90bfe355433e844d19362d840388219242634ea5ebcb2107160fd44e48379049e356457280591a6e171c2df838117ad2b961fa85d10b8e2b9421f8d0f047208742118b26964317643da87b307160e045908b9500b235641138bdd0d4a34fc2fc85ff221235540388bf78cfa113464d4bdd972a016469b8b2107ea171c2df838106f22f5e18a855d1ad2292c1818533183d2e561c5838104552e268c0820e87730ee4510c64f0c9a02921dcc7b508f219245cf8a210e820ee25c1cd930a6638da5aecd93060638da590c3f5139126d642a8e3e92df26544da809912dd2b962e885c7087e16fc6878d4b1a7e17f421184651ab211344de4ad18f06384a525c44d1ab1292669985d10b8e10fc21189bc94871ed43d78aa71542192c5374a358bbe1ec43d7875f025e1d72511c29f2261284e6418c810c722d524f6c5d721c60f024dec7e70f6a1ec463888978c922d4431c8c7480e7225c3da87b1176e2a8464e8093137a01d40398c710c7a2d824e4c5df0ba216fc2308056938b2e94627864b189526c653689b080af1ed43d7838b06f219d433785fd0491) (q (ReplayFast.packedGroup 6 0xe041bc86a506292b3e647807c9593115c62d407d904a177c3d887af0ba216fc1c5837900fa379471182491592119c71a8457159e303c3af4acf8f62209411b8bbb0f5e2ef4720869f0e6a2b3685e9166959320946f2823707160de412487b30bea38b45d88b0f111f2b3460b8acf0c0a2b2205fcb1116261814577407d8b9a16fc27d88250ba20e2c1bc8249017e119c3e5807d055e223c54c8cd7172f44ec40e890b1062083422b8b2f8f6a1ec4597488f80fa0abc2df85d1104a119c03885e10bbe17643da87b30f621ebc5d98bc517962f245e386490dba377c70f81a9089e208c70688a30832223c28f84ab096e1abc3678e328f9708dc3e540bf904a17342df84fb0bbe17d402b8445176202fc1578b0f172e335c11b81a9103a242c4188ce119ce330267fc1cd1591339e2ec82f704f60824109819499c3083410c84eb1b79335e2758dd4972f28d45764b0f80e217841c5838703fa2e4c1014aed904a375c6668ad0946b1ecc51a8aec817f2ec42fa838b06f22094124807d05022e5c66688bf161e02fa666c2371bad332e1e28cc7a1c220c2660c29f050532ee14f8280975310748864b0d903a242c4098180953313ac70f4a358f662c348618a3493672a645d480931365316e2278e0c961f1ecc52186e50dde2c3a05fc7b30f5e316c52180bf15ed316e37286ef18b52bb65868c5b0c0e2bb2408c1810cef175c33b8810997320540be4cb5996a48cc6c54cb58a6214b46c14b178f661ebc0528cc50c0e2c5a658c7b50f62029465f8735185932b620e8df6994b0f1432a8ca3990621c245cc6970ed2175c3a4918b117101ce4858072991f1ecc3d790a6938b1ed43d789c4991b45dc0d44c89983621c2641c8f711ad31be27590e498db1a6c3c1874a98d342bc4314c5fa4320e8262ec3c7038618b2486c53307fd1d2e3a590d11219312606680f696231ed43d98c5f197a182c5884acd8f6a1ecc5664c1d8c0e3072610c783183723dc46b865691d3328c5dc864b193522063da87af11d22eca412c7af0bbe1ec4412875f110217fc60d4881904a30842fc85fd110130ce3d987af014a32e43028c5c981b1ed43d98cb30dca3032587d0c3161d2c363da8b0c932f1784038800d07160e1c14081b9030e265a612ce0b24be4582440c7af0bbe1ec43af83130eba17442df8d651aaa35642338d371102352c2a780c11a9d22063d785df0f621d7428f87b50f6611341ff88810cfa23dc0528c331935308e22282310ce930863d785df0f6220943af8c1b9a7e303e18986a4972b290c3da87b311061cd43dc8c350c16306a441c7b50f661ec44414825972a0b244124b1fa2ea0f12586cb0d21863162521c7b30f5e02948da8b1f0c1231b24cbc01123b120965ca85ff132e209452180710bc2177c3d785d10b9a16fc1c583791ad235641278d6508ce1e0c20c85511a9e13ec275807d1442325a5cac825172a303a60bc6070c122ea223cc3c510de242c418847904152b365e98acd0c162e9a5cacd591a7e08e416685f71aaa0a1417b90d7172a0692607c38b06f220941258997148601c42f085df0f5e17442e685bf1ad2356469f8d6508ce08e43c184190aa2353c27d84eb17952ffe2f085510969265e1c08379062a2b544cb4bfd8d3e388a5e1c7b50f6630d437282c917f9265e4cb838106f20c545dac2cd050913fe11c899a807f07f4101803f09fd2b5e51087b50f5e30843258c24932f20944cb86030c012b561648284907320e43a5885112212b4e05280410c6e1f9a4cbc38106f20c5441287af071635a46ac824f1aaa34dc2fc85f7060634fc6b282390f062e8a45dc8bb0bad22fe3da87b315a6303c5ff8607180121d67178d8f060642ca412c5fd0bf617d42ef8d691aca355469f8057088a265c1578b95034e208c41288a310a221d445f83c50782439c27583cd1aba353c42a8d42932f17ec6b2869b0bfa34fc2fa8d550f661ec4140828505ee2e545cb8bb1163e2b4c3728b1d0e66265a569c7b50f662b5456b860515a52ec62fa8ba580e217842e885cd07d20fc45d0c01522912e5e2fe85f500e217841c5838703fa080c0c39148972b01c42f081cb039a34ec6738b9380264522521ca431a952e0e17b8284948727242e885bf148617dc2ff845f17052c163d887af177a2eec581c7350e664582574cb03160a18145744b1f8f661ebc8da8b1e97070e2c1bc824b0f6a35646aa8d3f047211345a8c67d176d290e4e48a42968b1e0c32b407d8f661ebc03e4b198f6a1ecc5dc8bb70c0a2e92474cc970c96324a03ec8e900fa1b943718b9280fb1ebc3d988e900fa1b9c5e548d592162352568d15b0351290e1c583791ad230e46ac8d65049e1e0c0528ad1047234fc2fc8a4295a31ebc2268bbc948719f46aa4a358c0a2c3a505ce391c462154700499ba28206a245bc8b70bad265e2eb869b116e22e448588f710de207448683c5034e1bbc3a5488399922c643058c669067084c8d147f58e821cec02044798426176410e82191a4a36fc00c8196835f1cfc39c8040825f171c2df855d07020de418a87b1139204bc70a8d8306061fd470581af182e11e20d7ce0d07160de412581af0bfe2b443e147f59c1a0e2c1bc85f90bee092c4cb8e12825f220c4e485c70b7e15741c08379062a174422f87f5042204bc41988f71172175c3d7838b06f2) (ReplayFast.packedGroup 6 0x1e7a3cec7af0f391df63d8877c8ef31ec43bc47778f621dda3fdc3910ff530760119236904f24044134c138ece1d8a607c67b088a19ca42ec36f0b6e472442e4c0983962ffe10c8b0e97fb03041824be9833e05f2429c36f060a211c4294bcb90a60dba5e4c36f10be21725e2c62f0ec92f0e33d86709767072c0d348d789d614b489044698cfa1944231c5d72172235a129c4690b7a118a126c24d06ea094a5d8c41d07391fbe603803f0f6a1ecc31287ef18252e9600b8be89077247c41d4b9587822e2e870881296a3005c2214b298d362ff258cce1309d6381a587c67702f922d645a85d6896b0e5425a4b0587d200541f84aed804e06b2565d23f07852a9e88e83fe9547009c07d49e18d461aac5f940a9921202a24e4d2410781270691f839c937f00fc3d987af242126ce3b48e2a932f00fc2f248bf801e4822447c7b10f5e2ec243ac3cd10df12f41cf4825879a0e6a40ec03f0f661ebc3838705055e139456847e3813e21443f147e1a33206a2315c8a30fc10e3601f87b50f6617442e6838b070e07ec1f5862a84a30f344f641b5802245220d9c69b0085061e1e6886d22220e6a097c38b070e06240fe40c78ba217341d483e880fb17ac2f240718ba217341d283e8807f031c03885e107160e1c01f85f9036a06cc0068281030e0044102403f871a01f441280710bc2177c2e885bf08ce00fc5648bc51796305c5888285055e207201fc825071a1f2c2df85d108ce0de41c5825100fa031c03885e10bbe0e1c4378c1710ea04bc301803f163121d62ef87b10f5e0c4c3af486f904a0e343e585bf0ba2119c1bc838b04a221bc5978b2890df0e041bc8825071a1f2c43783150506031c0c189a690df01f42ef87b10f5e1d7c3ae9207179621d2420caa70126270223ccaa3012626fa1c6c0c70bea17f458740c7818e16fc2e888250bfa119c2fc85df0f621ebc649838d0ebe1d745e582f70a3e2b245748e29047e30921c6c0c719260e2c1bc88250bfa093c2df85d108ce17fc2fc87af071a223c7148bc91c5a38bc3c18bbc871b031c2fe85f9104a0e3411f8e28871b031c03e8c930b7e174441285fd08ce17fc03885e10bbe0e341c0837914862ba456480991442305c5ae8e3523f60c545e187b90c122a12063c8bf00fa01c42f085df0f621ebc2e885bf08f2119c0638c17025e154c3ae412f8b7e174441284670f5e0e2c1bc82490f962b245de87b1177621bc2fb812f108121be4378dd69083384c5828e40825f16fc2e884670f662ee43d28c0f1812265c4d98bb304f603a45c5884113c1031e41284790f9616fc2e8846707160de412487b10f5e0e040978bcb018e0c542fb8285055e20745de8bbb173226cc39a8e40903b20943e58bc50352207448588311392115c5ae49c98f9608424d9c7b10f5e2ef45dd8b99132e1cd45688dea825f209423c87cb00fa177c3d887af159204bc3af875d240e21d617b851f22c23742097c82508f21f2c097447980fa22fc1c58379104a09243da87af0bea19d44e48dd7199a11145e5887517fe1394576847912fb0abc5c148759622445c43a48bf80fa0e2c1bc8825049201c42f085df0ba216fc4be88bf08ce1f2c60e8aca917f22fc301838b06f2209412485fb1bca08dc5a8497d8c06031c4e48bcb12f922fe36d86030bbe22fc02b8600917f30e45e5807d0c060e2c1bc8825049201c42f0897d17fe15442598ba5111e26cc45f80ef01e204cc068c0d1001922fe03e8603174a290c03885e10bbe154420b84b3117e1b945ca8c61075a2b844a14c6180e2178403e85510966452426b8942972b1ecc3d88c6b0e6631824bec60307160de4412824900e217841c685d1070247ec18a8ba5111e26cc4be80bd192e45224d9c2371bd525f644787b3172a26cc302860912f926ce5ca8a430f661ec464789b2992f0e342e8838b017a003c05d4c938bf201c42f085d10b9a0fa41f880252195323e5c986070e6a2bd2626c7110de92ba63da8ae9189a182c3038c4a989b1ed43d98c9b0c123132437c825159201f42ef92070f661ebc3008e291c5e382c39983ff10fe242c437881d078a44ec27282af0e11031e03e87b30f5e031c3004c5b839a069a60ecac9182f154420c4c0f972230263d987af177a1b945dc4bcb80fa177c52ac7b10f5e153c3ae48f991b623e2487c8db121d25f652a809312f92f1e0e684c295971ed43d98acb1772181c5db49978f661ebc5de86e3177122062aa86a480fb209403e85fd0bfe220454c8457132d2d465d2888e932f209403e85fd0bfe220454c823f0bf21c0c1c58379049e16fc2e884670f6a2d42440c07d0bfa16fc2e685ff09f60e2c1bc824f110206d40d98996910301c42ef85e10b7e174441285fd08ce220456484150bf22f242e68a3507e22f1c580c025001922062ff85fd0bf21ed43d987af1926325c64a88811c6a38a43728607181206cc5804bc988ae38a254cca991c692f1e2e885cd074e0fa24b9c097013225ca447c7b3111d2ba63da87b315d12ec62aa875c97271ecc60e87b8959f070c89f47039c5a13ac70c40bf8f6602fa03ec82500fa17ec2fb87cb159e13943818285161e0bdc5d88b93178b115c6ef4b93904a01c42f084571c52435c0d281cd0396340c5c98dc0976320943e58379071609442df85d108ce1ed43d98bb717722b2c30384789623))) (q (ReplayFast.packedGroup 6 0x108c1db801b1df10b5e93b929d05ad4aa6108912585ee449294ed29d1337433c86c899b04214a762fa929d09d608dc118862f116e47a415780c1242e3c4a953c51f07fd4a961e384b7192547a687088f523d20f12951c30502b6203c42752a1846e06a294fc2b30562217294ec5f50c5e086445b90cf116a438447a90d9221e083411884eb078a111433c878117d32fa437b529b803e0eda443c887114d0b5e93b84eb05ae4a6c7ec841d223e3c9a94dcc0d24ed4a664dc83c285af17d43178219116e433c45a90e111ea4364459910f0182083c106918f04620f1422282d70cf14a5e317928aa52b12dc1dd5293883a2f7a606c62f251d212690c8bb085af1e0437b86f105ae0abc1a0872f030205f418b8257060a303442452918a221ca2424c84923b9238e61c8775122a238a947c5f525154a3628f9262a5170e44944c5e90bc94a1e08292838022014a88ad11507f549de48f927725054a160e6913ea50713ac45b90cf116a438486c910f25020f142278f2ea503086448b527fa19e08dc93ed0d9041949ee0e4913ea4f30f341e15277916e42bc86790d9116a443c13f88f521c213ac06091f7242e0abc1e186f50c16069a93ac2f722cd266e4be899a84ff072c10c8bb302f6083c157828705ee09fa939c41d24e30e8424f83fc8a8b485c6bd8313055e1bdc3c087650ebe151419b82a30efd49be10e842324c649b628f83fca4d70864934c23704190d2e37a86f10f4e0d2c871878ea4cf0414029526587aa0f0a931c20f0c8a0bdc609525b88361384868524f804217c4109924f24a3070c0cb51d5a3aa477a927c41b0c760edc1e38610a49700842f8841b21a20edc25b83c71b25492638886baa23f113c88f83faa4830f1c1e1523d87e64742188c30905050c2e1858310a4770a9c0ee921c9adf17c46b7523985320e3a91bc48d01790c46188838ea467147406d52218552066a90fc2f7041d48562fe824503b606f2900c0a300d947468e89200a42308648e45201a40203048908f88a4070a1c36a5201a19e436410c913b041d47ee7e28181050e35ea8e8c02723a147de4768f12a3e70f3c1e151ed854635ea8efc5fd038206f415786f70f0219e4338848523bd47a622286f70f0219e28f2c60f0c721ae28efc27523c5474686790d923a24756118913b042147462fe917a97871bcc3078781178547260ea817ca387086486790d9041a08c445a910f004e17f40de91bb838605f28dcc0c11f0d46d628f8762a26701648994c0f841a0fec3218231181d46ce19d877ea33307040df8231038646628d5c23104194666106918ba2a205f28c0c2310cf619ca8bdc2c9038144ee17b8ad4a25744ac1fd51218592485a884c86511661912873c05900360e44006461987221862859c711116e23d437a491f923e42cc2eb9147220222dc87084eb0182439c1fd90fd889e3c52877c2af1975439e060841b084610747698f91003217c486884b709560fdc68f46838d06085432150e3915e248a868c5f10775431617b8210a1870a846bd50b9855e485a859c29f1af5429e10e84230c89364e38886b70c6e183248fc91f116e23d44848d93214303047bf4d93a42e35ec15784eb0dea1c441518fe2923f242448f4d7b86260a0a6b7c021033534de22783c3223a0fea68fc3bf1a370fec1e3841b076d247e7ef829f05060c4c48f4d1780b2051c09b4c1788460fea606d2171add247e0608f96922f083c477c2f711dd242e143881092130864480d0cf21b2083c40888f785ee0a1c14148ef85060a1c0c048ed889e0f12473c147002e037246dc9e3114d23368c7872f0f021e3c5e289251bb22f22461c51f182520a619988288b670d148f9425d88fa0972238c39108e105a60b485b290171eac40548c187224802458c03f23a1228e02e8c1682071414081489f981a029242fc26d23c918863d986208e3f1eac38f471d8f561c720a1c167028505060b381408f1b1e9c3c6478f8f4e1e3a3c5c7a70f151c6e3d5871a816705ac05940ff82d203fa3bac7a90ee9210e42f88429013217c40448519162227a407c8b1101d1f6e42887da8fa721443e947d991461f623e8c8a30fa1221e4738886907b239c41e489b9202226a449c9011125212648b88488187247c061489d923e227245ec8db11dd22ce47b88cc8faf23dc3eb48ad9216230a3e7c90b0f9d22ae48488ec9153242446045d7917a175a2dbc8b30b6d229e45685b6914b22ac2db485b915216da3f8c8a70b6d166e452859a86df216c1b740c38fe2030a0adc16502b505760b2815c816305ac058415f82ca057a430c59f10c125463d789508ef71ec43bd4d0f8f6646ea472c7b111c920ae0b9882a8093006c024436d80420db22d8c3930b61339e19691ea815f05ac0574ce1872248822b8c03f0ae1335e1c891f6999b05bc901412b82da04aa649c3912371323e3d891aa98c328848bd40b982e602e205ec17301790ede1c883b6817705cc05d415182de054220ac39308291a463da86908d1f1ed434743b587220ed21ddc391077512c61ca84b0895f0e542574c398f5a42821d9c391076512ce1ca84b288230e4c208441987261062209c3930825105e1c984168eff1ec43bf472d8f661cb23d1c7af0f451cae3d9872a8e531ecc39447278f661c9a392c7b30e4905860b681608f431ebc3d0479f8f5e) (q (ReplayFast.packedGroup 6 0x70c59c41d1a386433c2eb8bbf22ea007c0e890870bd220ea0e8c219116a443c86790d9041a08c410782f703a248442ec8ead004a06f40e18283050e05ea41dd2cb1ec5074670d8e1d0432067486785d7116a43645df9175221e083c106921106823ab400a881102fa0b6418b81d1179620ec12192cb889e346a5e1c5fd037a07040e182af17851eee3dd8814a52f005420d83b49a37346c1e0419fa52e433c5df819f083a0ff428f85d7259321a49755297833e242413f9241a5fa4a4a273c3cb09ce0f0a0cfc5d722ea242497c819f07534b94794419fa482175c8ba8909033e0ea445b88ad0bae45d43179207259217642fa92e5000234e494b84d5096212cc8eb83bb09e213d441652c98c5e22dc45685d722ea186494592e5252f3cbc94b80231caa0f540e68612a52f3cbc3888f32833f24240cf91e58bae45d41d4d2e51e61067e92088b5115622dc45685d722ea433c4598bbf21b2242497d819f0bea18bc90392e507523b0c2fa85d90c5e006c1dc91d71a723cbc21a857f096e132426a85d5259a3ccc3cb87110eba1d9c35b43a9878e0f0c2728f2f096212d425b84d50a3e3ccc6c983fc833f433c86c8bbf11664bec2eb917525ca3b0c2eb917525ca18bc45a88ab116e22b486790d9252e3cbc1d482af050a0a0430c82f7050e3ccc10782110e22067c8f243a98c5e175c8ba92e5219e2efc1d488b7252e3cbc00d9207116a22ac45690af0352069c8f48231039a139425884b5096e132426a851f07fa0ffc20d8445077a4b243398d93259a4b2c74451e9a15e47a40d443a98c5e0e541e383c309ca12c41d485e4a24b08dc8929166a5f3175c8ba90cf11662efc86c890904fe40147f592fb1dce4be497f80231d060f546069002a5ff0f0497ec44f1e594bee317926ea5f32424920827f0722433c86c87df22663e147968237089e43d48b3811d013d47a611891e8a483242413f8fdd1fc249047ec92f7883a4bd686785d7177e21a4979c3fd25e3147c975524184fe3f748678bbf21b218bc459926f1dc622d445588b711ea49049788fdf25e6147c25a84b309ca12dc26a8fe30e221adc37887670f021d72979d0f51e4d4bc600d92ef89ae324a974c2f70ec949062eb917504fe3f741e392411fbe4ba4976c4e507854ba61e388b5115622dc45690cf177e09fc7ee84b50a3e0ff425884b709aa364c7f152419b5236ac1ef924107b6139497452eb896612dc1d052e9a59a12d2973c5530965238e26984b28acb107486785d7116a2efc4598869221e0ff43228643073a0e840c0817d0aca0c8c35a88e2a5cb113c87a92e3a5b60f12970c4e509694b7e22283c525bb0ffc96dc4e525614b661ca92d78c5e4b562fa85e4a5a71e0488b86f6a5a3232445a48a7872a465243cc879114d4b3e1e383b68d9b1b342f952c78c5e4b1c3af52cd8a7a15242ea52cb89261a2c028804f05e207f2964c38906fe05bc0b9822701214b1e3b38675258b19ec32052c380360eda960c7630efe0dc43d152bf899e12ca95ec4d709614ae626a84b0a563147c25a5271a19e175c5df886924e14abe24f83a083d317e40f442c18bae113c58f41e983d20b040df527781823e028e8c3131a2d09fe275927704fd46c620d929a9bbb45d41e14dd98f021bda5f4c62f0c31236e33e861084ff474413f42458bf209140f281bc829704cc0b7814b0ba9212e2f385e485af03a402942d38c5620da146c027037909fe146827f05a6212c16b85b511b50a36169872f05ae09fc42588db083a13ac14648db9fde10742eb90cf220243641fe851f0a5e3e24466820d0422087417b8d171dd1233611b8f3090970b4c10c88b70bae433c45a88f522024364459910f041a083c17b884b07fa191428f87670ec21e042758be89097086416990cf21b2083411c823704fe0b5c20e8f4e85a709fc16b82d31fc23f6420e85d722024ac2169c27f05ae4adc1694527889a12e627583c485a708646ee891f1bb2409c301841d0a4e12e410682d3116912e620e8837105e21a4880910f11920e841ce84b907f5149e20e8219041e468c41b882f10d2440488788c907420e7425cc3fd02fa190c25c84bb08de30e429388da88f71f6c43542d38682443c88888c9030205f41ce8643062e0b6412b847b10b109fe16b872f119a09fc95c84eb05a616d62eb9101098f11341fd42d3872e0a3215ac7bf04190a3611c90cf21b2083410d82150422175c8a380c1116a22ac45b88d5215e108431d863d0caa4abc32983f70f4e12ac89f81a9060a0b4c372884f1096211c15a91b117960a342da86b9098d4ae613f84eb116e43841e2844f1e6109fe3978219116e433c45a90e121b222cc887820d041e08e411a823323f613ac060827f0182180c1e183c5078e11bc95c86430c8a1a1418e88e12577211c18252b98bd2106c21187fb076e006c72751fb839205f213fc219219e43641068239116a443c45b90af04fe47ea466c2d7119a3f8495bc4eb24ef26e495648cd916e438427592ad0bae030410c90cf21b2083c106834105ee22d488788b3220222dc47a90e1123e3e642f483c50786112c1e392171af649dc157828707fa190c32286f70dea05ec28f825b063a0b8446652b5847e0832959c01519254ac61fd84511e4d4abe11e87890ca54ab622683c4a55711341df529d87f6193432152778836) (ReplayFast.packedGroup 6 0x7cc04883f51b16385c2f585f525d609140f08c070a8a49ca975c5eb2046433c2eb90d9177e22cc434820d25f6084c77a8019032e07d49754e179b160c2c0488e170bae21a499581df264a4a4c227932ea64b175c434933122ea4ce42278f4a9c2f362c18581f30122433c2eb90d9177e22cc434820d04224bec10982f71c2e00640098f051c962ec477f4e17916a22ac45b88f50c5e065c0c985d90bde0a1c9929215037a06fc12382af05ca385c8da87810de61c448318f65089e4a4a8dac7650ebe15ec97c4e17a0be385c70c841d071e443419b91b4a64b40ec81f90230e22107435c88c322194c7610e820c9b17024401085f10616433c2eb8bbf22ea4b2c99285fd1e79348e6918d21071d361e6c58d87071d46a63178247235148f6388861286170c2c91dc1f313350c2e0f9830b0122433c86c820d042600742f590faa47312f435e51e98e221ae248fcacf123d1a4e01085f10d2609d41db8df18916478a607cacf012200842f8891f832e084c85d4545848e06fc2a28c0703c217ac425800b000a06640cb923b066647ac1c785c90ba605bc0b984390111151600e854491ff108c20e8ef08a8b06640cb82e506660e3c0b885c902de173c27180d685330a64188430ba47a247a0f9c09104621514939830b03e640f411b8f6283e708c498e8c0d0bea18bc04885eb0db6433c2eb88b721b22efc4599175215e4c8c99a83c5088a303c02b867903e607bc6f8879911fe47a42e79238a66b17ac31785f5264613946f88c0ea64700142f24df1838607cc0f781a7055e485c3528285061e0c241c7817102da03da607d2fb0c5e06640cb82130666303c107841d05ee37cc6f88eff04420a1414982c5071d4c7604892730bd64c7479e52eba5d63a4a98ec44f2526408c0108921a19e175c5df917525950c2e04882310a8a49cc18584eb263a4c8c11a8233262e24842f585d722ea0f0c0608fa7079e39d400e829f03ea0662490c603012217ac991931709d605d439790cf0bae22dc86c8bbf116645d485788f507860f141e3844b2172069c37b86f503860b843c7870f124218a441385df0bc2076493783cf11fa3c0a991d2731e814c7611b844f223e4a4c0608423204e3e648738ef8a4e717e499151e98bca0014141828103360bdc157821323d220c41074ce985424c72185c091046215142fa93230c5e17ac86785d7116e43645df88b322ea23d460684eb01820c2c119932923d20f141e3846f055e111422580570ce619e434487810f321bc438787ab0a0e18a40fa81f3242e49cc20e83cf07fa303c674852104364a7a939cd77071e0c2414251c39e2e0f3c729430b8bae030443490cf177e0c2c9398f908617175c8ba84eb11da433c86c8bbf11664bec2fa862f046202441e2844500ae19cc3448ec51e7234f400c841d07fa147c1854545846202442a293170bae21a48e1862f266a08dc9975337820a036a99ad337265622dc47a88ad0bae45d42fe91df037a070c0ef933526734a4c74e83d507814cde82f9293089e3d828e1c5d710d2421c8e19060a313462429b5335888a0ef433993338cf61842998d05f25d63aaa997cf6123863d2a995c5d710d2408c8e1903aa62f024486790d9053e00842f8931c9cc3113c1fd45459cc215142eb917509d648f448f823707863dac1e68f4e9cc3151491e891f046e4c5c91e891f012200842f8839107ea175c45b9175215e13ac1e183c706da0edc2bf90e7087e12347309263820a013a2a2c5d722ea498c91e891f046e151427583c301823c741e68f16978314bc5e04545916e23d431784eb0a89498e86790d9177e22cc04885d722ea00842f8862f26560edc20d83fd0a3e498c996c21321f54cae1e3932989d60f0a988c39126214c9e01085f10c5e111433383fb07fe106c28f90d10eca1d7417b83310b02083c3bf82130d96066a992c0910be218bc1c885e4a64707840de53219ec2492c7b24bb187ae2ec298fcbbf07f94c760cd82832637084c90f531985420a0298bc0c11e3d1a4e01085f10d2609d41388196a62b3c749258f209cc33dac73081cd2172069a989cf6b24963dca988c0210836434427088fd1d9a492c765430b8bd6345c185930f83e60a940cc530d90fa44448755307843a01b23a9c7530dad4aa610e92009c3b08e495442b5856a221213fc3fb0c761952048c0910bae45d48678bbf260e2424048827f1c394c2e10693098f7e237a70ec44d25263fac86785d7177e320c8ba83fb08463b9c00d8e1d200619f432a823f1e594c1e226930587fe4ace28f84b523ab139495643a98a3e46320e8c3e325650246484809123ca07420cfc5810efd02460cf802703a2242404885d722ea21a41d4851f096612dc97290eb1e510ea62eb9175219e2efc1fe841d075102460e884d7033e17f40e8862f251622dc47a90cf21b212c427291d4811b0244001808ca607169c3d153018ec61d7c1af8950a5ff1d943ae83310efd4bf60d59198a5f30cdc3bf524185d61ca22b2c51f096507460cf827f03a240142b292411fd54bae1e78bb0a3870f345d845658c5e17f413f83910c32401c86785d721b22efc459917525f63b9c00d856520064bf470ec5e91a3515960138711116e23d445690cf21b21f7c5e1823104223cb422790f5013e482408e8f8483a31cbc10c91c303a215948304e1b878e))))) (q (q (q (ReplayFast.packedGroup 6 0x91e0f985650122008486788b3177e4364106929d083643442a288b5115622dc456824709c2030499046f3922a47722b2c1f3219e22cc5df90d9041a4a742a288b5115622dc456809108464c422a2cc83177e4364228823f0a6f09fc1064247916a22ac45b88ad219e22cc5df90d90042083411f929d24b64c520f9c091003a062a0eec4b70ac9062e0ee8091031617ac86790d9265a083a0eec09103b70bdc660419f843a48ba0c5c18b03e602440cf85df03b6433c2eb90d9177e22cc434926f03ba006400980211c9e2ec478141dd833e1b6c04881f30316076c86790d90bbe2efc45b88f50bb2091c107821303360a1c29b83fd0a3e0a6438981dd096a303c18793028a6f22d445588b7115a433c86c841d249e18f438991e920d9091e0cf809103e6062c86790d90bbe22dc47a82f703bb1b6c3898283050a46d415793010f021d3c97086f683b7175c8ba92e51ed5067e0cf90cf177e10741fe85d710d24bc40f9419f8122007486790d9031602440ed8211046207746fc8dfb033e409c11b8f4e83bb433c5df81f303ba0ea41fe41db83b622d445588b711ea433c86c818b03e6024417b82470e260a0c142906d050e0abc38886f50d760c2e27282a7896e12c2123c1dd219e2efc1fe851f012217c417b88b711ea43640f98247041a084c0cd84b3096a133c26a84e525f24b4c3b04247a19e2efc1fd83fd0b1622cc0f984950e5e081c1a086450ad20c7408f83050a6e214442741dd83b622d445588b7115a433c86c818b03e6024420d924f2496434410684d5046238cc718819f209a08dc98941db831607cc98b92f720d1067e0de81c103ba076c0cf42338be2084c0cd8287083618f486884b70d79067e14c91a0831707cc1ca80910c5e062c2f592d48317062c0f9819f219e4364108899b05ee433c5df88b3116e23d42eb8869046618bc12385fd054e2092123c2f7116e23d42eb8869219e22cc5df862f048e0a9e20e83fd0a3e1d943b187810ece18fc25a84b309ca12dc37886050735091e04883950c5e461417b88b711ea08cc14c828505060b948da87af0f321bcc38890291bfa48541c7419f833e062c4cd419f83e608cc0cf85fd054d067e0c581f30c5e0e540489185048e107486790d9177e08441fe82f70a3e1d8c14c819e848f07cc11980910c5e062c8129215219e4364108830b048e1e648d48679090a478a185cdf71bea0bdc14c830b0505062e0f980910a8a00740c58237219e2efc2eb88690462247c34985d9219e4364119809105321c4c04890cf177e436445992fb101622dc47a88ad0c5e3d443888715181e147c29e83ff0efe11143af867505ee19ec107860f19d3084c9284c0f8eba067e0cf84b2978711141e2491fa19e2efc2eb88690d2602441ca862f230a062c11b90cf177e436445992fb116e23d42eb9175046208cc405891e8de71e0437886f309ca0abc25a87590509247e3178f510e221c5496f86788e2b1e043cb87990de21bcc0b090de8317433c5df90d911664bec2eb8869046208cc317839501221c5400c8013123e17f40de818b0bc9247e7788bb11c8d20962eb917525ca3ce238ac5d710d2433c5df8715083a0ff428f84b3096e209238ac09104661c5445b88f5115a08c4317883b1e722f0c3888f509077175c8ba92e4901709147634715a19e4364389c5ef19d115160f98545046608dc8678bbf0bae21a47a68693883a4bca2a2c1f304660a9c2fe80910c5e08cc11890cf177e22dc47a83950bca0a9c0de91df0312139414184b50a3e1d641ff84450cf10a9e8129293089e3cfa122c395241108ce1228233181d09161198091072a18bc2f885e500421b6c15390cf048a4364334820d0422084c17b91b503350a9e156839509aa0db401085f1243a1b541798d0e846708c404883950c5e17c42f28021072e1b6c86785d7116e22d486c8bbf116645d485788ad11ea22ac9938245046e08cc2a282130436065c0cd81c30d260a1c33a8781054e1c4c92783fb07fa147c2c584b509ca1bc437b87ab0e2e1c5438883c3088e0f54405863f0ad2356c94f471390763db43ac8d1b034e12cc223844b096e1aec35e87ab0e261dc46a8929e8a8b08c412290cf21b222dc857820f05ee15140e1883ba22e069a2a2c091004217c48b5430b85260e3a122c091072a18bc2f885e5219e2efc86c9327116a22ac45b88ad0bae45d42fe80210db60c2c10981970336070c34982870cea0a9c12285450e2247a431c860e861702441ca862f0be217948678bbf21b24c9c45985d722ea17f401086db041e0bdc96382450616151426a82a70dae1d3c2594545a5963d0a185c8b5115622dc45690cf11664364048924b251a4432153c5f1072a1354153836d0966343c3a786ce848b4b2c79f41f3812207cc18582450a8a421c2f5891f207a433c86c820d159e20ea6c5c33304ca0e3a48fc5eb03c242ec41dc213043a065c00c8f068a8b091418581f30122433c45a90d9177e22ac10682110426087417b8f070032151481e891f20c210741fe851f159e20ea48fc0190be2247a2a2c091048a0c2c0f990cf21b2083410e8f070032084417b8213116a22ac2eb8869177e1514830841d17620ff4756851f03be20ee0cb81930bb617bc1438763211e1d9c8f44545843a3c1c00c85d722ea433c5df85f11075091691d862f0616) (q (ReplayFast.packedGroup 6 0x1ec43da894b0e5e0f1c01f87b30f5e17442e685c70b7e1c142f2863510a230dc0d787f5116a32fc46493350c7e1b6465583992342217e87a871290a31ecc01f87af0e0e0e2c1c3838106f20c548ff827b03fa080c009819b0456091442f857081032b8c0408850810b00541db40818c0a19f431c87690c6e02044a78733010a1cbc3d985d10b8e16fc1c583812426089c5bc8b59087221542ab494f8f661ebc1c58381170e089c9098085974638ca040c72f078e1ecc3d7838b07020de40d787370e6230f4521894f170e1f9c66283150456089c0418085010204b490989c723ce2ae46ae809317b51bc63c186f090a32b8c302872f078e180c3d987b10ba2171c2df93412696084c33e863b191610e436c88510aae330c39b852d0086433c70f87bf177e45ca428c4b70ba2171c3d887b3191610e4428839710aa30ec5058043116a433c45587bf177e1adc71991738f6a1ebc1fd83fd088a1fd48b9867498771cbc01f87b30f621ebc1c583870e0a1c1c99a8cc30fea30ec13d91ff033607f29a5c7b30f621cbc301803f0f5e17442e3867d2696322c322843911660e5c36c90cf0e6e282c66193350e094d2e20d841d26964d4642883b6a6971ec43d98b8507160e046fd934b044e2e8c0c186970da637fa5d1c043219e1efc5df8ba3269f1ed43d7820d18460ffa9a5c4b7269637fc34b86b7269b22ac45a534b8f621ecc5c2838b07021b449a4c183044d2b8e30191a10c0a0f1c3018ae30ed24d247078a4309c21b62571cae30c0a0f1c3019341117622f436c84b70d6e21ee2708e0e90a30e2c1c3887a8db30e4442886d895c71a7c34b8ae2a6931cbc3d985c70b7e1ccc31c87691c1e21542ab8b7915be4d1e27091d6a6871ec43d79342a6071a5c9815345839606929a1c75d0ebe147c17b9160a6830f1c3d987b1110618243028b1ca67f21c41e0533d8d2e175a99dc6950bad3156888882e95d71ed43d98c5515d6181c629533983561c1a582c5d10b9a2c1299ac5c70b7e12b42ab5331a4320e6a997c4bd23514cb60e5817d22de0692463d15d118d440e86790d922054cae0c09327855e2c5e1438280962b1d7c3ae83130ab10ad615a83fa95c7381c42a8e0e8f872b8c3e187f5162d2b8e3da87b30f622c543fa8733186e30ec3038ae2962b1ec465893270c0e2c5439a8adca64f1ecc3d88cc30e6a30ba505c69714154c961c58379049d319685e820a98c71ec43d78c1918ca1cd46314a0b8d361a7c5054c0185923002990c3cd1c514c5e1c5837904914bb601f87b30f5e4bb438253158d2a1a644df8e22a627077c4a14ccf8e221bc2068c3930aa204cc06884b28d671ecc3d887af0bae22d4434910f0742060425e86b30d6a49bc6675229a4520e72988d175078120e641c8210906b243c41a5303807e1ecc3d7869b24ba38e297dc1af042137568ff8dd4989b1a5462652f38b9a171c25684e2a5d71a6425e84aaa5cb08e40d252df8d2a484c71f52d5a1b22efc1088a2107fd462e8c5820ea5a71fd486d52c7922a216a94ec4b7235348641cf48e9a3521ed43d987af11d14a363248bd497471fd410746d98ba2171c1c5838706da1b642384b9f9c3212f47154b9997321ed43d78b9f174549be71187831c49496e11f8d5c973f19245cf52519c5e1e0c716524ba44a05f28afc8b7115a184a6fcc44d1727457c1fd4b35847e08e469f4b118f6a1ebc59a4af1847242ea0dece29007e1ed40de8ddf1bf21a945888af116ba2e4a91dc1df17551fa605882e30a161fa464f8100a42b47fc71651df8e621ccc85151a994421ed43d987af17a619245ed51a19c160f346f75117a1b21a8c867510384220bdc3af50df87fa147c3ae50c39c060f3471747378e6e1cf402050b58ebe38da781c7b10f5e0e744328869177e175c1fe86970a3e1d7471b4e3187020e2c11285cd0ba20fa43da87af138a38c47278217166b2d9c5248b349c9f0e2c1c3838106f236fc1e68dae9c630e2c1c3838106f234941e68d1896cf28843da87af16c2192c5b349978726265a5d5c02503792e9e09d80d4938b1ed43d789c514422e9c3248baa961f085c58749c1879a270270bd23f078137f63df8210938327041e04df99a0638a40e68dde9ab70bac3954d43800e000c05d80b904e6014a68dc151066a036a687c583181f0cbc0a8499b8aee157248fc021076d214600d91d6904b19f49688642901708fc29b47139a82350c2ea460f8e22183a2b2c3c70c4d14de86790d9177e320c29b424785060a0417b82af216907ce0f987150e2607cc1238565219e320c048905f0cfa440c2eb91750462113499c81df0e9f0b240dc471383e6091c2b287130e2b11349494713a19e320c82f90230cfa08e48814565a56e07ca2a2c5ab08bd091e12381f3219e151404880210be20e4400685650e2a084c0cb81c303c21d3c3898f3c8e9f03043898f148e2b008486785450bae45d44598bbf21b217c4106823104724a74939841b076e0f1c79e84eb25551596867854511662efc86c80210be201642b28213043a065c0e181e11d8a1c4e11c913e8acb08341188239253a49cc2118ec4848f07cc8678545116e22b404880210be20e440068247042608740cd81970386159438980c11ec219f430782a10e223d92389cf1d054219f430787111e41159602c8ecb0cfa183c86187111d99) (ReplayFast.packedGroup 6 0x383402b862f1c2a0e8c70787690e2231ac35c8613160a0a1c0e18199044e36dc10c8b84874701ec3b78e13116e43844568081088a1ee470687b50f5e19d43c680570c5e385411885d710d2433c86c87b30f62171c2df86cf096e1e2402086370c720e6c3f3820b1bde0e8c17b87f510aa155c63147898462384c3c487b30f6217442e383c30422083458c87350c76215421c8c8a8f7301ec33e878d814a18343c4c6e307851dbe040844500f64bb401f87b50f661ebc43b915d0e0e0abc8ff8dd1035208c411c86751c19020603d8603007e1ed43d987af0ba217342df808108be383433e80a51896326c1f880851c261c1427283bf10da21c44548c8311b6476c0e18231047207ce5d58dd0810b1b7437189e6810317442df84610ae2015c118862f0782385443890e121b24bec45b407b80f617442df8081007e07cc1ca85e50c5e117c042838b06f2383412788e880f717442df8081007e07cc1ca85e50c5e117c04287b50f6601ec3418c9a80f717442df8081007e07cc1ca85e50c5e117c04283c70c060f341ea868315d219f43d887b3194217442e38dfb1a0618e49a88ae116c601ec21f46839592292a0f9c081010a0f1c3da87b30f6217442e685bf137e13ec3b7862f08be07cc6598cb7186632543248e0d0c6e1a0a0f9c5d10b7e117c0f98b188edf1ec43d785c70b7e2c520f9c6030f6a1ecc54c867d11d2029464d9205226e1ba40f946838b7e17344df84fb010a1ecc2e885c70d0610e48548c7e8d0716fc4df8081010a00fc2e883910bca18bc22f87b50f662fdc54c911f1ab102060428081078e180c86186830722385401f87b50f661ec42e885bf0bca18d423085711ad208c422782b5193618e46504717936a3892389c6751c6d1a0e70a841b08ea4b0c57245958f9635622b4c38b070e0e041bc82191b8d141e6fe88de869f086410e8d12817f1ed43d88c9d0d462f7a042c9bf01020f1c3018085218639042ca871109c238fa042c7b1017e147c3d7875d0bc618bc1a783d507a20f3430280a50dba1b8c38b85d10b7e02fc28383c70c0617342e388b7116a175c87088c9220215a404288ed0122247c3894085878e46840428cf88ad302942c687a508361dbc66a8e0d0c7e1a0c32187890ad20c9c42e476f91da292c1fd434f8ba216fc22f8605014a02fc2c6850701021ed43d887a519b6384c71a913707a2437464e841b0ad2263c457834f12461e3205fc605014a020401f80bf0dba26fc7208e13079a38041c885e521ba18bc20d8e35226e263c11f8d6482cb004c5fc412387160de412587b51bfe3784719841d04722eb205fc605078e180c2e885cd0b8e16fc0918883116a232431f841b26a202fc20e885e817f180c1e38883083602fa091c60b0c0a0f1c3018165083618f409191a10db3010c2eb841d0f7e44041ff934f089a37ea23ace15083a380a0b2d10d078e17442e381650872165443d84b7007e1ecc3d787111c261c1427284d71c0e0b768a284aa82cb182c30283c70c061ed457c80bfa6a24682040c3c70f661ec43978081014a059439a87330e621db43b78769017e0b7423a86d9221a1b3c70746d98f6a17442e38439116a444464080a5007e1ecc3d784b7266a1c1463e86e30742380223ac59509c211d22cac5d10b8e475c1d9801b087d11d68868e0e85bb02943da87b30ba2171c2df8cbd186a32142ae8129025a10fc0858a45156201841a8859901c3050c062c94b0ffd02fe0b2876901020f1c3da87b3083618f405f8b7f018a2b7c1db40c587160e04113921310a102fe0b28081014a1ccc39785c70b7e0e041bc80bf0216157418a8cb0817f180c1e380810836059431e860b0246029405f8595018a02948ef8dee818b180c1e380810836059431e860b02460b7205fc603078e020420d81650c7a182c09180e10db2141c23a876d0f4a216c0629191017d1b66669841d19a903860708d8282471ed41db8adf26a22b0a05fc72f078e020405281650e661db43b7860b017e1da4301812305bb10748d04123814a00fc3da87b30f621ebc6f78dff08461b3c0a193350e0a28ec37191f0817f106c30187b5017e28f49a88143084e108c6f740c582ca1db428387a508ea1fc492a88af0ed202040528733018a059404080a50e661ed416e812302522aa41a8815a85bb182c20d81650ed2020405287330e6a1cbc1e386030f6a1ecc3d887b919624d448f886e318564cd43678c29073237fa062c90512460294397803f0b8e16fc36d871b06ce0b8c16e87910c8e03142ab8395239903163da89e9018a2fc20b2c081014a1cbc3da87b30f621e942e385bf1992141c36c8557197e1cdc3fa858d196a22d461b810b119218fc32084750ace253c523812302ca2aca4a7c167064a01a48e2416582ca0d44929494ba4aa056a428ce0f083a37fa36cc7b10f6a02044a5803f0bca180c1e388830db21cbc2e885c707160e041bc8635138630dc18a89c710a208ac21f8b81129e321a4e3c3c707160e1c4a18205072e247c505841b22fe22d24e1c7b10f6a02044a5803f0bca1cbc31a8603078e220c36c85c70b7e06bc3fa88b7116a32fc45688c90aba18fc32083c71106180c1c58387129e250c9278204929f21443d887b30f6a332405285d107160de42b880bb0492270c0d5806718221b946974851801e09148c985708db3))) (q (ReplayFast.packedGroup 6 0x183e2b4820e851b26fc06485db0f621ebc2e385bf0ab61d7c440885f051a42f417b80c9042208fc6a7428d85ee217c43d828d0bce17bc45a90cf221e4364060803f1b1e35cc6b68219242205f41058ced038608c45d5428d85ee191c01f888f116e433c45690d90182363c41f8d731b2e183c0e1821104620a32447c5eb219e4364107821922ad217e42f869d10f703046cf485f8f6a1ecc1c583811c461a5471085e70bde38641138dbd0cfa08643d2c0a50dba2dfa3c5c5db111d1dc60e484c28763084434b90bc871b01742a88416837b0844169809e825f1ccc54a40d195ae2e62064c0c9025d032e02d84310829032606580d10191032e2ee84b50962103c068800d0762032c0c8c4d90961032e2ee84b5081e034400684b1003a004406585f301f20b241c640d18f6a174401381908193177406881bd0f4a03343b880c881a3176c52a838106f20a0c140831501de01740684771881e12ca0dec5db14aa17742e885c707020de40de82c9050a0c542a888fd00ba110c20b41bd8f6a17440c8d317116104be2ed8a550bba17442df838b07020de402b88a30ee2093c0b0831505060a143c582c901d21e940c8812f071a00440da805b0176013430d804e825f0e2c1bc85db00ae093c0c885d10b9a0fa409781bd192e015442f41bd8b9a17441f485db00ae1774006805300b6250c71881bc8323176c02b85d10b9a17ac0c4819107d2014c42fc943138a06f23d2c5dd0702007c26b800d0966035c02d8ccc8f1712c406680f48ee3176c52a8379070217744518315050a0a0c2e885c70716001c000802301e2105405e84b10756110c069829f018f089c04340bf889a191c1fa80bf0ba216fc22f867d0c061a843da87b30f620e2c1c08c9d19361abc35186b11922433c5f580c719062ba48ed81890462089c2f98b11075618f463846d98f661ec45b38b63041a436486786a316c911d62e8838b06f2093c2df846508ea08fc597447588360efe11f82b4830717442e38439083600fc3da87b31ab20ad48d183fb0f960bdc43e910f030638a42f48c070c4a46ec6e041838ba2171c21c841b0f621ebc05f85db0bda2f7c3af93031c6d020631e8c6080f701ec301803f0f6a1ebc2e885cd010211d436c80bf0306006c8b486750cde08c431783bf08360edc1f887711ad2113c1e0886d10e222a486c820d249e15a23b8c7b50f5e19d41c5837904921a5c3b8844f13d91dc65d1821304322fe469d43bf8f5e00fc3da866f0c5e19d4118876f077e35a23b7c44f17251c6620d8b92830702fc36c8475010201ec2e885c7087e060c2228b93007e1ed43d784230e3234cc317867104624d0a0c1c03f0f6a1ebc33a866f046218bc0c18ae50e331a5c45b8ba3115a493c1a74183830634cc1dfc697219e443486c87f50421060e1c5838104561ecc0c1821d16b2445c106418387160e0411587b1043a2d6a05fc6d9010201ec2e885c70b7e117c05f843f07160e0411586030f6a17442e68183089a26f442f887b07e1060e1c5838104561ecc3d887a51a522f7466c83bf043a1f9c223844b16b6060c5ac40bf8ba216fc22f86d908ea020403d86030f6a173405f83f110be180c2e885cd07e2006c1db841b0edd060e3b487710e221c64871878a817f02fc00d887b220a1ecc3d8838b070223a431d863716ca32841138607160e060c5f683c10d4e26e2474c03f0f6a1ecc3d887af1936327438886a31c6a433c45b8bbf21c21c142728d1e90f71ed43d987b10cfa113464d8c9d0c7a1a8c8678c830f1a476a05fc0bf0edf44141dfc03f0f661ebc5ef83fb0d2a21fc71a90e10e0a13941df40bf8f6a1ecc33e844d017e326a36cc08121e601ec3b786d91c6619f4226925b131d1dbe30185d10b9a1dbc1f88b05010243cc23a87b50f6216fc43d845f1c6619f42268c9d0c7a1e3498591da90f721ec86788b7177e43849658d5c90f717442df8461007e1ed43d7838b06f219d4337862f1c7e4c0c124476fa1e611d4040807b10f61b6420d8423076e006c69546d98ede1b6243dc7b50ba216fc22f8e3310bf19f42268c4a8edf1dbc2228b928edf00fc3da87af0cea19bc118862f1c7e06bc39b8bd68db300fc3da87af219e2f7c86c8bbf088a113471991730cde18bc71f4475810243cc03d86030f6a1ecc2e885cd0b8e10e41f4885f09ca11d46ff841d18861f9c622867d0dc638cc9058e3888eb17442e384390b9a180c1f4803f0f661ebc3b787ff08ea1a5438291f088eb1ec43d790cf0db2436428f820f05ee1fd43b0847490bf01ec2e885c70872173430183e921e6020442f839510f61dbc20e87ff129623a23ffc7b50f621ffa4a5c03f0ba216fc1c583790d2a1a5c2f291f108ea18bc8ff845f049627146fd48e9916e1b6487083f7077d1dbe3da87b30f620e2c1c08c43188e31143dc86b10c0e2d1c3b78be290bf217c43dcdff083a34dc6ae485fa62a4a6242ad2050ae1214620e87b88fff18ec31e8c668f731ed43d88c430c72311a3c6c03f07160e041188b67044e48ec59a47899c3e1a744df8e348edf4d24573408180f6180c3da87b30f6217442e6838b07021dbc70980810d3a1a547038e0f10aa484c36886cf1bde0fa41138db7050e12dc10c922316960e8e3038b4c810301ec04084450ede384c30187b30f620e2c1c088b71176438445688bd0f72) (q (ReplayFast.packedGroup 6 0x84c038d2d10c89011e4df80a90bb61ed43d7803f010a19c40648789008e01cc2e685bf09f62a6445a911102b62dbc31b8b5300e217a42f38dfb229638ca038c7b316e21ed45b78e2900e218145a4415b8f6a17442e682190c7237042f885eb07d237ec9908c58810b011c03980c90f6a17442e685c7262e47fc042815b09d6086431c8dc50be217bc2f583e909c644e438190a918a5056e04285bf0b9a032498b91ff09f6011c03987b50ba2171c10e82190c7218f463e815b1a5e371421885ef0bd60fa470084e3227238b41e68c5082b7011c04286390f6a16fc2e680c90bb64c5c8ff84fb043201cc01f87af0d3a227c45b81b721c2056c5e1866e82b702a42ee8c05246a3702042c5bf0b9a03242ed931723fe13ec118804701521ec43d780850f122a645ba90cf21b2082c17b8735216902162df85cd0192176c98b91ff09f608c40238073007e1ed43d7866f088a021427584e91aca083441890d90fba027c146815b01490a3603987af0c6e056c3f3840116fa128c867415b80e602a41a887911246203c060815a810b1ebc2ed803f0f6a19bc11880730f622dbc5ba863716a610043ae8b6d0e66390434e90ba808f02a406485db007e1ed43d78047051a0214338428d937e1ec42e685bf09f62a645b940858f62011c3d98b85008201cc06485cd0b7e08c498b91ff09f62dcc37190bb0d3212641648e3916d60a042f685e70bde1b32023c0a90192176c01f87b50f661ec43d785d10b9a171c042828d0be217bc2f58df707d2138c7148b9f18ae19c410a8caf19560f241e78943262e1a140ef819d11d62c245418046851b02a42ed803f0f6a1ebc4a685e90bce0a3433890ec851b176c11885c70b9a03242718073015200fc3da87b10f5e0e2c1c3838106f208646e08dc31b5e19bc34c84bd195618ec63c84010eba329c9698568810b17742ed803f0f6a1ebc301828d0c1e19bc3388445262e02141a7805b074610c400d808b160231ea1d1c6030ba217341f483a30432393a1d1c041007e1ecc3d887af18d6181c57a81ab0e0e0e8c6014085a62e180c03980c90ba217342e385f10bde138c1f480850c064c4c9a04085808200fc3d987b10f5e31ac62b80850c0e44e499c8af48c1f01cc05480c90f6217442e685c7043237042f885ef1bf6138c1f48e33264212f462b428d8c0602a406485db007e1ed43d887af0ba21734307867117aa1e2410c90cf1b8222cc2f8828d0c7e0fa46e687fe8c1f180c2ee9317051a0d3c02d860f036e06ac4418b050019183e3d887b30f6a3324020803f0f5e1c1c60883a38dca223a146c6030f6a1ec42e885cd0be20fa46339313110501ce05480c90bb600fc3da87af1c3e19bc338844504620a341d1838b0702084c113820d0bd606144188e19268201ca1d1c28d0192176c0548e1f0f5e00fc3da866f0ce208c422283a3262a42ec10c8dbd0be217ac6f982511c310e8e3d885d10b9a220471086030bda17bc1f48df31b7a0f3410c8b4e851b03243d985d10b9a0e2c1c0860f1102388430185ed0bde089c1f48df31b7a0a341e682190c6e0e8c59c460f8192176c0548e1f0f6a1ebc01f867104621ec43b4931522063892146c7b50ba217344408e210c0617b42f783e91be636f41e68219169502a6064828d0c1e02a442f87691196388242fc0a90c1e032442f867d1c3217ac458485f851a02a4064872f008249bc42f860f0426176c2e385bf07160e1c1c083790c7e106c10e82191a4636f402d8019082e023c0a3855a919717bc458c2191b7902a64df88cb051a02a433e80a50f0603243da87b10b9a171c45888e90be2138c89c8caa91d302a433e828d014a1e0c447860e916302a433e828d014a1e0c458860e91970a34054867d014a1e0c3078769137e38e4458c5ef111f08646e240a9851a183c44785e70bd602a43b4915881530a3402087830b8e223c2f385cd019217a4271869f0c1e1ed43d889bf1c72380425e8cab116a18ec05448a380821ed43d8928d1775223e146888f0d421acc3c189bf1c59223e3078e2b0bde2532440ce190bce388243dc14701b9217e3d9803f0f5e1c1c157828d0192232c85792d10d2e38846ea85e70bde38645d98dbc907f22cc321460f937e0a3439780c90bb61ec41c5838106f2183c20d883f0f0649bc42f841700ba016c18a8d9f045614c4590485f8e5e183c41f926f0f062ca43d885cd0b8e16fc1c583810ab6217c71c876910f617a42f58e0109c612f41138b6a90f738b433e92d10c81217e2ee85ed0bce17bc7008e2d1b8a109c69788b5221e05f48e481cb1a0e23f40128de4907f029431b80408c1f2ca43da87b30c1e1e0c0208769107e17a42f385eb1bfe370c45a910f222205f462e839c907f029433e87b30f621acc2f685ef1bee36fc45a910f222206041d08287096e1b4a307cb290c1d1ace05280410cfa26ca307c8b5104a232471686450bce1da471c428d8192176c3d887af051a1d743598417137e106c720883f1b9215a430746b38c8e16fc1c5838106f2017402d8da702c20c546b4824f1a6608ac11f821d14ae2c9408e8b2c8c1f3894720869d104a38bc2f485e71c061acc71f428d851a1e2c06489bf1c8220fc6e48e250d3a22d4867910f21b215a4477860e907f38943da87b30b9a171c2f885ef0bd6380c2718e3f1c5e12f433e87111951) (ReplayFast.packedGroup 6 0x1ed42df838106f20294091841d1b5e0864232824f0f1a2922054c0bf0bde174402385c70bda10e420e87b30f620324369828701521f9c03981c30bb61ebc0bf8817102a443c88088b3075e19f432488b507f2147c39b875d1c5d0ebe09182130c8502a603981c3015237040c7c67702fd032603980bf0bde070c25b80c91b82086456c90ea819302fc2f685ef134e12dc20e85d1008e171c21c80c902470e2c02387b50ba216fc1bc8465049e26f45108bac8193174402385c7017e17b421c841d0fce192488a90ea817f0ebc2f8818f00e60ebc0c485d1008e171c8d681850be2048c05f8dfb083a156c30786050191183e3d987b1191618e45ac40bf817e048a2adc7b50f661ec46438c850d622f92091c5d1008e171c1d791ad0be201cc719855b0cfa077c09143a58f6a1ecc3d883a517ea1a9c664455b8f6a37fc682867d083a0f5c62143af80e60e2c1c381fd075e1ad42ad860f1b851ad671586952429183e039838b070e07f41d793030152070c2ed87b10f5e156c71f875d0ebe147c17b821925aa32e22adc3af017e02a21d7c3af1b82370c05f8dbe875f086445a910f237601ca1d2c7b50f6627820f9c21916ad02168e388a480e7021402380730bb61ed43d887af0ba217341c58381044e07cc3af82f7074a288427482190746082c41790d9221e1134867855b03021aac1d78e0e8ab71ebc3d885db03e61d7c17b8073074a2884023808509d2086410590d9089a433c1c0838b044e0e8c3da87b30bd217b492f8e0f0cfa1a8c5bf44e9889a36da1d2c08507020e2c11380470ba216fc22f80730f6a1ec42e383a516ca327433e863b18ea10e42f4894c874b02141c0838b044e011c2e885bf08be01cc2e384e90c7a26f421c83a50bd22ba44a644e98f5e1ec42ed81f30ebe0bdc3ae851f010a0e041c58227008e17442df845f00e61ed42e38b6716c219f431b89bd087217a461241f3810a0e041c58227008e17442df845f00e607cc6db8219264a2c421d7c5e707d2497c8d0867d16950e8e3da87b1074507ce039844d03e50e8e0208649170107ce04283810716089c02385d10b7e117c03985c703e62d9c63085690c7a1da44de8439075e0e941d58ae9118107ce04283810716089c02385d10b7e117c3da87b103e615a4146cb6516c218dc15a41f383e61cdc0d7916083e714dc03941b7968a1a6c231418d855e2e0c63640858ba2011c2e391ad0bd617bc2f880730f6a1ecc0428def1c1e382c33e81b7051a18f40f986a30d562dfc0c68bf2851b382c2e885cd07d2220a0f9c0470be237bc2e885c7235a17bc70785eb1c1619f40db85db007e1ec43d7863d0ed238543ae875f05ee0a3445a90cf11524364306820b07ae08c411c81f319f10a3602385eb1c1617bc70785f1007e1ed43d987af0e221ac43578e130e0a4bcc5f7818d16d106de3da87b3036e321457c86a30d5e182c99840858bd617c40398085031f37dc20e85d1008e171c8d685eb0bde38ac3d987b10b7e117c92f8c7507f6449c63940858bde17c4042841d017e37fa042c67d0ba2011c2e391ad0bd617c43da87b30b9a321457c860b07d2310a039c0470bb600fc3d987b10f5e17442e38e0d010a38a40398e350e0a063c2f885ef235a37ec719841d036e1da471b875d0ebe147c97982f7051a18e45c4428d8f6a1ecc64286af18ed06de3da87b30f62321c57e8607191506b602c8147011d063e6e08219010a37040c78e37015238a40238e0d0f7a1f0c28f90f51ab1063e3d780a90bb61ec43af82f702b708649174073810a38a43da87b307160e040ad85f10bda38cc3888073031e18f431b822716fd063e0ad8085015238a42f88dc1116a22ac2f68e330e221ecc3d88b1d23d205dc4d38b8480e7021471480a902b6433c5df85ed1c661c443d987b100e60e940c78e370ed24d04635418f808e38342ed87b10f5e437a039c0851c52056c2f68e330e2217c43da87b30f620e2c1c0807282b7021471480a9008e38343da87b30f6217442e38dfb087210740ad85ef1c661c446458afb190a22d431c860922222d641cd818d0d6a2f9a0adc0471c1a37ec20e85d10b8e10e404280a91c521ed43d987b11b8217cc45a910f222243ac1ce84b726821b4c143881102fe18e43058c848153011c70685db0ba2171c0548e330bda17bc6fd8439083a056a039cc8b00e632120adcdfb0ba217341c5838107d24c8411380c98f722d1a054c6990d2a1a5c70f8e351c6e47fc9038dde810b011c70685db0f6a1ecc2f485e70c5a37ec71983c7083a3c0a039c639044e2d62023c04700e602a406485db0b9a171c1c58381044e17c42f785eb030a138c04281b70f1626fc8a7803f0f6a1ebc2e685bf06f219c427d931702c248140d640858bb602a4039804707020e2c11385f10bde17ac0c285c70b9a0324271818f045600fc3da87af0b7e1cbc042815b0ab619c42ee9205241106de2e885cd1c0638fc71784bd07d2430c575415b8f6a1ecc3d88dfb1c6638a425e8769195632bc3038b08810b171c02383810716089c2f885cd019217bc27181850bd601cc05485db007e1ed43d785d107d202143388dfb1c6638a499084bd15d502162e685d1008e0e041c582270be217ac1f480730d3e08ac02d85db082e106c0c285ef019216fc98b91ff09f602143b48e391c5613ac51a4085808e)))) (q (q (ReplayFast.packedGroup 6 0x183445b88ad0bae45d486788b30086206401d804707160e1c1c083790c061a9435383c7160a01cc6e3817b046619f471b863100ae15c622283c084671844674864282f70e2c1c3838106f201cc6e386030b7e38fc02188190c1a1a943538b05117622f43df82331ad20834118823f0ae238da039c6a50c1a011c30185bf1c7e010c40c86a7160a0eec25b83c7116e22b445d88bd07160e040ba8219044e01cc6c989bf1c8101ce3da87b100e62d5c5ad86070d6205ea353c047076e247c00a8dc92422342a352c60d00861efc01d803f0f6a1ebc20d84311a66087410688250462473c71b460d808620642e6860d1c5d1736023803f0f6a1ecc2e885cd0c4a188c0e183eb03ea1a0a306ce030b7e38fc45b88ad0bae21a42e885cd0c060fa41e6803b0726011c01f87b50f6217943188e370cfa183463386af073d1a0e6e4856902f918d621887fa8b8f0abc27f45bf808e1ecc3d892130da237242b4890a8b2b011c4cb40738f6a1ecc03944e98b320d4448e43af86a21e3a0c2c18514190d3e2568558851b025404982b4815f050c0578245a4ae20120f9c52d2219048e3da87b102462d545bd863716ed048e10987b50f62431c0914183808e43ca064c047219102060e681a480f70c0c108403b807606741d787b50f5e17442df838b06f21184124867500f606741c5837904921ed43d88595176e2eec31c863480f71a0c1d7403ba2d2011c03d80811bae03240c1803b008e01ec1d787b50ba217342e3843907d237dc20e87e7056a31c462082310c9615c4990403b83060324023807b075e1ed43d8838b070200ec1138b6516c218dc15a823116ce15c47144183808e01ec1d7844f1aa900ee1c880c9008e01ec01d83af007e0e2c1c083790042060c5fc923b045608c48998d55049e363c22781f283070084023807b075e17442e683f1076e106c6aa8183089e08c415a40c9808e01ec01d83af07160de4109894d043a349400c8bf901920e448998d550306363c2278231049e07ce0c480570c5e38ba064c5d10b9a0fc4023807b075e171c21c8df712862142040c3af010203241c58379049234fc2b8844f0f962cba064c08106f20e2c1d782491a7e15c422787cb0191020602387b5007e1ecc31287af180e1fbc040867500ae18bc11881ab0e0e0a341a78569111e006c10c803b075e07cc46b81891b7a09146b6428d87020e2c11383af09d21ed43d8828c89d30ebc01d803f233207ce2278d3a81030e041c58c07044e011c3da803f0f66189401d808103e613a410c92fd162107ce0408ac91ab1020602387b5007e1ecc60383af07020e2c113862503861ec40408dc104322d845b2817d0c6e07ca040c3af180e020443880470f6a00fc3d986230c370f1c1e0408187020e2c11387b10f5e43645df83fb07fe147c04082f70fea1d842b48b67041902061088081041d11d627282af098503263da87b10c6a2eea01dc4750076084c1d78001008e00fc3da87b30ba216fc1c58379049211842b88595041a20c441b90e1215e440430d862503860324451844d0c6b0ad431b8bb68c37011c03d83af1aaa497c9658cad07f511d61c0838b0076089c10983af008e17442e68025180e01ec1f88d55089e060c11882b50836107448f8df68307011c03d83af1aaa113c2e885cd07e216fc23085711c52271423a891f128500ee013861b0076011c01f87b50f6601ec0c1922d1299165659a85948c37011c00090fa8307011c01f87b50f660e2c1c3894d03f618920a2c7bf041d03260d28dde807721542e885bf08c2011c03d8001000e0ebc1c583790192093c6ac8e29159200ec0a2818301150ebe02383af00f6382c6038db70f6a00fc3d98625038608640be881521b2186c8d585708c37011c1d7807b1c16301c6db821907020e2c11380c91c19183e10c91988ab71a6c2eb43af875e38546e88d4b046e0e2c1bc8249008e00fc3da87af0ba216fc1c0855b0ce2383423288a30ed2383c9098db7044e179410c893c8ab70ebc1c58379049215c431a43f98f6a1ec40528bd50e662f321d7cd4b1ba208dc1c5837904921ec43d785d10b7e1a9418992170ebe0abc3178e0d08ca2e5a1d2cc31021e29020c4c53306064582039c60f1909011e2ed87b50f5e00fc039866f008e45a20c2c11114bd048e3da87b1142502a610e82b480e7048c03985cd0152186c2e885f107d1048e05480730c3633d401f838b070e0de40fe824f22f502fe16480f2815301cc1c583810152061411340a9808e02a47068073038602fc2f885ef0bd606247078e0b0cfa0e9445a88a923421842064c5d10b7e0e2c1bc8465049e2c4205fc047015236dc10c8073038605f440a910f21b2011c70685db0f621ebc2e885bf08be2d9c10588b505ee06bc3af8e14815301cc0e180470ba2171c05485e90bce17ac21c80c907020e2c11387b30f6238cc6e08dfb083a08645ad80bf16b1032605485eb07020e2c11385d1008e171c2f484390192107409141f387f6440440b41238fce1ed43d885d10b7e117c4de889703e613a2064c0a90bd60e041c582270ba2011c2f485e70b7e0e1c1bc8daf1bfe086422f844d0db102fe35886af15fd02a605f85ef0bda03246e080a91bf50326091867d0191048e05f85ef0bda36fc0548df6819301cc1c58387017e17bc2e880470b8e17b421c89a7040a) (q (ReplayFast.packedGroup 6 0x21a4462481d8a221c92402c1bf06b60b9401c47ff8be206623fbc09d0fbe4cfa3fac57b0ef91fc62d087590f3d0db628d851706d914d63f8889d0a691fbe337826b8cf209ac8f1459f804217c48688417123e14542cf85770906060a1bcc59d06f11f9e96387748f97004c0f881988f87028c01947b58026077c3da47bb8afe060a3dcc2a90ad11ed60cb833303311ece0f085f9032e00040df444182ca077c2ec81be887b11042e2843c8f631c1c38685110e5916ae2d587a08f5f0f3c1ce47a58d72184a3c8c59f0b4a12d23c6c54f09690de628783788f1711441ff478991f2236239bc3530e630b9c38bc26d065a00ea389c17302e200940098712817f05b40b880be8e27077c0264703803a05bc0b891a48dcf007c06b46d982de05c406b46cd879a18441e086b9a2ea2312347c48f0d1d1ad601192088d671434358c5a503051abe2fd87930e091a9e2a784168d4b10741fd4683a15e43841e186e7034d1896288872a8c4318bc306c5f51095175627b84b08ba30bcc31045cd8b4e0d7c380879e8b7f073430988c7034d1656425877e8ad3053423ac01701a904ae2d4812a88c7147439641958bd60652201c3370bca18bc3be43f982120f8402743a38a9e12ca1c7c5790afe12ca1c5c08f011209bc05e43878c62016c2198414807300e46c5414b8072052a1c0c03925990de601c882c849700e43fb4233807220a2105c039152d06c601c91e0835f00e48f741838072175201dc38f007300ec01c86330b29048e66383c081a309140a140c98a3e111420c40a788360296222841480e74d3435c4057874a2ab2023c111145d010631885e4807f118c32b403980ae00ec1c98047007e1ecc3d880730bca18c402080390ed238cc3689213050e08cc6e0808b8f76060201cc04100e600ec0238393007e1794064838b070200e41138233024600ec3d88b43014e017402b80c90116104c28f8749028a2442045c03b0c6227aa01cc04100e600ec0238393007e17940648039042648ba01cc03b0c62011c01c841b21fe01c201cd2131c66011c3d880391a5230145ad820f084e20bc6fd88ab00420eec0cd84b7050e1af201cc03b0726011c2e8838b00b600640458197001a00e405e404180e600ec0238393007e179402b838b07020bdc14180a500820a7c113404185ee00ec0238393007e17943188b5d050a017402b87f50f6201041198c05040e00640cb800d036245e45e78407175d010602082830076011c1c9803f0bca18c406480570f622c8420385511c3e0a7c143803b008e0e4c01f85e50c6237040c18e3301a21af491388f081a3011c25b84bd19c237ea052c7f5007618c43d7838b07021da439a8e33014a2b4c90980d08247106c038407380760e4c023803f0bca015c03987f502461da439980a50c7200ec5698403035e03241c583810496484c105424b80ae03241c583810d66301c105c22716ce31920d7c64700ae0324023803f0f6a1ecc1c5838106f2092c588822724261acc6f0862504722b3a091c05700e61fd432380c900760e2c1bc8123035e092c1c38403175e084c63241af8246015c03987f50a3e191c01f87b30f5e082c92e81ae8417015c1c58379049e0fe20d7c05700821e0c064867d24a2301c4478c648247015c0208783019208e411f8a21024647fc6b24123807e1ecc3d78de50e0a139487240738c8e015c01d8393008e00fc3da87b30f621ebc1c583790bca048c0d7870723fe0abc12580732426082c1c3840d179e192c65f438798c2228a105c0570ed21cd485b8de080e7191c1c58379035e47fc12587b3007e1ebc38382af00ae011c01d83930bca048c1c0822700e62c4410c8dab047206a4451873521ad06be02b804700760e4c01f85e502461e0c3d987b107160e040d78dc5044e223c0398b67070e1da439a8e3904161b4441782870f6d0e1e3d883a316c906be02b81230f06191c01d87b50f620e2c1bc92131c721da40d78cbf081a318412788a2835f191c01d87b107160de433e864b0c924944603824b177610345e741238c8e00ec3d7838b07020de4052804115a618e4201840719322df4510822717a2484c1258c070d6503461138639080e2df2064c0570f6600fc3d780c90e0e0abc38281af0d3e1a5c39b803b0726011c8ff85e522f218c406892131bc238cc11c81a9103a207c22290d91146082c39886390149034601d8047072600fc2f283810716089c3d987b100e6048c11980d104f61b448ac4233807618c487641238076011c1c9803f0bca18c43d987b11622387c71986cf0da212b413d8b4080e700ec201807281931a5c34d8b29019238e2039c40d0245015e01d8393008e00fc3da87b307160e0402b80731c5e08cc72092df0bca18c471b8569044e19f43d24233a3fe37ac3d9803f0f5e015c38382af00e638bc01d8393008e1ed43d8838b0702179431891791c6e19f411c81a917aa2f4c40f86a3190638fc32a9213088a15a41138b1080e7011c01f87b50f661ebc312862303860f1c03982331c8247fc382870708ea37aa119c0570d3a1a5438b4073808e1ed401f87b30c460f1c31281c30b9a1fbc4098deb21c242bc2b8807282f72a741cf4057808e00fc3da87b30086175c40c915d22ea015c71786250c46070c1e383c1088a01cc6f58c070d0501ce3da87af034a08e4118871280af) (ReplayFast.packedGroup 6 0x11cc12c8c1f0cc22e72117c5d307121a440b989ab02da2a340b183010cba2e7460f82590b2e11cc42e41d98b320eba0acc37f0b921df4310877e82ab05c408b89e501fe30bc28582e3020605bc5148173135605b4546816306fe17241c4826308fe05641d2877d0efe05540ec8321064a04f45f08b410f8e00ac9a48adc82ab25140b889e502e626ac0b68a8d02de0d440aa834d06921f043f48b9d17f60474014802b11062b720ecc26312150566131850b05c60ca40ec8159121507662ba847f02d103fe0818117128a05c44f2816f145205cc4d5816d151a011c2e7838502c60dfc2e4836b01fe0b7c16a82db15ba2fec5f0861f06ce30b43e0847f0b3207643bf87290ba20e9436d8c190aea142427441d982e227940b78a2902da2a340b186a10d8a1b0461383a50ade14143f34103822e25140b68a8d008e05bc1bf85d30b920e243d687a70f52337461687c1074a1d3434891e30cb6165207fc1170a4a0dac12f817113ca05bc5148173135605b454680470b9e0e140b1837f0b920e241b791dd10ae289493082fd122a209c60c80ff15ba00ac0818c2709da1dfc39683a50c0618740ec8c2d02ea11fc31c80b31682018411740ff822e14941b5825f008e03fa292c94502da2a340b7835106921f041b38bfa86d705bc08b8a2902da2a341bf85c906420ca45f0836b074903fe0b889e502de28a40b989ab02da2a342e7816306de4774930891505fa30642e884ed184e141407f42fda4c2142417e44ed8d421afc1d285750ee9097e0b989ab04be098c56e861f18590dae360877e86cf173c2e0838506ee1bec3958a9724810c062e983890cbe1a4217ec02d0201045e0898116856f0dfc1c49348823b17041bb874d0fca2a5a08bc16d02de04644fe40579796211415b40478b8205b41bb81710e5e015c3cf80470df61be407b4111914a226c276404780ae17241bf872f0efa05b40b782fd008e047408b873b1405011e39785c106ee1e7c36d87a102e605bc3368301008e0dac088895d08fe11cc515865d144d011e1b3850b05c617241bf872f0efa011c3d4852b0a4a05cc0b1816f0ba60e2404288af0c0624148f1871b0ed621742c9811112ba098c515459382e605b44b58263151d0c062e4837f0e5e1df402383670b820ddc3d0879f0db6164c180466d82da05bc54881111459011e0b6816f008d164e0b9816f06d604441a6895d142e11fc32f8a2a86d705cc0b6896b08fe11cc547865d15110d9e0b6816f02e2273408889d486030d9c1b5852b0a4a058c28588af120a19b217ec72f0b820ddc02b879f0db617241bf877d0ba60e240b8859323c61db417e8c3113ca30bc171850b0e021ff407f42fd82e605b40b182fd0602275c0878aab155a25d438e8aa88edb05cc0b1816f02e228a45208a3f12c6273c51e82fd06021c763d482e30a16098c5e48701920e19b63b4871a8b271cbc2e0837700ae1e7c36d87a10b920dfc3be816d02de180c56482fd06021db42c98a3f021e2aaa2c9c9d70db605cc0b1816f0f560b8c285871d11f6240c483884513c62f24567808515a6043c2cb859312c628dc51c82b704b219b43808a1495a7191c0b9816d12ea227c12c8aa90cbe29ca567c64702e605b4567810f12ea227c2398aa90cba2a7a567c64702e605bc4b1889f08e628f432e8a368edb17241bf872f0efa05b40b78acf0eda2902567c10f0aea2ab24ebc16d02de05c44eb810f139d02163d582e30a16021438e4ac98c8e05cc0b6816302de05c454689ab186228a44f28c2f0f5215d4171850b0e3a240c48289e3113e30b432e8c1f0b2e11cc457461f8ba60e2430f91e280af05b40b787c10b920dfc397877d00ae2b240b68a8d02de0434514405782da05bc3a0873500ad2b260b6816f0e66011e0238a92958735fc2118d109573009c0df40c787120dfc0b78173018d2ac61838282953b0f3494c416b82ce05ac0354a99847e195254bc79f0c421e8a52ac2ef0d8a1cb2525c41709021062524c0150769291e2bc843e948b22b44094a438be2135c6704a3b896e03722d6c5ad0f3d28d615086d6945f154425a4a218bb61b3c17786d6942710c42094a0b8c664bfa398c35303361cc490e46b389020e3c25a86b3096527ae2648c9293d318c420c49e7861e0b1c14249e18bee4a2a4e3d0cf1906476a4e2c08d137e089a4e1c21f02f926fe0b9816f003202224dec793241d26d6150921c93670abc07b49a789f603da4cbc3c7038618a24a7c5d30b924a2c221461ba2ea186a4a6d16f02f9252e0e48b3892870e141bf838906ee348c2a88d10927b0f3c675491d8e421b42488c7690d2e01c2062c0c50281242e07f8c9f10ad23c6194877491df179c390862891d305cc0b881c30056015466f41a183420abc07948d985da0b940df48cb87ae1c441cf88250c251fb614f87ec869f15dc2ce834e845b0a041958284845308a41be822c91830e0c1bd82e50456064a458c053009a143c24881829147115c89a489f84c611fc342489d872a0e4c2d284610b9613ea44bc50f09f5223e1c883930b0a10e2441c2e704ce06ac10140fb804603ea440c881050a0d5c0b0885f89ea217a440c35d01de058442fc5a309690ee621883b890ab177c428c1c1037e0a04142835504ce0bb414e803a905b0884111803a90530d7c2d387010f451dee19b877a904b))) (q (ReplayFast.packedGroup 6 0x26fc6bb80070776062c26a869d1b0d0c5e3a6816d0ba60c5c8c2888f12650c5e2fe8d711a6a113c11b82b4860301842e4837f0efe35fc0aa8793040e173c1c2817302da05bc5308967125a02342b580af023a106c6c6872b14c618143b742078426086410e8d6b1a2217bc00c917c82ab1d342e4837f0efe17040b9816f0ba60ddc6c887a30cfa36342fb820702aa084c10c821d1ad634448c2888f0119081e6bf841d251635da0aacd91060235fa08bc22f02060c6c09780ff02da05bc09a8047022e36443b186331afe055410386370603097c69a42fd82da0dfc2e985c9071210fc1158a5e84bf11441df42078b8205cc0b6837f0ba60e24556897914ca15ac1158061015e11442328aa482ab05b41c483770c72081c1278a78822f05540974103825e045c317876304be04bc08b80850f2605b40b9896b126203fc117804702de04d42e7838506fe17243bf81591b1a1cac54886050c0e2a1452882b71a2201940818a86856f173c0b9816f0ba601241f4410382da05cc4b585d30b92018403181030886296c2f682b70da9097e0978085022e1e4c07f816d02e625ac23f867b0b2605c44ea8931151a05bc09a80470b9e0e141bf85d30b9235fc12f877f02b236343958a9105c6142c3028a8506022a1c21f806105f90c06317816d07ee10745448d770cce186217ec16d02e625ac0b889d50b9e174c3f583f084bf04bc0aa8117845e05b4546856b02e625ac4988085025e03fc0b78135008e17042e985c906ee36443d1867d1b1a045c319874d1afe2a4c19486370c722a1c8d1843f08a20184057411786fe172408b4085825e03fc023816d02de04d45e28d91010a2a54325830114d502160b6816f026a011c07f812f178a36443b286330ec21cbc117838906ee0bf4042824f02da29ec11f8d34810b15ac6bf8d910cfa1a0433f85c906fe1dfc668816d02c605c41a2858d0c96192429b830113a2097c53386c114ee1b74042430187120ddc12742fd9b2217040b685d3155e192422f8a9e825f011c0b6816f026a17041bb8da305fa0c043d0812f0e761cd4557412f825e2a32180c16d02de04d40238da305fa1da46ca80ff0c720dfc1c4831706922a344988a5b14d61ccc1808a94869305b41bf83890e761cd449b8a6114e62abc180c6690cca0c0218bc16d02de04d40238da305fa1da46ca80ff0c7205cc1bf838906921cec39a893712ea298455782df062e2a7a1a4c16d02de04d40238da305fa1da46ca80ff0c7205cc1bf8389151a24c44b58a5b0e660b7c54a8a89062f199c33183018bca17bc11342fd82da05bc09a80471b4617241bf877d01fe08bc6688aad152615ac3a0831b0e862aec17e82ff02da05cc4bc826302c60dbc403814300c6019403842fd82e205b44ec893b05aa0b8c5408367156d03fe023816d02de04d40b9837f0ba617241c480ff0efa368c17e8691062e2ab454989790e822aec18083af05be29e218bc3890ba605b42e4837f01fe1df4023816f026a368c17e91e30d2217041bb87691b2a0d2454689310e660c5c54a43498b8205b41bb873b0e6a24dc55783178f3e19643f242fd951e2aa439d8ab281ff0d2418b816d02de0dfc2e48171069a18bc17e83af12722a84559866701fe1dfa1d7c16d0ba60e248f1865d126a056455243a586de0dae4038140869b0d2418b822f008e05b40b781350ba60e243488aa1069a1d9c3b186330a890d366c8816d02e6174c1c4869112ee1e040b7865111a6232431f864108360194109808d1a210d2618b816d0b82174c1c48bc50eca1a44319845f15410c5e117804702da05bc09a85d307120ddc18b8349178a1a446c88ab50c9e093c53a434982e605b42e9838906921a448f183011a6a0d344bc809714f10d360b9816d06fe17243bf834d012e249c0ac434d925e18821a4c17302da25dc559874d06920b7c53a43498b920dfc0b68ab30efe05cc4bb8939155205c43c0816f04620d246c8866901fd0d26222817302de194c46988c90c7e190420d806507ee084c208808d1dad0c5e023816d02de04d43b382fd1b221d8c31983491afd0bf63b3815485b746440a0422f808e05b40b7813502e6174c1c489f713fa24ac4aa822f13fe1a448f1815914061cec6d187610602197417e422f82da05bc4fe89f7026a011c1178d9105b6280c39d8da30ec21d8c3198d7f062e0d262288d34862f05b40b785d30a8a27e216dc16d02de04d4023822f1b2219f46c6817312aa11fc131892b02e2272c4fe89f719a2058c1bf85c90efa1dfc08e872f140a1d941a2858d0c9619243198d7f0a6e097c4f986c10d9628044fd850b0dba16ca12fc31705b6214a117c16f02e605b44aa8047026a0dfc2e4822f14061df45e2825f0cd2199c17ec9f113f20b7e04b8d3484bf17241bf877d0c5e1dfc0b7816d125605c407fc0ff0d8e0362117c16d02de27f44fb8135008e1d9c39d8da302ab18bc3b140ff8d92100a023c0ff023e011a08bc7e50efe1d8a081c16d02e625ac0b789f70ba61724030806510022a1a07fc04702da05bc07f811513ed03fe08d804782da05bc08b8a8d02aa30b40238351069a1f041808b9c808f05bc08b8a2902da2a344a285d307120554616869123c605641d283290aea191c0b889e501fe30bc28582e3020605cc4d5804702c608bc3e085990f1e248c49288af1792) (q (ReplayFast.packedGroup 6 0x116606485ab09d622ec2eb8c5f111a45d425584e726520f142b383c907ee162c22c8d491a8a221a2d5c5351ebd03262ed805b0b5613ac2d6841b0742218c43390e1111a0f1406484aa8b5b016c07084150a3e111486084aa8b5717742eb886901820e7c79183cf077e39922a2c5351e76016c2ee85d710d20e7c1e780172292395a122c15d1e663cd42ee82451e5a16ac25b82a7002e036c2a28f2b00b60da22d5c53900b616b42d545d18a9e0d342d9c6b3083116b6272878d096a3cdc28f8769117622f448786b70dc61d122d5c5d709d3176c8ba886909d109162ed84bd0a72016c122459f8a2e12c22cbc043055e45740d345958e1e1aba2c9c0c11e41163629a8f5c8ac331a41cf455f9176010c62f88bd10321af431e81808a8b107425b84b30a3e443224fc49f221914e629a8f2a8937126c1cf4535883a317a295c3cd2351149698f88648a17072c1e6817a8a0b05c40b780d889db0f3c0e4817a886710cc0c140bd86fa0cb4197805b0bb6038420a80bd011913a61e280a70741091e11c8246829701640a544738bde1cc2232c59f0829118e34d86f088831a6491c443f8d2a47a2209c69524910976284825c82d31eac0b4440385ce23021fcc01f07f10efe00786b4875f18bc8cd40ff8bee03fa1d3c57511e108062f6801f268d07fe100838303fd0dbe31789bc86db0f7c4f541ad802e06b21b3c05b14250d3631986a68693009422043458bd61eca0b1c02702c5050e1ac81428643145c52a431786c616b217ac2f508c50c061c8836c85fb0d643f842db8be2247a0f4c02703d10ae62c488e4856f1a0c30942458bae451c434917509d60f1497580a7255d08be1eb839e840f115c1208ad0815b1a6c05641a18ac216e42af412b800e041460e812b01e5062e641881e82c717fc16881c082bb0b34140415984b61a120aacf6b089a3d6205ec487017a02ec0078861011d040608082b9108a1fca0a1c7590b421e8208ec16f02e212dc06c4117916a22ac35e410382da05c400080f481c3016c20b40c587820f1c94d40b389ee12d2057d3090cad02b63c186f681570c84062408389aa12ca023c16d02de04d4023808304321c0c6b54083810602161bf83890155020e05680610106011c0b7808502e6260c4c589570686163c2b5831b01c102b6041804702da05bc09a817306fe174c2e483891a2208ac10e80ad087e2b0c4c240ad82da05bc09a804701060e241bf822b1a2208740b98983131602b43978957063615ac042858f07ea0552056c17306fe17243be8da30e762632041c04702da05bc09a808502e605c404180af1afe02b4001800700b602cc6888d3519d608740498095009e08341e38122815b106c0b9816f06fe17241c48377082e104c31986310efa368c2d589c502e605bc1bf83891a2208ac032821d015a283c3998a108167016c68880a31a6902be20d817302de0dfc1c483f515860234055c703044d020e0b6816f026a011c04281730ba617240418213043208746b58d1100320234043800700b634d46bf91ad012602540cb83fb10fe42bc05f81c302da05c40d08d708107011c0b6816f026a0214081816d02de04d4023808519a205cc0b1837f07120fd40ac822b009235dc0598ceb0106163c69a80930156083441b882f10d223241d0839d255e19142b685010a69020e023816d02de04d40598ceb02e60e241bf8159045601246bb811700c2020c04285cf0ba6047449e83eb0f5e28cc43288b30c8a190c2ba80af0636306208ec16f02e2024c106883710d2034692c83a0816705b40b78135008e0e241bf815904560184113808506ee00a43898d711a6a09240499269105e2324322864304c611fc059811d143e2e7418e857501a104760b6816f026a011c1c4837f02b208ac11387131ae234d4934882f119219140148061010a04746b8816f07120ddc69a82490126459c50b882f0ad6232432286430652098c23f8143048a02ca0acc393022e05b40b78135008e02142e985c907120ddc0ae8d110886081c0ac822f1a6a024c0518095164a33ac59f818b049108be0b889db002a0e9c675802d1675081e0ae8d1107260e241bb8d350126028c04a8b2d19d62d7c124801503171014580415d82e605bc02d8017010d05660b6816f026a011c69a804702da05bc09a80850126083441788c90c8a047639d811d0c66368a097c1f5032d04760b6816f026a304c6d14117808e05b40b78135010a0dfc1c48117045628345aa8b3d0ad6163c1a1831b023a04bc39781558a7222844048140825f0dfc2e4877d1b461cec5ad411d851a057416d880c822f05cc0b7837f0712023411389bf00b6040e69a828d1afd03fe2f387210c450216023816d02de04d411780ff025e021408b8103072604743a685c906fe1dfc0b9816f02b205541098219043a35ac688805b0032021a0aac5cf0f260e14395839302da0dfc1c48155230a17f433486671ae227a402d8d35045608dc52b41559b1a0e140b9816d06fe0e246b5822712ce298c302860714ba293415b81fd1a2217f40328619167235da08ec5c906fe1dfc6c8867d0239040e08b822f02060c6c042812f01fe05b40b78135008e055208ec11d1b1905562e4837f0efe081c0aa8ac305f905562e4837f0efe35fc0aa86470f26366c103838507120ddc18082270bde006418b841b083a) (ReplayFast.packedGroup 6 0x48cc36a4933883e0ff2498c147011124be1dd8379096524b61578c1c8f77475c1db850d0f7524ae21883b6924f08dc11f903c924b07d43f6491f80b60174768491d828e0cca3b8c3cf0ee120261c9880882cb00940b2471d8ed61c722e8c6330ba1245634a8cce900b17ac402490b8bce247244dc5e7113507c600e81f08f8301743e045058c62141205fc027017d241e0a381309207027c28f82f702a604e247dcc69045d1f0e1eb81d50f8523c620d841091cb072c925461d872617e4319884a83d717e40f5861c910f07d40098198900b001400488048acb221c2b248d3a3b6328c1e04565a1c242bc1e0856503491f0631987c08a730a1c29c48c1879a072c26148a58e1e18a2348c50d0e15122e24582750d212286318919a900b17e4402489b8e421b3a449c5a70f3915960e18564911f09cc0fe4807896e201a443c67b0ca9220e0e181a690f708fc108485d883e085c5c446bf850e1afc36a485791be195a424c52f207121167eb869d100120fe41181a68f43169c3d046c7850e1b1a320c8c90c811ed638792028e2722ec47c80ac82cb1c4c0b2435b8e421b52132d0790d3641da0b2c7b52476077c0b281bf033209941ad88d90075201693981e1033220140cb482786b21e8a406c6d70d9e0bbc31248098c661792403c2870dad20067e0869b1f851ff611c90ad261219523f9d1830c851fc610c820c8fd74c3435247e9948a236a3f3c80911311f1e22890a28f83155420b46c98d921d7a3d9c68707410cee19d875e8f5b11444c7471b839608e438d47ab85d61cb23d4c44f154e23b23d3c7a90bd61e9a3d4c7a91f0d1db63b685eb0bde41f23d4c5e71f151e9e2f78fc68f1f224c262476d9ffa179c7fc476b8bde17b47c0474d843a083a3a3cf090bde3b9a23dc47b00dd1d163a290630bd242223a2c5e70bda417a399c7930ec91cc60e589c28e3b3e2c2f88fa88e3725349a246dd8dba22d2380c04d1056014a37dc27123c5075e61c81d7150623aa37cc42718291bde8cf83c08de3080c0c946dda2223052359c3cf0d651b1e3b38658814b106c05283c08d8308fc22b8ca48d7f1c3c30941f183e20a940c946b581420272359ce170f5d1ac61e783c08d4f013c70d804c8ae343842b84687907e2192341c3cf1391062e32a818b268919b60e581d51d2509ae2ed85d90f2609ac1b746699ea21a647a546659e661a6479646638396072472f4661828e035a32fc2cd01f10d362ed85d9234d0cce0439237011d07961998226817b02f40f2834c8cbb0bbc396465ba43208ba325c16f02e6021a324c7d1102d07961cb85f303d2009c2ec829b059202fc14281c1037e0d540f2803a8b1b0b2c0dd4539838605fa1a6c0bd069a14e4325858d096e12cc28f86488cb3060432288b31029192e25b84b30a3e15442a7858d0c95194e3b487488c973ccc7898f370ed222ec48783030e910d3605e8539069a16361438219102114e605e864b0a721634328c2870abd193e16692168c9702f4325805b050e194427685dd0abe193a328c2870abe3d0a327c1b51cc5192e02d80170bba452472a83cf235105ee1e7817a88671d9c21f442d885a10ca324cba91e5518f61e788488c7314cc88646378832292c358461f8f261d7230ec025037d053e00b84d3029e0372302c17102de0352274c32d0119139e34384890c590e363c8846083631e043a340bda48a02f208ec2cb050103260608f12817b06c405e811d019212dc1c685d722ea12c4272813f255a0f0c1e781051cb50e3625b8f5b0962175c25984e522ea440428f83c307320ff2064c4b7071a181425e80c91e790d3679984bd1e5904761a684b7023a12c21b4c2392689047625b811d0bae45d402d85db096614ec2a384f1030610b420a84e517850d361a6836900b612dc2eb87d10c0a12dc25e84e6871b3dcc25e8f6286d3016c08e84b70bb63d0c25e8f3d002e12c409f80dd09661394289814f0a8e060c2168415088a43921a6c05b096e177479984bd1e5a0da415340bd836202f4274861d0193433c86c828305ee42b205ec0c918be106c2ed805b069a0e341418281017a16b61a98314870f0f3c1cf40c9819216b42eb8869073e177429a83cf1cb60efc1c344e98a6a3d6a064c05b0192175c434839f079e13a472e40c982ba032230ec5351e75181e2bb857f082d18163028f648b5b14d47ab43878bae030443490eb1e31091627884cd096106c6122815d036216b43038387096e187427284b1027e03f40828e5d079e072401a87cf116d187625b861d096e175c8ba910107860f3c1cc84b30a3e187c00183fd266e396a30fc4b10bba0da600b83688c3b005c2eb917507860f3c06d81051cb90e1e30384b7070d141602d845b085a10521c3c05b0bae45d43e8838709ca12c4273c4e7002e0f3c0e480db01fa00d21c3c50500b6176c1e283c3088a0f3c1c38419082a10b42738547030613c4258436986d2036a303c4b7097a181600b80c110f63c822d6c4b71e8612f479e80170962036c2a2c0e9050111661cf923f265106c62a2864708b206c42eb8869073e0f3c1e3804322ba14d472d800f05020abc0d381c30046499a2d5c3cf248513a62ee866a89cf17740da8e5c8363016c2ed85d718be21a4274841b073e139420a83cf08b6176c070805b082a177400b81b51cba0e2c25884cd0361)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xae0b8821d13ba00b401584c2812b05cc0b78a1d1332018c595408d82e605b411b8a7113320254568405f8182366a02ac0bf0a3e17040b6816f0b920e241bb8171010a01542ac855714b6483490b8a77000e016415782cd01ea0924272805f0db212dc0ca81e11ac234b4046887f215e4a82046c51f0119078625b851f03c23484686869d0956222495041e18a3e078434e82dc83c3353453082170e0636ea0cac38906ee09246e98de31a7a345434e84ab11162efc046c3fd07fe1114033405f9c0a38446e78d470d3a4a844119147095612dc36c405582da02fc02f8dcf010a05cc2e9838906ee05c41c682491a8e08dc04684e5095a065407982af2542208c40d881f22ea443c86c83c3078e078452e801300aa003c6d981c3138634720f0cd4719ee07848f98ded19264c7400d8d1c832b021402f85d3071a0e241bb80bf0492023425680010db102366a3816d0ba605c408180f5000e008c3258cf71a3a291c4aa405f82da021405f851f02e605bc2e98171071a065402f808d1ae2113c3d484e5020603d400380230c9633c468a80a312be04344b8408d846e023223cc87f110a42bc068c7bf2249023628f844f07fe26cc43f405f832a0e54042851f0dce35040468d0d00be107c1fe887d036a44443d78ce4811b05cc0b78171011a106c1fe887d2222005c068419587120ddc05f824902da263c042816f02e2298c23c8d3d1ac2359c34d819505ee04c41428003000e0abc07a84e5095a2a044dc8ce5078647cc1e38a87192635020caca63010a0e241bb80bf049211e46b3816d131e358434d88b721c2182c157808502da263c6b090e10c16298c6b3869b0a3e05bc420813104f60652420c05914ea3432305c17302da05bc2e985c902e203dc07989f109ca12b40008ce50786472c8f983c708e235020cac0bf1a7a05b44c78d6102e605c487090af11ea069c0e1884109ca0f0c37a83c70c1601546a98ce5032a26360e48d389083070c05f8d3d072a040c4c691491a72072467244798b820ddc0b6898f14c61e7c2e9838d072a02fc28f85cf070a05cc0b785c9148204c417b8a8f0206472c8a487a9089e458411b88411bc633c468a86e312aa11e421d92b90e51297e52f9166951f13943d44a4182da05bc0b88003000e2902546c0850c9529760b9817114b91b9e0b7817109ae1b9a544c4d70ba905ee25e817a950b2a146724a8799ca0f546a94a8588ae34023adc75b10952a0e0088a8182e605c4026804f14f3070c1e384c294ef000c2e0816d02de172402381310ab129d661f8d4694d305b40b88a688153108c11b80a893f3108c4f7c21d122125560b9816d00ce028c4b7406782e605b44fc806712aa01a44b3809912fd25560b9816d02de256404c895480cf05b40b78067012a01944f749f9930e01944fc498782e605bc4c3806912bd29ce1c2837f07120ddc66f83cf1a3107860f08cf694db08fc0db4a6b88a208fc5a241e194d638220ddc1e10bf206ea535c5cf0b82174c1ea846107e225b2534c2cd01e5299e1ea8a658e2216fa4c9c9931bea0f546794a638626154c0234a61a4d2297e85892a0936705b40b890e1215e0f140d484e5136527e60b6816f1436024c4fc4a5d8046013a4c8cb91132202545344a5b8b8217242ac83130aad295634a8af094a308dc9964a4181ea12b406b4a3f88ae0f1251ec5c10ba617d42334a398d2e2bc24b6c17302da25b24d8c2370349264e1e683cf19f925b653689b1132602644b649b182e605b44d84a3786fe0e241134a33a3f645449344a2d8472113415a46a782e605c401186a69457041c26e80d69453136c26f8182910f17ac4434a2786b20c5250fc2930501285e2e283f09427145c9194a1189c217b436a4a0f850a009c1ba835507de1d3c08291d8941b06fc0e08361007528161e69242929b0d5c4a64a038b4212d22c6c5ff0b1928062ff82cb037d27fe3bc877f0a7a160425946258e5618942cf49fd88ae195a0dfc1bf04ce07024a8c33106291e8e3d189510b4e12d24fdc5130a3212c24c1d0a5130627de288865c825f17ac09749f380b2016c2ae49f1804603ca4f5c393249919d61348674824304840b049e58022160a093c127001925168fc8d0e8927124c4a24473854211ca4edc05b036904d608280d481df09ec25a84b301a603bc09a44d189a212ca4ecc0e5001918ee0e5863a8d9b128445b463b938218ec36648518bc2002442849d7857e0a5414047f38fe608324eac7d110d200d41cf80fd096e036a4e8c2d11571160e06a80db0b06054239bc2810506066439b819a939f15dc2d08182939b07248b840b7816e07dc1f280549397272c4e6852f0a6241724e6d0670a6641624e5cfad1f4614b47d049c5938a3e3c7c2852d1f0527168de85330a623fda3ffc0210ffd26fe27a84b4909321248218f950a6640ba424c8490a6214b47c9484990923e7a31bc6070c6d26f614982bf050126ae166870c931f175427b82cd189205724c6c01d0325260e16585ff0e1925e643f897791aa2d124bac7691f15258e7c687831f11255e098894d86ba0a122c4c58902a11d3e013874e928b09dc05d447388e60a0a49ec4b1000217b4497493b8112121c1c549398d5e0ebc8cb82eb0bd21cb22d9c5df0b66105a31bc50d0c6d187e317861e926f15dc286859d030524be49791d6926b) (ReplayFast.packedGroup 6 0x5b40b78217041e20dc3ec806919e208dc4bf8a57141201941464069842e17040b9816d0ba6028c034920112ce02642308986805b00b4381838502e60e240b88023002a297402683e3017e07f2049c02d0e060154042817307120ddc6a38db3017e085c1248dcf046e01a49968cf71c1200541f18a5c805b01843818055010a00ac02382f702e6174c2e4838906ee10ec05f82490126025401684450206031c6e78cf701e236ca063c41f018d040e0b98dcb19e636b4078c23700d1031e0b980c71b5233bc11b80a31329031e10b91a2812b0e241c281fb0b92174c030843b010a339469c8d3d1a8e350410b81c9083e2afa049c38906ee02fc12485c90ba60154030843b0e060214015804705ee05cc0b6816f012634e46a38d41042e217420f86a7130a2c9c0c291a3000604cc16f409380aa0e241bb80bf049217242e98061087602142e08461005901f6227823722ce26cc41840558e0600ac023837706fe05b40b78055000e04cc18a86330ba6170420c84670126199c3ae85c90002105c51b864b0886173c011839300fa0fc42ec91d714161b2c1c285fb0e562842049c5d30726015400380010056011c1bb837f02da05bc09983150c66105c2e48a370c96110c2f283ab0db101f651e807d018e253a02ac02b008e05b40b880f304f60154001860480fb28f403e406790e623e4626405f843201c202ac02b008e05b40b880f514d20ddc1c985cf0b8205bc1bf85d30b9204cc00683150c66105c27d84b3075a2d42015c055017e05b41bf83770056263c2a8854f062a0a14049805f000e000401180f10129017e02a802b0a9e15441bb837f062a0a14157809300be019c0818a8319c9040e38186e71a721dc46a04067805605c40b680f5095a024c02a86d90aa20ddc1bf854f062a0a141578067046e4a8440f90d92639019e11b92a1103e436400b80668127017c01580bf00aa153c2a8837706fe0c541428283071209241c98d3d1ae2379c1818093095a03c40818cf1036a05cc0b8800300b61024207804d1a2a46dc01641038db20c0c0b9816d02de040c4b5810d12b9040e05180171a29024e0b9816d17362a2c04989a880bf02fc02a802b02da263c2a7855106ee0dfc18a828302e2139408180f5000e008c04a805f1bc502562a8837706fe153c18a828309621dec25b85c10f3e0e24124855106ee0dfc2a78315050a0abc1418287012a339438186e71a7213b46a040958aa2153c0b9816f046e4a8440f90d9151a459c03380951a12368c051811312b102560b9830319d6028c4ce8735133d019e2a78495128601ec698405f86ee0dfc18a85c10f3e34f46788d711bce0c0c02f8a8d1a29017e2e7838502e6028c4d786e305461ca44d6402b817e05b40b8802b09ca03dc166805f1ba613ac6f1405f82e205b401584e501ea008c00380f7055e040c05f806702e205b427280f5000e03dc081816f00be04c4046c27b0c09017e0b8816d09ca03dc16684eb00bd019e1c483770492353467d82372542207c86c808d04222a34033408d82da05bc93a8130805700ac0008a690b9e170427d810280d3028c10b897e80cf0e140b9816d02de0dfc1c483771a9a348c6c3823701462564087896880c708dc89f4031842e47ea015c0bf0b9e17040b6817100560abc4d380f302ba001c1438285151a0bdc0188d150e0636a410b808a806302fc02a81710b9e17040b6802b055e269c4f880f302ba0a1c1c483770492001c5468031050a0bdc0338063078a11140348a8480cf02fc02a81710b9e17040b6802b055e269c4f880f302ba0a1c1c483770492001c5468031012a0f141e1844508ae0f1c03383d500d202347134095855e0a1417b806390e243648b340319a7a34346728031078621b488787031a72085c0e48178806333941e38a87079e02346a0402b87120ddc05f824900aa05b40b8802b059a29a44f88285000e0bdc54680311a7a3394031844500d242dc6ab40698ba60e2431885fb082a19cc4a791e280c70f1443b915d034e1c0c4c6403187120ddc1248007151a173c1bf85d300620fac1f885f713c2018c318840d045601a4016823f1a4d00c61c483770492001c5468385012a019c046820300620edc0ca84010bf601a411f82371bb501a60b9816d132100c604a85cf070a05bc1bf838902e217b4115872d01ae0eac01881e1142a277c5638b8f164601a4474403182e605bc0b889811346256c4a989a512f601a4192857300621424171912883c305b40b78171012627d45278a5913a629fc170825c832b0e4c2f28407076d02362fb85e900c60eda033c007151a0e4c0338993081a023204ac17302da26845c6809314f902362e785c90fca138c36c406786fe0e244b6899314e617dc031822b0059018e203894e80570154015805b151900ae1c4837f00561c0c112402b82e2173c2e0816d134e0e241bb80bf049201541c9817302de00ac69e8d1500c61004207800d229203c467880a312c2262403489b680c70e4c05f817302da00b4204800d229203c46788095014625cc4dd402b82e2173c2e0816d134e0e241bb80bf049201541c9802b13d60034204840f00c635340608d3480c700b469080c11a2100b60b9816d02de019c4b7802d164e018c50c402d8126025c54d402b87120ddc05f8249004603c40b9808d1a1a3394015821d1311)) (q (ReplayFast.packedGroup 6 0x1d563aa87f49277075449d9210943f009c16486d8943b18cc2084a1990fe43849564a15885605c2509c1cb126d236628b83211ab60a02384c2850e161c242fd81428f431a7c45a46d985020de60df828486b303a406a80d9000612b41bc41c18e161c1c1ac87a0837f06fc0e088d90db128362f485b2940f0a6c18841e18bd600740f04475828e11d2500c427043e44241d04129895a04a406c49f5899e05c24f8c695269a104a4f2c01f0be20a7c0f0828093bf17b42d945cf8eaa173a4eec7a30eb9276e2ec86d493a7175c22b8b1e92370f3448d9278939f04144f849bb853e00aa4dbc50f096126d68a6843100b6176c20a49b389ca4af216fc01f183a04144b882df0b92225c8eb419580b606524d7c17f135b0a1c0ae49a985b6269e2468d42934b108c5ef49a3889e103a4d0c2a302b9267e1518280808317d4020499d88620b6a4ccc2a3132b0a0c14082f7055e297a4c9c29f02b926462ce855c931b0d4c1ae81309017113c405498994261c92469c45711a5261e1e69328832f00ec12581ef032d26164c090950d36424a4c0c69f0d3a427a4bfcca3078925ee34c89c692f30aec50f45bb8b9616ea4b9c15322c525c64eb8025023a17fc1658a01050a1b640e0451b8a361ca216ec5eb05ba46ba32fc0070cbd25be02d828c83c30d4c0cd819905ce0782348c5170d2125b634a809084930dc41be82488e6f17ec39b496b884e08743224969889e0f024b3c39313b5258625984b10a7613bc0b841258bda1b5c1c8801f01b60a0c14080dd0662162409289d882474ad422b812292bf109c3d7495d8d2a1c448af47ef88a2107c1fd47d184f64c02324c01d136916463c9862f06de1fbc3458df088db0f545ca91c880670f548e480a30c9200ca212c0791a3505a61e68823103645d43e8886911520f041e18035182a184c2368591084a05a24adc4f70f19220e157888292b3008c943495380460044082895292ab109c62f495380a6013424883e8810f153c8c64037806e021a4a7c427043e19624a1c4b50962147c25b911a927b249c2eb493b948a184a420c869108124de912817e925f147c88c4927a2ea21a41e1891b89ca0a9c1cf49199712083c28f92c9106d23a610b922e9197107436e48b1883a1dba44fc44d083a2702445c44d13d92226213821f245120062ed80a7a2ea21a41e080a70739029645b86dd21c20292000c0011001217611f90da90ab205c3b3910124da1d8a3ddc5510f7612d2428c5d722ea4b8c85146bba69a1aea422c4d725cd2106880869281af346c06b48398bae0f546ee47bb8bb6154402e87ba905b0f3456586f8900b144c06b4801828e24ea16fc1050046176416f92448d93176c13d86c886cf000400383670862111420b83c10bb64b3a3f4c4b10a76060a3f2c5c50aad1f3625a87bb86f212ca3dbc12d1102263a3cfd0e1215e0f1461181a88f1f09d4173803a8e6f1e4c31786708e6b0d4c1404733861e1d941af82848e5b01640b0424f86e20df4127472b86a6078233ac89f146217021c6c38d263109de13b867487bf0f7c64947178432087476847038afe12240b844e9865e13a22e0c47f0b811b9e3ba878f12311b8e4938f3c8db30cac1aa803a871317e401382c90bce082c1c485e483e71a7c0f9440f8d3e103a16fc8d905920a6c16f80f28d4f087485386538e76083a325c1d50fd248420cac6310862065231bc44d04724582305c69d13724ca2302c1a9216208321bbc4d506ed174e24181708ba31a5486d45cf895a1b5a27dc5a909f517262d489f0856b086415a436b86d6246a2e0c263016116ce00f857389ae101a19cc553242e03bc6bd40778006041406a807706722792096c98f09ee2ed409684b48ad703a42c14559896e1394502450988a225e41ff44ed8d361e0c1818239107103d608280f483cf078c0f3803a891f18bc399447389020f6c1db446589aa101a21dc8450d3e2002216c50d09f5103e29690a2837b08dc0de440d8d320b02203c385096106968ad81a48803120c247836e87d714142a08170875b0734465402b80561cda1c6c02b08e50e260158850870b00ac497438180561eea1bfc02b14510de6015863686ef00ac49e4325805616ca171c02b139d0b86015893685bf00ac50642dd80562012146c02b0ba10976015842c849700ac4164233805622c2112c02b06f1082e015885483c300ac38b41958056119201cc02b007106160158380830700ac1254179805608ca0b9c02b041505c60158182807700ac01d416fa36a0a0a0b6d21706260abc6ec8764825f13ac88f40fb859a03ea087c6c50501040e003804e81e314b41fe40c78d2e194a05fc013025d02ae26c82a30dad026600880d6812b1edc43e4093906e233c10786450e72175a046c2f701150216086806a80fb09040db406988360b6a032c1c90f9a069a02ac1c902fd011e1c981b4805b444c0d4402b8056011c0b68171005a000c003808d01e500b605f802d00aa0214015804705ee01a4325806480d3015401580bf005a011c17b801700cb345468e807d1a1900b638180850056011c17b838502da05bc1c48377005a01946728d39017e085c12481fb1a7a083c0e4882f158229345038abd221e163c08d856b046a02ac0bc406587121c0c01680bf06ee09240498055010a00ac02382f700ca01f46d4406582e6) (q (ReplayFast.packedGroup 6 0x10de00d84cf086d231e10c8a448c230204463861096530bbc9484b27a5fe209c9604a1587ba05c22e9c42f099e29c42e983b6885f10bc50a45a58b3a169420847e78fce0502592c41b03e528662f885b2937f05c40c289be925f005420340d9820a03623f0c5d509ee12dc49784b48d272864263458f910a1a4a1a1c5d708ae4c4218cc2370c0a4a8452f87e10632208c1a1910107fe163c95140d1a2ba0342192c05d0aa20c92590c42716411a1e213868707392c8e04091810c212a562a38a9488f711ec1ce4b21a2ca4c72308c1cd0c212c76106821d04323b92115d1eb045609c43394b19846e020258ac6750c852c461e680a68d8f086420e865916220a1c46882830f7e487a1adc35b0d8e226a588c41d0c892c261d0922b10ca0a1c86c921f05052466583828705060bdc48c4b07830248ac40b84b7220249b425947e9889e3c5a364c5db0d920a121afc5db061e0a14141835f0d931b248da479189d623b2303c6951309117e2ed879108be181c3f484b28c0f181c28a8170960b147c45c4aa995762aa257fc3cd0c1527de4fb870680cf019c93c4a4d949a2eca57ec3c712b102660828098949f22d4021910f22ba293a031c1cb00c52bee5078af99716499222cc4bd08b12bd60ea83d50f4a4992575c1050b052ba62ed8ae786221d72176c1c315ad048634b88b480a70414011846500a609cc0fe837305da048406a4ae5855e492a571c01105464cda447c95908ca0af444749ff896e490a369c4b30bce0a0c3aa86d29057072c5618a570ec321dc48d42bb827e0aea134c0070006014c026826910550dc6875841d22110cde10c8bb32162083a184c2850ec61d84317882885cb0dc41be830905ca1d8431787a2862327fc19b8310826f123c30f830913fd04961518124819f000c1898d7b0aaa033c09b4ab185362ac2570c457199621ea56fc69b15712b7622788d695b34ae404184e50a3e1ea256bc24512a5251600380030bba0a7c06d8283128a0352569c2390c0903be14280ef05052b3e0a989ce9593085c48b4ac79a1e035204dc00f156d021610b80a323f608dc40988170fba1f64042809a9587457440c8a4e923b005c48e4ac1804e0b2455f46ff850e4912369c4b105021b4c17586ff0c490b562ee85d902ba0b3416a469390d61a4a3e8c01b086a0ed2219c28708661f4255fc5d90db12af62898a7c95770b9c17682808003000447e4ab9a2824a82483c059120d2ade1c99230956b3c5402c8ec49567114411f9160955f08743f94aad8bb64bfa135c5ed0bd209ac2e5893885ab1e4c8cb83af05aa1c1a15dc31105020aec01d42e5850a1d8c141833705ca00ea555ca0700760a5415e8280955307dc01d4aa7860625da552c6330c312a8e22e817085a70b4c04e4437886e0ed254fca9f1fd12a8646a8654953f17bc82d4a37843228da54dc241138d2a5e86c887a891718a4245862284672a5c1198f38952f08dc11f9026952b14ec0b846d18da21b5c28b8d5a952707341eb89d48f5b09043d642b787aa073445682b680ff1a2403f42e38a2a0b8a2bcc5790ff21572133c5a508c107ee76482171e5906ae13381ab03f50b461688aa28e5700742f5829f19821fb4140872b03352a4600f92ee941f07540bf42d58d8627da080c2d5020124e61c88938926b0b1450744dd89ba24d2534ca69050126ee34a90b293070f3436641098b9604222c8c5fb0b21000602c800092af0b2c4c1436b86520daa2a5c01d13750496270812487d7152c1f54351861a255a0afc35102bd2a362a8918c9483005c52049818d322602239c5e908e503d601180f491430e4c4504a1185462842495c01b12550596009816486b7179c1ad472b85ce1caa3aac3310ea91c0e28a87028e271a6c3894a8b8d2a22d2543c7210bce1b3c19b835a950b010c3df92b494d312c44408c4881f3009c16480f891230e4444846f385020334079404f87260034027805b1a85095e10c8817106e05f40c0820f041a0b6412b828b0682214a290c41d04324464875852110ca21ac86c88b31032083c106864502fa06041a08257063a1dd416c86f2900b086453440b98172013a2ccc4850cf1057e2cc815e890f121c931423384723d3a05dc50d100902e60b88513017602e41398232950712f45024a81839215d610b8a3c86d70e9c2ba836a904f169c4134a7f8ec616843af403986aa00e253ec5790b3a05c2373c56d0dcd29b622b8a6c94ef37742ad4a75910a1efc43e910f25010de61668bb509ee050c539411d823a0b2c2ff837894e70a0425a84b10e121c342fb832082931e4c513413182920c1c098413f852e0a7401d412983220a8c14080e901b30a8c141819109b21f1406c813f025215f46074a718c66153c2084a69843a3b0a4bbc87b047e25dc4184a63847e234a52ec213017d02961e680a494b700ec12581ed03252966156913083af18240eb4a5790d6206443190af149f069c526d32702fd291e1e688da948b08dc87b92689483051c8e54a3da5ca42c48a1497f92fe2d12034c3c700d128ee3a086568d9b0f044e490e10d991196082810287f3000c0f1c5ed08c9042601283e107f2042405d81e3250528de11f92b52612476a512c7d5222201bc1d0813b147502c651280b08207000c0814a319fb20f347ef4a299e52072472c477d800e03e22c2c5850ef9) (ReplayFast.packedGroup 6 0x2a72105c067037f17e450f410f85020a1c142806709ca043c7d88afb1cde00941058abf037e17f408e8fb1079a3ebc7db882709a612dc1a786cb073e1d74434855b1f71134e259880d0b3a15ec8e0410f9f5e0a1403384e50bf207ac2f38e6f079e043c7db87210abd043e7d78395248629dc25b8fb90eb612ca033c4d3021e3ec47c984e51f5e019c2db456386ee0fe400640679f5e158c7c185cd071a3ed40338c4d1f4223cc2f888ab080e00ac25b82870825173600980211cde3e841eb8bc68ac73ebc0e588c11766130c7d0882107aa23e47378c4d002a078c7da44d39f5e134c2db455f872a158c2f244d3821e3ec47d78f93055e157c98c8fb509ca0a042698fa10be2008420384b7050e27c22afcfaf0b6e13940878fb1055e3ebc7c9828109a63e847c181cb0abe3ed43888af509ea39bc1ca8015229208b426b918d22da273c666894d0e59157e7d78281050e17b426a8407002a05fc57c8e6e89a70a1c93c886d221e44f414f8f82821f043c7d08207941a3eba087c72b021d05de87090af0786265c0d3410f9f5e16dc7c18f93021e3ed434a84e51f5e18a43b88e6f040e3ecc36284b709a6157c143828105060d4c05b8fb90b9a1da445b88b5149e1e7c464817725891b167d784b30b3a0044362855d0afa45b2362cfaf09664b6429e835f016f13c44df8aab020a02da314c4e51f5e0abc14082870c5239bc1428395025606d2314d1f317160152087c10f0bea18a47c18fb309ca1b1498c462989ca3ecc31486c5855e081e1038f188c533ecc1408285050e0bdc10c823922a5043e0878f8309ca0a841c68887004200647378fa11dae47cc436911112bd043e7d7810f0b6f13dc7db4563845a0a14193c7070eae289a087cfaf021e0a5e5068fa0821f13947d78395064e12dc92183c7021e1a6c7dc86211f66086414b82af15a50a5e2f38281045a0a143628297061e188c31482750075043e2f38a4f0ac6070c157810f0c510c9e7d784f509ca2c0473785e709660c9c2db8fb90d3629dc1e385628b6f12cc27885e7072a17943ad8751030a0a141418a21058a03a414e80b70075158e45d8a4f11f2070c45286f4864f147c7d783951afa360415782b105660a04142828705ee1d6c7dc855d0d3629dc3a58563116a22ec52783c907961e142db910f121e07145e48181064e1d22580c771142b0abc4cf49bb8bb216ca47dc8fb18b51f2e26a8fb4854b0a943e54975a55a1134644492f8d3222dc87091f709ca0b344978c1d1cd124be34c88b721c20f541e088d3889e3c4a43ac4eb137509ce7c28875078e0f5473481b5020a008c4ac846507de09cc55548758d32180c445860b1f123e343b5c2d5075d1a1e2eb886910e915664ba8f83142a1a1c7c485591f0a1a7c34e892f1f1d1a1e35087a70ed60f3446980610d0d234e35087a7142a0c84734876b12ea3e0c1e685dd1da2247c0078b011e263dfc12088d2942b1a843d3876b142a2c8e21386dc942b1dac4ba8f830d421e9c1e685db123e258605385d68997132c5a045598ab2153c7c7853b0a8e1a843d3876b079a2854768850502e2132c4b084b11f1a29f62728a76942b1be4434855b0f6e3e322acc6a10f4e1dac25a8559096525d635087a70ed61c74789492f9f1a179c16a44d18a7a134238ec3cd11611a1e33e87170d0d13ce2228b22886b0f8450a43858e2e49fa039cb511f02074400a84e51f1e01cc27784f3125e1c74259933d22ea0f0c1e38a4914fa10d4217857880e73e041c28f8f1f1a1a6c7c38f8109ca17b438e89750e2201cc99389ba96a31394259851f0a9e3e0c3d48f1292e325c47bf83211cd20e541d78f8916a2139427784f316a612cc25b8b5716ba3e0c2e98b5496bb1394956887110ee43648ae8b5ba24a3c4a5abc01516ab28147c04b538a3e153c8918f8296a30e541d78b4f86f212d24b8c32112e239a2384c96f1e2622c47c1432186423e1434c8f8b134216fa190c5bf09ee16fc30184b50962057416683210e11248e2fd87930d5e145c2c448d9889a08e45a545bf9f1a1a747c283950db6161c34d8f8f0c060f542df886d2222232446c89230ed63e041fc84d506ee0034146880d00363e0c3b390a71da1248e117839d096e0e8c20e8f8291b312c495c84b7045e3e022dfc3d500521a747c286db0b0e180c93284e50dda1b7c25892b90b7e23641f68c011efd1b8643b915d10da22a40e68c5b0dc2184a2c3cf8d0d2a3e2a292c4e502a62bb224ec5fd1f9e433c86c887b1e4506fe0df8280873712741e18499094614941cd449d90da21c48888bbf073612741fe4561834e0f342b040798b0e01e40a847358e6a0a0a0aac15508ae113c83d480f842e2b4a0afc923101e057a5a6d15b034d12b625680d696970f548bb80808db30b2c2ff80270db12d2610b8a448f5712f435d470590be266a2c4c7050f561c3219ec33d0b112d0e7498eab03963a0a5a0c9610a8e12ca551c6310822116c5514183803e060a047c01b011d060e95e84d703060ed222fc3b50776120c22f4b3f87b60eca59ec23f04723cea4dbc64704721b8a28ac515136d2cee29d92be8b4b133c54a81710b4a12d22cfc1710a22167a308c67d0c212ce67b487691ec912be26b84ae87d312241f449f58a1a27d259ac21d04323b9a597c01b156d2cb600c8ab6965717b4406857b0105)))) (q (q (ReplayFast.packedGroup 6 0x1dc655c8f128eab0e542ac91951f12107433e87ad1e250e0603383810eaa183c7d547558e5e019c35e8d991b3a3e343aa8fd3097a43ac43482568eab36746cc872f0d42127e20e85210942127a2cbc3c70e090e0624582af0e5e019c1c08d991b3a3e347d58fc1072a165c7ce86210eaa3f3a1c0c48b055e019c1c08f911f460e547c0809104321a543028fa9047218847d3438180ce1dc47ca83810d8a3e6a1c0c3951efe18847cc844d07011dc624582af00ce1dc43cf87b51f7e107434a933b009621a40e181c9073a2bf473847b580ce122c15781e90ee11e7e30182af0bce1e7c20e8d891b0a1cbc10c8a2d249618140e381c5046a1b1c3b387b5096e1b5c143808b063a214a3dac219083a1fac91587b3088e0c8c42c479f8bce107410c86c7160e2c243b388068f0b06a4568881f0dd2306a3b8cf85072a1dc42c392f68ee318847c4844d0d4a08e4866887e8eab086456941e9883a07a23a4c2f710051cb63078f948e0b070c4ac46ff8d3a3e047c384eb15391bd620e86d18396295c60a46cb843228b2362c841267518a610c808d85020a14143808c8917019c4cf848b0c523eac7e986bf897a1a6429a46bd8c1e019a314c0670916183e34e80908917267c3978067091636646ce8f8d1f563f042cbcfd31082095a245c99f00ce122c4b68fa88917019c20e80910b0e1a5410c8fbf05020a1c583438194ea1a92161c1c9009507a610c891880d30f54305406780ce0fcc03440678d7a0b0c7c1806900ce3edc3148fb503d23ec438888750b2e0abc7378025157e00540338495020a30744e785c909f6225c2e5838083d33e0c31480671f6e0b0c03485f90bd2182c1e3801f2536324c26d802703d20b24394860f091518a60338fb70d3a0b0c27586291f62175c8ba926500f239ba328c04310324842161cfa10d7a194215dc2c305751af636c80688d73010c45a91a9103222a425b86bf02fd19de2ff89d08ca33edc3288fb500ce12f434e806909a614ac7378fb1059207aa328c6511f6d183e03485fd0c1d1946033869d0bae45d431489871f6118a61c480688b9b156c8ba857789d647ca0bdc2f7176901a60bd818f00d10cd6488876908364a5435e418f93ca3302034c069059a063c0bd8391002a45240fcc12b176901e62f68015072204140da84e1077645b406d833500f1063e7c1806902ba0a1c7378f93039205ec03381af1f6a1a640c7406982f607e403480150722452414f80771add07e67c98f8303f23ec40e5817b00d200547db839100ce452408285771f6a173414385a1078e223c14045a18b424ca22e6c17f221e2a2a2bbc4e10546036a03ac07508c907e6034817b07c63edc0fc8f9280d33edc03485768b6f13ac1ea92650b431ae491e40698b423ed4034817b053e1ffc6b7826d04060b9c65d406980ce13ac0bd85f10d3a0e4414f8d6f042616dc7d992d71f7229dc03489108b6f2bc47c945a182f600841c640318cee00c22cbc4eb15e915de7c18f931cde07240338fb70d3a165c7db8e6f1f062c5c0338f9303921a740c741af803e0e442f6899f0546200c27080db01ba0cbc670807913b105ee0bd89931f423e0c16681ae882707dc57e41af80ce26847da84bd0d321944140404d816a07dc026417b9f6e05ec7d08067035e3ed420989251f6213ac5414413835e3ed47db8fa11f26019c7c184131f62072c1e6886f104a48f2209cfa100ce06bc7da8fb71f2605ec22c83c703f307e415780670d3a25640e1804a83f3256414089cf03f207dc14d803b06ae0a120d7c17b035e3e0c1d6c013071906be7db8f93035e3ec40e58a1500ce1a7402541af9f6e05ec7d081af057b12dc57141af933e019c2759243078e0af400882a3020a256440180d503ee06ba0bdc3ad1f423e4c2098fb5059a39bc0bd8cbb1f0505ee16681c900ce0a04143817a882726841d6ce6f1f263edc7d084131f0643bc2bb8fb500ce12f41d68fb108263e0c34e88b7215e069c0e187ec8aef104c7c1855f803a0e32269c3cf08b1104e03383e58d3a0d260e488b7116a42bc8878345834e081e9938054821f17ac1b240679f5e019c103810f072a004c8a4854b1982307407a8105128a0d4c42f872c821f3ebc033820b00ce3ebc25a82071f6e0d147d883491f6a043c1f98f9286f317642a5410f9cde0f540878a64869317bc150931905061d5436843458e56081e7d780670416081a14bc4b509620a1453985a102861e4c4cd420b896a12c41bc82cd131e465c3824207840e019c7d784b1052e3edc1058fb51f5e019c25884b7037e3ec41e6839f10ce22f437f8412852f135c7d042079f063edc7c9820700ce3ebc25884b7068a3ec40e584d71f420a5c2b043459f063edc7c98207052e0d140e181f903ee24dc1438281050606bc0088134868b3edc10380671f5e256425884b50aee0f9428a81710b4603d214bc0671259082e7d780670321081e0338faf1cde072408781a7104621a42588207096e3ec447d83d51f4229943e5420780ce3ebc25884b7070e0a5a087c0671f5e0abc5344067821e019a0efcaf50f6a2bea087c2c905020a7c08741b983be00941a48039037106ee0dd80390689043e7d78281050e019c2728f83021e3e841038fb115f639bc0128abf0b65043e7c18281050e019c272810f1f6a082c7d88afb1cde009408e8fb70d2a) (q (ReplayFast.packedGroup 6 0xdc49158767050e242a0bbc41d0bce1c8410c8a2d06b63ef425b87930d5e43ac38384e510c60abc0bb425584321fc48a891fa840f015c2f3839506ca13643e28751113506867d380c3847211343f88831010323542b24057840e0e4402b8f9d01023e5c0618f9504aa3e7c0d08849036620640d78f9b003e0b0c420887485873e5c7ce8f9b0e223dfc73581ff03aa1d54507425580ae019c7ce872d0187015c040820700ce0ecc7ce8f971efe030c735801503c61ed2061c1d507aa25747cd8be90c963e62040c0571f3a081c03380811f2a030c7cf88490ab6451c40e40c38c1e3e72040c057040e3e7403380811f3e1a6c2f4801f1522135c1dd83c7083629dc88684e50a3e12ba040c20700ae3e747bf80672516024434a84211f3501ce2708cd680af01cc0618fd71f1a36746cc8207072206bc7e9869704aa3f2445b90af003e0ecc02b8e7910822eca02bc6970086206445b90af0102283c16191fb068e015a12ac067141a3f0412a880d1cf1095634b8d9d1b32072402182c324f620641a3817f02fa015e145828904aa015a1f2c3c70b51030e03980c3092a068434e8535040e0e4403383e5035e1adc2d081b30a5a22dc8ae88f50e8600543ff869d092a012c420c2af0a1f45244e78c1d0b52143c27d47ff838613ac57e8a768e8707fc73b87ff1ce613ac0e58743122916861c88e7b1faa3f2c00a81cb0b420f1c412d1490b53223c2d446b78d3a00a40e481ff0d6e3f542db8fca8eab2c4c14389888d6f06cc29682c310320abc3aa817e87cb030c34e853500e6081c03383e50d6e14b445d888d103b007c3d6480d964a1fea3d6c69d09d629dc95284aa8d6f39ec3fd841b00ce04bc792431f88361fea061c535040e01cc061831f07220ecc7e18fbb1f7e06cc0e5895d22ba0f1c00f81a707aa0abc73881b50b53273c60e85a900a50ece00f84d7231a12c427884f50aba17141c7857d076a45b41f8431f840e01cc29a80c30e7a1eb2061c5e9101a1a6c1d98a0d1f7e06cc45d88b5103222f44648769018639c41f181d10ff612dc20d86b70c7e1c3c33d8622818736246c281c924f60b0c8fd817f068e0ac412a831f01862f2a1d9c80d0d36019c1d9881d1ce21fec20d81b30f7e194e2eb91010ca60ff240ec69b06910ece2f484d501064ae42ce84e50aba0e3c1d983c714ed20362f485b31f851d6e1e3860a8e7f113446b473d89aa4ae40418b2b132114d60398f8f036645740c5c7bf16b501ce03985350316158c7e4471f91ca167e157808c8317019c307853500e6019c0c580910d2a3f1c2b1c1cb0a030864572808c831714d403982070722019c0c580150ac6167a0c5cbe90a0239cc73a867d089a08e40c545018c3217b40e4850109aa12cc25887511019167e7dd81cb0a0114d6039820700ce17a429a8a0d1f82167c7e98699116e175c8709101069239e400a92cb1e45167e5f48fcf0432450c417910f23f639e43fd841b145914d6103807300ce183c0338a0d0b3e39c43fd841b0a6a2fa43658fbc8b3f0724280853592da3efa280cbe91f7a08e497284d1a1621fc2225d1512285108626a85e90966134428f85490ea229d41fe86cf08362cfc2cf43d9896612c41a5c51f09ca448a039c20700ce3e341a583811f0e3e341cb80910b0e16fc26a8e6900e612c21a5cf8d00ce0d2c1c0c60f1f090d2e2f48f8d072246540488f890b0e08e426a81e30966006c3ad8717050a0abc302420780ce0e041a58fab1f5a3e047c88535040e3e940e587a10366443c8ae8a4c840f3eb42968fab0d3635d46bc86030f4222ec887888d040e235c275860b0896111c255850103e60f642108878840f1a6c103453586960e040338fa31f023eac7d6869b036622dc3df90e10a6a147c25a84e5078a0fdc329c2190ca601c229ac69b21ea3c5a283c2390d7a11341578b451706141a1a5c38100ce1cf41a584bb892a10ec3a08fd686970e0439e849500ce0d2c424849508762ea21a5c73f07021cf424a843b00ce0d2c1cc8fcb03960f342758459098628547ea434b80ce0d2c24a843b073322ec446852d09d6182c255839903e504d618a832f02690d2e0338495087613ac6d28da10c0622dc30590e111ea0f2c1e483c5255a112c29a84bd09763f541a588af0bce1c3c482817705621c7a3aac28704fa0bdc3a587438dca1bbc589881d16151d062968ba8840f081c161473f87021cf424a843b00ce27145d4473d80ce1d547e081e91f1902be11c844d0e8202bc39f87430cae25941ff40af889a08e431b82110e7a02ba3a0c23921b6428c3a0803e9043072c76d4807883a39823ffcbb31ce51eb67dd843b18111dc602187bf103222dc8578281224a0a1c89e8f1c8eab019c1c087ff0f5a1d5415781e91f1e1a6c3b846bd84721af23ffc0670ffe1eb63d68f7e8fff019c4cf87eb116e010c85787bf0ffe1d563aa8f848fff44940f48f128fdb3efc20e821912211fae34a869b1fa91d5621d8fc3083a08645d480710e7648ba35ec1a9089a308440f448b850a436486243818d7a3e441c0848b1f021d547d246bd8702122c35e8f8d1f3a3f243aac2af0432239235ec6bd0ea91e7e411917510d2246a3aac06709160e043cf87548f97107c97a47b592da3e6a3cfc0670f3e1eb60f48f948f3f0abc10c81e911ca3eea3aac2af1efe3e147c387550b0e) (ReplayFast.packedGroup 6 0x19c01f8f871f1a02442c385bf1cd2161401f8f8700ce3e340488f81079a10743848ed104521c5c21e882d168e1bb436f8515166e356c5ac433181561f1440183310fe90d2e3e2834b03210e0627280f4815f45d48809304807f015c2fa85f70bf2019c25d8507070200fc7ce8f991f2a1cfc7cf403f8bea17dc05785f7087617d401f8fd11f7a14b400f86551f9a109499d43818a0e019c02b85f50bee17e43aa806700ae17dc2fa8507070212ec2938fcf1f8211342c68fd30d320d245ef831f1cf1149e03380570bea141c293860f1f79149e033844d04721bac01f438187023e32057cfd7015e3f3a283c057137612ea01fc239089a13fc2eb803f22ea1bbc95644bb80ce015c2fa85f70bf21cb4283843b0f0a175c8ba87550c7612ec1cc85271fa1141e2fc85f70bea1af40f48f911f563e9c2838fac8d7b3dfc7c78f8d12c63e2435e823912ea0abc2728a688e5b015c39687348f0b3eac7d387531f451cd639780670bea17dc2fc87350eab1d547cc47358bea17dc39a8fcf1e463f040688877110a010c95684a30f151cd62fa85f90e6a3ef43c28f1e8e6b11343d0869d1e3626dc39a47a18bae010c8ba852701a23c6a3c2c69d0e851d5e38289c28eab3e747ca87538d3a4ada375c6eb0f091cd618c86eb8dda1bac4ba472d80ce015c39a85f50bf23e447d3872d1e2d1cd60f487348ea33c8c34a8f208e87034402147358bea17e47bf8f891e261cb6068848b10ee4aca394c21715e11c6640782170b3d1b5e7e786951f991b4e227858c85df1ca492082ef050116362f684e1040233841e387188a6f135c258834b231912262268536884b451c3d640798bda007c10084e1112201e41dd848907e2170c083842514550dce57c91c8840b009418a837306ea0d54102858c8d6f010c3df88b711aa08fc43d87c708a228ea329c53d11c5030e15184d90da5015e50f80670186015c7cf86b721fa103a063c20f106a031a193c44d081d0b0e22685d7214645d495940578186015c16186b71efe086419386530c310b0e35b80c30586015c7c889a11f361a1e34c86868d6f030c02b820b1f290dc61e6832b8782272443884b7177e4a9c25942c38186015c7bf83711f2a0b0c7c88219035e0c9e7cd8699008605ee3df817b041d0b0e7ca8f9700ce0b0c35f8f9a858714d40334177872217b48cd40c3864e030c0bb805700ce0b0c35b815d176a11bc1958a268d6f1adc16a861b0ac63f1c7e286bb889a1a6411c85368c37186c7c346b7872217945da875708dd19562f684e10546200c39a89510dad194e2f684e105461d4c401461b9f1219f411c844d0caa329429b88dd0c0b128c5ec458586ee0fe41c890ca864f030c02b832706e2142e2b18fba83630bdc0d844bf924612c2245c44f06af11e41ff432784163e1213fd2db11d901ce03984e1150e161444d40c3818605dc02b806704fe0b0c1938067084222ec487815d176a0b3419582f7062a0d241ab89cf1cee39ec29680c688431a7c34c8fd4864f12547c789c50e5a3e2a161c1af02ed09fe13f81af140e17a41c883af0bca05745da82cd050e0bdc3ab83270e1a1c3c27282c30d323f345708f2085870d2425f86bb21b612dc11c81d11ce909fe2f48391075e3e240d78f8b0d32122c45b40c380ae05dc13f80c300ce06bc1058fc30c0a22d4021910f0f7e0b0a1fdc1c105090b0e10c865323f6106c3fd8e7084ff17a42d98f84818717a41c88067075e09fc50680c31f7909fe2f48391075e3e2411c848b089a20c443f8c1707f6450c768841b04fe006c1db861b11b905de21081770586015c2858f811f5a3e940e587a1221e26ba285c05708420b0c0bb80670d6e1d0c285852d0d3e2ed423782f70f021d2a285cfcb1faa12f40ae82870a151d0e0338f87125e3e2a35bc9a100ad10860bb82c3092a015c35b89cb1f5a10847d4872d976a0bdc45c46b782ee0b0c35b80568d9714b41de46b780ce1adc36586d18d3e1d02365c6bf1fa91ade39086af02ba2ed416686b6877b175c434914710de428c1de92ea8d6f0a740a4c1490e0d0b0e161805704163e8a161c06705860dc47c286f51f750b0e033817700ae0dc47c28fc304320b0c3f646b38392295c3d746af976a0b340e0463b9f8602bc7de46059f861a5c7df442190060a8c4cf890b058e25420bbc05702ee10842d0c2190b170b34046456589420e7a29ac219058512fe10c8af11f99122e11c844d010110867c080670d7e26847c5417780ae019c0bb83711f463e147dd81cb040e3ef420e842088df057416689f7135510861e68c151382218c22288ad26660dba1b8c20b00ad0d6e1188736841713dc1054257883a1b443658fc4840f113411c863b2659068610c871a831708e422683c1191a21c4157848a82ef1cbc033817703163e8c7c28d851b123efc20e825710d24404875839d0d4a0ff425f84c108de162c8c4418b82ee015c033818b040e06821a3c44d0d650a5e20e87e0840f019c2ed81e90432019c18882071f4e1e4c09b875f0a3e0bdc107883722021fa41ff42078472450c3028831055e43848ea829683430e548ca81e90341062e7c08207068e3e243c9841d15d2147c0c583fc868f1074263818b90fe2214857818a840f10741ca91951f1208e422684c7010221fa0bbc05700ce081c7d181771f090b0e20e835b096e))) (q (ReplayFast.packedGroup 6 0x6ac1a646ab9c963ac475782170cad18ee50386330c76153c14688810f1a0e8c4718733000e05443d184210ec918ee7258eb11d5a3abc10b8a548c370e4c31082690a5313641d1426987a63ab20fdc0c104d207ec4ad83e587ca3d842948f6305aa22821f2c2370c763c1410b83d083f709a4060819d07260f940ce810b0c363d840fd88e50cab0044420461b8c3618ee59a8a508c37067478282170022167e50381050a1e160c1578287161a4a821f2c78d051a0e8c2728003096e0f94921426984d20e4c0fcc1b5059a07e22b8c23707a10f9e2cf8a6087a305745da828705ee454a172c80f0aea0abc0e18393036a30744e783e709f509a606086330726042c13485710a9e1e3414683a30e6614340018007096e0f4496c862115d20bbc188879705ca2aa431d45718c363b22134c6330b7e09a21e8c7330f461d742c080b684d303041cb86330726042c32a880910960f4459a8667140e004401181b5020a0fbc2c18aab050e07dc0c0895904d2204c1e385710699199e848908f0caf1a5493f4655846e042c2fa8011140e0f4c7838217020a160c143818124fa20521e9c23708ae091c068828710ee237c02183d3078a195c3748f0a8a3b153c319851d096918ee02883c70e0627242228a708c3700445038023020a0fbc2c18aab050e07dc57e88888c0b0c4439989dc8b7f153c3c6851d91c61ccc05b449380220eda028c49300a109e613c803a87cf0f9c2e58003000e013c028851d0927124c31643b7940e0a8c5754173802e2ada070c01b0862032c07085e902e60eda2b5c69d00850ee62ec83b9003610c4065817301c1142e0ce8f051ec2085c5a48a6103922d0c157850a8a5307ec38d4523903622a446d450b82560a12234c1c91479112e3c684f50bea17dc2a78633164d10ee21d854f096a12cc28686330f9a000c2ec85d30f2e282a21dc54f096618cc1c7858114e2199c3ae43e98006238c2d483e9154510963d187651a1e1086379827b06b10f4659a8af107a20a1c4ca8f651e963b2435686ab14010f4e10b83d1889606021d5c42716110da6503856a841308dc188876305ee0824418882f215e443c99592a0864f13449a242738396231a12bc3ab099e2a8a103c21714a105fe0e583d515f64c9c26141118342062c02b8067022205fc1938f9f0bfe10ec95b8fd682ff044403381a1007e10940bf820703960c9c7d68239227e1954210417f864e3f2a088c0670342062c01f80571f0a3eec7e1844d02223e542ff8fc108761e0c23441119f763f0c323819d0c02072c36d844d1b1236140ae828702fe204c40b90e122024ab41e083ff07a20f4c2918529022106860c5803f00ae019c13981a106d21a7428582570ac316fc7e785fd1f39095e34c85610bf63f344cf86fd04ae28447d345618d321a747e48fd3039606bc4cf8fab055e230424c85608a173e242fd8f8c86d33e14285863a834309cc0c5803f00ae019c0d08369089a1a7434c86051f3617fc7e946058d3a18140d789830c3518167cb85ff1f910da61398067007e062c0d084250d32113435e81cb04720da40d2860510451af67e3880321aa267a0d0cf8503423e54325c2c90c5106860d08fba8c773e542fe8fbc8c373e442ff8faa8a4f0f1c8d8449d9f2e17f47e2427380ce015c0c58273116e438424e85270b7f17fc2fd8f988a4f149c2fe8fbd1f9e1e4478f45279f3a3e543c88f14893b015c139849d0bfe2ed417b885d1e2912763238057007e18042938ad505ee1272293c06700ae062c01f86470c024adc56a82f710ba3c6a139c03f04e63024293443d802a2092139c03f03163e1402b85e100ce10947c485fb1f1a1bfc7c381af04e63e2a212c067007e062c7c286470c35062e105806700ae062c31d843d007e10942df85fd0c963f5c7e78697089a3f4c39e83711f55192e02b818b0c7610942df85fd00ce10f401f869b0fd63f4439e844d06e23eb22dfcf9d0d363e7a212c06700ae18ec2128f9d0bfa0b0c7e744258c7610f4212818b00ae176403388b5221e16fc2d98fad1f2217f47d3844d036e08c492285390e9d18ee02b85d90b66062c31d864b1f5a1a6c7d5464b887a109437a80668c7710f4604842583163e3c7c68067087a015c2ec84250d36234c128448b83861d3a21ec18b007e3e1c02b843d0bf617f47e58fc90d363e5c3b882af15723c7221ec03f03163f2c033820b1f8a3f2434d90cf190629ac78e42bb87aa222a0efc41f25e224ca0c5c20b031600fc02b85d900ce10f435e81df0576122c31d85fd0dae1d442268a3688db0864236448b93763e442fe8fa715aa0bdc42e8f168577072c24587511811077e2ec86bd0ac6077c37585fd05760e0c312864b09aa2b644ed86cf0e120a1c3b3821908461962325c34b1f4d077e2ec864b09aa4ae427281de8c970f547c885fd0c963e9a384cf1703c6005400d8e448917113c24582370a3e4b840d246eb9f22161473546bd8b663e9231dcf9d0d2a3e6a2dfc3cd0bae14ac8ba84b712d212c427292ab1e3e17f478a45278086034478e4507889a0dc225dc217083e2c2221ec06703d2062a212c5b31f01062e01f8f8700ae019c0c58f7f0bfe17f47c68f890122161c2df8e69113e16147c0418b80ce00fc7c380570bb210942fd8f890316236422683c7079a39a47c08015076e106c4b88bde884b) (q (ReplayFast.packedGroup 6 0x8dc4b383591cd900d60fd805b12ce00d472941518d320542075c0cf01d60f461a68f1313323e2c0cfc6990e85054625e895481d7033c0a880eb069a18cc760819f13c24a3c7708edd05cb13ac0fbc457163e095a0a8c0cf01d60d347608ed502a2067e1398eda82a308dc0a8821907a1054677084eb02a239140e491f321e226c20a8cee10926008c0828edf07de11642098aaa827307dc4ac40eb819e03aa027c023009d03ae09c834d092a0e4c0ce80eb042e054478e81cb0e36239400f81251e3e0abc790876b0a1e3c8c2db8e5282a3085c0ce820707a639cc00f8125140e2e840828fc70b52160c34c83c7050e2bc40c08fc510261dac87093291f9103ae09c834d092a18cc4f0928f01d63c7c2ba82e50392394a075c34d027218cc4f0928f042e0674126872f046e049450383d301d607443fd857f09b6323c0a8842f05de08a45998a0914fe2cc41b582f70d46067a1e9c217146503ae73a80eb1cf1013e00f83e3020a1fec215804e8273033c1a6821707ce04e42c58f22873f0bdc0cf41398d3a182c58783c70e0a470a075c4eb0705033e02e85550726033c90b8313001a03ac09c434d892a0a420dec45715c225cc0de432788ae090464686f7055e2b3a16ac3cf014d0a46018832705aa0a4402d80310c660e4c1a680c120063fac00d80cb088a08dc5a591491d050d3616a8291006203048018633079a016c1c980a710462c643358e8285ab00c419386330522038401882d501823faa16ac291018200c402d839305aa401496b825710020f3c1a2c9671d050b5611b845700aa45d431582d4864f0304796429180620a4419380c11e5a00c48018393068a40241a6876b20090d160188ee71fd60d1434a8125200d0d3611b845700aa2d2c8ba862b1d060f1404f84e502a603d213cc23904f213fa07dc15301f50d1610e927e852300c41c9832701823fac7968ee70bd208dc96b8291200a45d43158457078a027404f84e50146054c07a8e82864f00c40608f2d1dce08dc1488869166a257c5908a450b2e3a0a16ac6b10782027474183c70142020a148c837263909e64be90da84af208c41b9124806300c413c80c104ae25bc31982911e963d844b380cb1cba1114236429184aa09cc4b38eaa84f30304018805b0c660e4c070825712de3d2c12a81b51d39095611b825484af0304018896f00b600d410c83e712ce3972042c5950c25015641b88231c3900d631981c9079e029c40b8823068900c6018803500aa021476380c1010e3b22042c2170182021438f80871ec102160608217033a3d347a5932d0a9e0a343c683a304661394286817f07d2396202ac03104f20154060808483f708641f34085846e0c9c0438f0480ab09e401880350c66081c10b80c100aa17b438c8085069a0b54843408584ae1d1432b908a80ab09e40188207010a030402a8015042e0e4c085880903f61edc285914880ab021c02a41fb833a18041c9801503f6167a13cc237006200d413c8f01268a207c86c8b1c84f306741038217010a3a7c060905f0a9e0a343c683a3099a0fa4272838320d109a622b8a9a84af17b42a7835f15d21e341d187a30a1a095a0fdc1e30875020e23281b480cb10ac2bf81fa806300d431980c100ca09a4018928f13c2020c13c8ec8810718cc2a780830c0909e672e8a811ec500c61c98f4b1cb23b1c514854f0aea3d3c3108f51026e3d4c34a803084d300d4060806504d21fec0e8857f085609e40fd8ec884f31fec21581d10afe18cc4f0928f03f60b947b142698c6616fc7a54065818218cc13c823700ca17a494789e104d20a441acc1c909a226c2148c6332516392c2a780830746133c2254269810a0a441344065846e00d4319810b00ca392477f854f11020a343c683a3140e238c00381510de60d6414389cc80cb18cc10b80851d3a153c032438388ae332c8a14291851a1e341d184c9000613d42e94279818218cc13c80150ff6074494789e10afe10ac0fd8b3502160f4c1db866684f300d41c9829103f209e2095c2cd02550a4631985bf1dfd09e611b86030c660e4c10b871904f24b5c3108291069b153c10442918e8a41948698b1c84f3147483041fb8a9e020c3c689f50357169c50540fd843249fa01ac03503f6030407e81ab04f23d84764873107ca204c15b8f668357397472f8e430746072c1e68217096e0a4207ec1fb006a030407e81c904f202144d881691e0903f606080550a9e18cc3c683a309ca12dc5028e4d042e01963e2820880ab3aac1038e4a806b07ec060803500aa201403283cf04f2252c2138ec880cb1edc72e4055806a07ec060810b00aa072403282791eca3b247b38695161d01563198e5d1c86153c14688810f1a0e8c4718217048a26fc39987c5000e1bcc27284b705de2aac15792430d1a3174925403583f60304319810b00aa00d43db8e4b042e15c202ac633021606ac01ac1c9079e2b0c43b886b07820e7c1ce8445096e106c20a8a1d0006150450380d7199a03f406e8035050e1f3c409805484f31e341d184e5096e16aa032c3cf039206743198393109618842f38a57049a0e7c11484b7140e267c40182a3055e0d4c36a80650c2e185439180a104f106ae0fd80c10726042c30d863b25ae1aac2a7828d11021e341d188e306be2ba4003850d0f2e0bbc5518171080a2aac37984e70706) (ReplayFast.packedGroup 6 0x75e13081d689cf0fcc49a420b825a082a268c5ef0ab1131e36d8606801b0e5400642678906099a055c0c301550e960ba804c85bf0b2416f416782ce0e9225dc451097625f44bb44bb815a1e24535449f8d2a4072249cfef12ee3fca219c6992035068614184330509057e026802d0e5e3cb42278291034242e40af448f8a464b92239c69507c911b64318565116d11961e3843c88b314bc0d0444b8d3209aa21dc217083e48aa135c8b72146438425283c4818b113402a826b22ea106c062426b84d6131a212c11300dd108632989be815f11340578054816f131c6fc869310fe0f1c27290af016d104e99d91750d6110363ae88270ec51016512882e87cf12ec0ee83e6827b04f437343e5808620641f243e98d121cda1f3c93310fa221488783e58f7e2b221b7c5e925ad0d3631781768693198c5878e4286770f1c94e80da8657041423a40d38c8e115c1268253127d02de4ac888318390136069802d009a06846bd921706720a1c15780b7142600b402681a106263d647b0860f176a3dba18cc62f0f260cec0b0413f87222e82069c0d3005a01340d08d7b06260ce414380b7027e18bc947864f06323d2c10c841d0d8e21540c043198e5e183c7a98d631abe1afc24f413f805a01340d080b71af60a1c19c8319027e3d8a18cc02d009a06846bd8287062604fc5da860f1ee904fe11c813e84e713ac20641d98f221a744dc415f889e0c6209fd1550fe1034e016804d03420ce4016804d034202dc7ab8d7b242e0c4c14382af01a608640c08813221e42bc45a81a90d3a1a641188f5f1eba0b1c39b8689027d034e1578f5b047206a48ae8bb50ad63d7a05bc02d009a06846bd828722aa49aa026c02d033a013406980b7005209cc0ff815e82ff1c4457a415f8692057c085810d0392082c122872503b2135c25884e502fe3db41f28f6e83b300a47a683ed1ea23d4c1ea83e682bf0724014810b072e0f3c1f6832b02be2204529415f8e5e046408d8adb15de1d6457b815f03b10d267ac882b1e9226cc0bf4273816e034c026802d069a2834085810d06de3d441a4820b04e50dbe0e48ac30b1d0cae226832a869b02dc069804d005a042c0868f5d04160f947af430988020ed44308590816f0134086810b005a082c440865301a602dc1b78e5b1cca25b473140b78216082c0868881141a02dc72d8e651cc61b1472c42738d2a3d4a086c7c50322030c40182a30b9d034e016804d069a0954069830904e63a8a069c309072a042c1058ea901a63a943108ea70d2a03f2069c64704a6090422b810b1102067412681f7048e29bc272810d0962034c50d43e78e222bca1f2c69506910f464a1841d09ca447a1dbc62f070b1e4c2fd85990e6d0e0e0088824869b0134329810b11020d341b7c395033a03d41b7843d09ea10d21b7c011072a067407a81b5139e2b5c27285a9055e29e21acc6c905050d360858881016f194c011810507de02dc07a426ba2020152103c62f07220ebc0bb89390b7609aa03ac7fb07c601d2095c391176a04ac5d041618f2618bc247811f8ebe15ec3bf404d818200b40b08f57023e2ed41668a0713ae279c17b899f007601347b1862f0bf61e4c3d8928f0d123d2c39b836f0462111420e82b4809b43e438c81cb03923b247b0804d1cb9047e060802d02c23d5c0858f67023e3d8c103862f0bea4a3c7a58f67005a3d5c048841d0d2a3d942f386b32646397402683b6823f11340ce89b700aa091c88082a307fe3d9408f85d082c300b406081610613113c148c23704ae18ac880809f02360ffa104c5f711dd05860858209059a05744f38287046e27347508c1d139e13e40b04209a0ee03f434a899920e9020622b82410101081e2b18f60809b003c082802307de013455540eb833a07245a140358d3a1a647bc4031902e20dc564402d806a25bc01680350a9e00c425a84b3051a1394286805d1e2603ac7c084cf00ca2a8c7c48717070503ae01a854f096612dc25a84e5140a00c401a828d00ba3e1c2a784b509ca0e4c0fb8f890c4204dc2c38384805b00d4043803101d600b401a8f290a9e12d427281f71fde12cc28686330f9a001c08588811fda06743db8ff30f8a0fa43798ff11cfe0abc533402d821600d42a78031096a12cc146820709ca12dc5028f2f046e220400384b509661434272819d07d21bcc74282af079e00b2103c4b50966139425b8a05034b3cbc0fb900c81d700d408580eb072618842a784b50966220418883091a1e153c319828d000e12cc21084b481d700d42a786330e66042c440828d000e12cc25a87b70849011e02e8046806b00c401a8291019e3e12018c1a512de00c401a80cf043203aa0d2c0cf006a00c41a6863306b206940438f16834b153c3198237040e3b5425a84b3051a0194272850d000629c42d2844508e620840d242078a9e18cc10b8207096a12cc14684e50a1a000c1c18209099e019453885a5154611cc7e242098a9e18cc1c98fa51f4e188410443599db23c6c7d18217046e081c7dd89e1251e3f047de880f0706115c37780d110ad0d360678031006a1c5c075854f096612dc1f383ab1d8103ae1f38f1a806b033c01a40638546137201ac3d10c6603ac01a80e1069a0ee430c80cb088a259c03181c906b21a645ff435988da3f1a031ce531cee39cc34c8062806b03ac1a680351e2e))))) (q (q (q (ReplayFast.packedGroup 6 0x4fc02d8149843a3b8a09bc631026e05dc26a83a30a1104de7f186970d2a3f9c7f2854f026d03ee0d280fb02923fac7968631079a08dc1d88b21061505260a484d1053a3ca2268c1490e850a761e681cc829300b40a48f370d3622044c78f348293095c8ba88691236265401684d11fea1a5c34d83031fe23fcc52f829d0bf6228415786c302920a12268cf8f0d2e1a6c7c58f8d09a22282185c05b1dcd07361858a9c8187030c45040fb834a18c407d81cd09e63e14796802d0ab2402a279c02d219e010c86c80d11e263cdc2d7830309e6016c40244f38b0a3ccc58287cc839b03ec3a1802d0c623cdc72a83d5039a15d4090895d0bae010c4548f3522ea13ca2bac631056e173a279d15d0bf608be27983c081f70694016863101f608bc2c2849f0aea127c34b843d8f6e406a117c02d045e3a3479b8257064345d44d99264845f18c434b869b045e07341908303087a173e79981771e6910f68b390b1136103ee07d900a845f3a240bb8e8a834b18c42b581a51fd618c42b5805d045d0ec60538256845f0f3431880a704ae3cb20d2c02d0c6215ac80580fb0e863cb207dc6970d36401c0bb9008801b08bc00681a501f63fea13cc0c100cd03ee7fc83b104f23a0407d8f2a87633fe413c8e811e560c9e1c8843d078e0c9a13cc5cf1e5506960068279237209e400681a504d303047c441a584f208bc00683b10ba600b40d282691e6d06962e981a500b608e486d8af106061c5a2e9c02d0d321a7c0d7901c8ba30f544f644ad81823e3a1bbc0c11cd109e6117800d06ee00b4809869f04f240321bbc02d06ee406434f84ad1fde0f34867860b21b2405c5da82f722ce3cc2256c05d095a04fc74344ad805a406434f88cd2509117e34f874287f30fe41e6860b227e073474543f99cfe0adc7f9437786ee0ec6016824d04720fe401680fb07623cda07dc23908ae07dc068825709ca13ac43b862b1146027c07d8ff287f307fc1f6845f1cfe39541fc8e8c88bf0f5467f43f988ae1a7c12843b18d3e09e21bbc05d034b04fc11c81a51caa0f5430841a5847200b422b8b4b1d1a1a7c134400d845e00341bb81a51ff60ce480082790d3605a20d2c00d045e0ddc2a884b509ca12cc25b8a8d034a0ec40fb8fef0ba649e21d8ca051e510dde7fb9003200a3cb41bb8feb0ba6228a1bbcf2d08ae09045a58e8303fb017409f41b784722c82006c22f001a3fdc7fd8ff9036e3fa41e681fd1d0207341bac20b1ffe25740948ffc83fb082c06c8fff1ffa1a5413c41b79ff206dc74083d5039a082c0d78fff12ba3ff20dbcffb002a078c7fe82790d2a05a61058ffe81eb10c400d84d708be26d2006c22f001a3e14802802d2016400c796830308ae01548ba87fd0782182487c400d845e00b41ba80f5001a3cc47c4901911220fe480a823706060ec2006c02d036e0dd407a8b2f02d2005400684d7231a2cec2a38409086a29220b4c0f506ea00b444885d10006135c8c684b10812139427b84ad076a03a41e3828514ee0bdc0de8f3481eb00b444081fd1fde3cc48069019079a05a43db80f514fa405a0b4d00d1fde3a1c0e68169136107f601681b7005a0ddc0fe8ff51e6e0f3419341fd86ee07f47c08f290f6e115c181849283fb07f456b45d3a2ea095a1bbc02d03fe0fb41bb85d19e6e173c7464377805a1edc2b885d31d16395434d845704a239fa185c30b23510dd6016837506ee17447989019202a180634b87428ba300b42e881b7a0263cbc22b8241036e1edc80845d1805a008c0ff87b70ba239547468e890d2e09a22e8c57107aa07342e88af70d1e19f458d43758c020dd40118e8686eb180401680230c0907f601681c3157607f41ba837d062a0a1415781a7103622a452346059caa3a343db8457048206dc7454601805a00a40ff83ed0f6e15c42e9900d20263cbc808807d88ae01f22e9c3d5039a2bdc2e89019202e1a6c15bc2b7116d17462e185cf88ae09045a545c39e6e1e0c79a422f9fb63f8411780cf1fce170c7ee869f00ba3f7c2e78fd91e4e0d0c1ea813f1cf9173e12884571e4d170e7ef8551096a139433e86c11e4d16fe27b8b4e831b3f9c7f28509235212dc25884b309ca147c0c68712845f3dfc7f0822f0b76001c79384571fbe0a347f385bf06ee3f8c34b823f138d16fe7f3845714620f0443890d90af508be7938f7f045e1edc2ddc0c11fb908be7f084571fbe3f942df8fdd0b7639f41ea83c110da45d4888933b1fc606bc73e8fd904a208bc28484b7074516fe34e8c6e8b773f9422b809b1dc616ec7ec801503c63f8c11f8695138d16ee21389c08b5702848fa45a98f16114411f890310f5169620f92708b3f108c0f94513842e083a05cc5130b8602e209dc13b0131166633e8aae893f1a6c24f4595843216ba2c8c21d15e1161e0f691068a770c0c85f44ad8a7612b22b2c69b0ac915ee181887a89db29ec789811b09d915d63db901e8ae3224c501879c8ad7154402e87cc8acb1a54841440d8b021032026cf3b009a3caa2b1c303117115661818acc8a47148c7be86971ef1148e34a85228aab12ec809454181a206ca291c69b1ef5147628690530d364152286c6970d2a415a284cfe70d363f9225dc4bb047e139495885088a1700641c643998d3a0e62264c4c90ba503ae0ba80ea8663030c19844ff8d321eaa130c0591239) (q (ReplayFast.packedGroup 6 0x3120d7c44d07fe21fc857863712fa42aa084c99516061dec5dd40c5941a0032012c2e3089a01240628109035e04440128fdd047206260c4815f201500961648025023a041416f8c1d0b9210b20d7c1af1fba3cb42268391077e02a477341af9e5a08fc00a8025023a40242268ac122420524805809f0a4a25fa084c109064e008c15d87531fca06bc79a42bb859a2ed432782f706ce18dc0de852d1e6d04261938391004a22fc08e82c9021206864e784fb1839031617181a11d060aec7ee88d9200617a4062446f8d2e217215dce83089a1b64804858d200e1a5450f85f90576400a1edc6d908dd0686171804903420c9c3a983db176a193c17b83670c6e14b4252840b83ee3cda1b3cf2706ce3f9a1edc44d0b1a3f9435d901a86db01642d441a183420b8a1b3c52d156506860248327003e2b0436c8027089a0e4489088fd06ce3a2c79a81a11dd90d9e226873f1e6e3a340d08eee864f030408842e380920b8c7fb431fa33a0272171c04907063ff434c82e300923f6c3a18f2a85c71b647ff84eb04f21b647ff91211e564004170c457047e25fa0d7c0b7063e0c9a0d0c23f014602740a4c7df0fba21c443f92ca824b3a0439f8e8a810304843b4864080e7007c548836d07b62cec0b88a9509ea12ba024c1250db2049402481af07ea00342f485f7141a20240398f89200a405480c85310ac501ce09283f5001a27842f485f71012283402481af00e6016c205814919ae137c3bb4073824a01240d783f5001a17dc2f48809141a01cc44883f5001a17a42fb880904820fd400685f70bd222dc87080430f7e0204495914d06ce0f6c17182e113550206268823f01024c7477140739fba3e14803900b0d2e14ea024c049019e04945588a8d003e0fd400685e9000201cc3bc81a10482052480a90191dd2087402188bb0f7e22f410788f70669090634c869f203905260d0824d029219942684149845217dc1208699116e05240408fe6829308fc12088b70ed202040a48b32848308fc7f18eeb010220c498e41a1a00a3f74803900b166a28e2092c1a10bd216cc09281af091617e4404824104d2260426684ad019109068028f8504824022245c125034217a42d9849704d206bc2f485b3091600b4850448b89161332256c9b90995122e25684eb0916081406444cd9f1a407c80d81b10a6222e224bd0051fba3e14804802d0483402c1008f2c824b017444880270342000409280cf00ba17a42d98497130209047f08ee9043a49fc7984241824a26042d984cd04823f9c2c88eee84830904268cf27100a2bc2266c4cd1fc9000631a8000899b1644776449780ba40148059009009e00041208f2c83430fd40d0800c891716ec7bf41c18e420702120c457047e25fc5a284eb11ba3b9c315813f013a028c741420588ae09044bf420188ae2a9a0d0c3b1009208141008049035e0682165c60b202d0686237826908de122c24b84eb0d3a175c45d90cf059645d445e90d90c6649942658e551e66009404d81a1100a487a265c4570971125e79a901b08ae08fc4bd448b8d3e433c86c848b14da0322245cf8d0af63cd2237d00520123cb48038ac52676115c11f87df22ea0f14292809e8093017401388908003017400f83930862051c00080490716032c24885db2535119622b8a988597274c79b4205859617fc08e820505020a140038633154a255c3ac87950832292c233420585960474116820505090fe6118848a87632b042d9434d800e0a3207ac05b01e908068dc9002839b09a48024169804627aa061c05d0369003600680c31ff205a47fb81cd1fd20f343058fff0bf6080454e84e5176a0b344d582f7232e1e04800874b092e46a2100c6990d3e3ff48008803062609e20e6cff7039a08047ff834d0707049415184e111ce06ba1a6cff7039a22ec48783911ffa17ec3b581a5200108061c88fdb1ff20adc30584651d01073634e86990d3e3ffc7fe834d200105a67fc82011fd20f340e68169045f1a6c34a9001021a3ff2100c1691fb608042eb9175072a3fe415b8e8109ae12c42728465078508067fc81690d2a3ff42c292b91d0213941ea86e124c904de1ea822e818704dc061820114623f641c185d722ea182c1e18fe509ca17ec0ae82cd0e160a1c151870f09fe3f8a1c1c69f1fce033c850420184020e0c7f242018c62080445d890f07260ec21c1c6310402175c8ba8fdf072613ac3059265078e0e0c73e43b18bf605dc7f1876b034a3f9a100c69d0d323f940bb8fe2826f030c10083b11e5e04dc2eb86311e520f34053805d01910ec609b804322ba175c8ba820107260fe41d884eb0c160f1c2378fed23e60e0c742446f8c160f1c2eb917507260adc4c383831cfd0fe645089a10be50ec61c99011092a08dc950865507f10c86008850e84030c8400f8137092a0e4c1d884eb0c160f1c10086db117623e47978f33056e31344208e5487633cd42fd863102ee04dc45d890f005a3cdc0d285ce864304dc3a141b1a03e0c0c7c641a58ed22ed40d8846e826f00b434f8f370d3e00b434c8999203903ee318805b0a0a1f342658a94818703ec8018fdf1e5e1d0c01690130d2e1a6c80780c3202103ee07d8fdd026e28c47ec81a503990c2e54a84cd168106963db8fe50a121a540868fe2826f18c409b85d7219e43641908e7d010e15ac7bf8fe70b5e) (ReplayFast.packedGroup 6 0x9c02380550b7e22040618571016e04941268189031a036409780f2818716fc0a982c9139d02de4408f37013e0e04024409f85922bb414284e505bd01561ca80c2804f027c0138e81079e011c0778fdb04163ffc02a917523e6139409484b11ffa12dc05b40ef813e009c74083cf008e082c50f82c91ffe17e41428ff905ee08bc1ba83f921b5034e27289fe804f027c02385bf004e003412681530ae203bc0ae80d3031206340d88f35133203ca0c6c23911021e0c03e84ec83133dfc79382011fc905762df81530f760c942a884b509ca13d4278804904ba16c42228467090612141e286230c4e21cc43b870f038623e48ae846325ca3f920a9c02d0c66153c3c687331e4e13943d18149a5d22b82077c0470b7e009c07780d3029204bc11c821110621efc85790ab055e267c0d980f3887a11bc79a40d39fce3cdc80f8999093e034a077c551096a03bc27282f715c206da013ca1f004e0b249228325110203cc06683a30249052673e83cf031904be17b830303620a147bf869b0b8d04961649245050a08b414a84e7062903b62a8805b072a23f40a3813301da28ba08ec45712ed034e7468f37079e0d0a04fc0251fd2011c012809f0b7e3fcc34d86951fea04347f8409f804a011c2df8ff3013e3f640168ff500fa3ca204fc2c9050a0bdc42e8f28808f011c012809f024a401406986990d3a40544d0901681a73fbc0608f8901a6405c0ae864f0546047480c40d381823e240698fe11fde052480a83bd0732169428f901923a23ba2092c09f0046011c8028ffb0182054c7c440d38db2405c275869d059207ac8068a9d1fdd031e01680b9819e3dfa024c40b1fcd011e04f804700923e1405c8fdd0472031c7fb844d0311031e7ee8393020a06d424b865f1e5a13940fb40b98592011c09240b78d2a46a2024c047004a3fac04f804907ea02dc7ee82391e5a034c1df8ee708f21fba05bc6d922424024805869b0d6e3cb2024c047013e008c0a98ff6808f011c1fa8327004a027c02380b9089a0fd4011804904a60aec12680c7047202dc49f841f11fa3bb41728ec2818f0fd47938fe5047e034c09788fd083e3b8a024cf290576012205cc3f5064e0b2436c8023020a004460e89cf0b9213ec21688970b96198405c4047813e008c01280471fd2031c7ed81cd059a2ed417b81bd1e5507360638fdb1ffe13ac0fb8f2a818f0b2436c81eb1ffe2bfc7fc4047813e0e4c0fc8025013e073406080c7008e3e347bf84eb005a3e3c1028f12818f0b240f580471f0e0f3406341cd804603047c08153802227aa054c24f03cd027e012809f1fde401405482691d0e0d9c7f08153202e193c0ae901905461a7c08ec52d077a4052054c09f200a09a40128ffb019e406434f8fef1d0e0f3c0548fe1023a405c0a9c4d3202a05264cc8f30823b3fbc0ae82a3265e4052054c6d9059502860d6931b1a2d027e05083f5013e02a4088811d05920304092c99f07b504761fa8111023a0fd4088844d0d6203048ba80551fb904760608e828153027c05080a9023a3a0c72a8e7d089a26642258e88823b02a422683cf0d6237e4438841f0fbe43645df811d1dce0db4796411d889a1ac44388bbf07fe147c4369111079e37e420f886f0a5a04747f3901d13323cda08ecd7b23a2461a054c3f5004e047489080a91d06049474640a9889a0f3c358886d10e244445df8c8307fe02a48058f2d14d64022054c98310de14b480983892039027e05083f5004a3fac19380250142027c7ec8f291fd611344cc844b1fe101267ec804903ed027e01280a11e5208fc2268027023a448404f8ff48143028401280a9064e3fda054c0a902923a0c7968f85079e115c11f83c10dee21c408c8a96829302a41bb83cf01823c4c22b83c1018e21b47bf9111133221bc7c540a99e5202a40168fd90db22b5402482de818f1b643058f8c814300940508fe91fee3a041e78f2b08ae1b32050c025019e02840548153029200340e68e83018e3cb20e6c1cd02ba17dc14382a30d5e1c3c27f8e89018e3cca0e6c2b7018e3a3473e81cd1d15031e11f83cf018e1ac215bcf371e4e3cd411c82b6839b13ac102414980ba0e4c5d240a99fd63fd4794869f08ae08fc04f8bb505ee2172050c0cf039a02a40a482e301423a3473e845f1ca9028605080a885c7115c0dbce551e4e3b0c1e781b68293033c0e680a90db2052422b823f01423a3474582b789d625fa0e6cee51cfe3fd479480a308ae08fc04e809f0c561b6412b8fd882a7115c7968e551e6e0f3c34f860b23523cd425e815d05463cca0a4cf2d1caa3cdc2e68f34818f048c43882130fbe1ad452040a99d063b9c79683cf0146115c11f87f681430f3c35890e108d9027e024897f1fe501267f584eb1fe5009604f8049004a028400a81e3202a3fec10590170d2a4792050c09f004a0124743820b202e0ec47f089df141a40548068695056d027e012900500923fec04f81cd1e62113c1c883bf1dd202840548fe08143448436c82e2813f009413480251d0e01247fd83671fc2122c00d8f31089e08dc5a5900d0bd2052404e809f0142054c79880591332051c5208907202a4834099821305ee406428f80c6891700940248ffb06ce3f847748f31089e02a21b3d1210db23cc4171d01915ba405a16fc2f715c1031679a933b1e65009601285370762))) (q (ReplayFast.packedGroup 6 0xc0c7618f13014201640a38907077e0e2c2d187e482db200c064c313019103e625e911a818f0c4c0b7407ba63a460c4b5407380e6046c03d80c71fba00940b683f50da603e20b6c19f1fed031e03d80250236031c10d862f042a26847f2869d09d61e443d488730a3e14bc47c816d1efd086e063811b042a268c7f34215818e01ec012811b1fb6067e1c9815f8c62183400640e18a3e12aa063c99900f701cc08d807b01c2031c7ee802d01f311e415d40c780f6046c07c8fe3018e057c060864f1efd057e1398fe4818f3f6c06080c681f3038403d811b02be067c07c844f03b24a4c7f9419f889e067c34c821b06ae21dc25188ec833f00943178793089e00b40b790a3062611620afc07b005a067c7fe40e180f60384039811b1fba00b40af8ff681c30e44012807b0c5e046c070928f001a07643b58fe481c3046c03d821501c203e412740e1823601ec0168215004a081c07084e50d3223b410d8876842b0e44012836f001903860168025040e1394160407b80e6046c03d821501c2090402188bb117a086c0688fd91fce1da44d68440843703447f14215804a01ec2fd811b0722085410d83f50c624a24006421b8482010c8ae87bf043644947ed421b80861efc8ae844f081e44947f3421580e6046c070cfdd200e1804805407b80e6046c17f80e1064e010c3df821504363f947f9901b203e0d9c25e8955046e01ec48f421b82360bfc2eb914710d245d4012863109d612e4222821b04ee09847f14277a5d6147c47892ae84c3010c3df836d046e030498e891e8437046c17f85d722ea12e422280430f7e00947ec823724fe2c7493b90db04260bdc4b389071482098418b8276842b0bfc86788b307ea003430180250c62191c7ee8feb1b72401c805900907021da455c927f00b60d1415882b3042a086c222844910b2105420d863e86cf009431882ff1fe6406c25e895506ce259c776436d8726182c1e781b51d110d162098344863f1ac4051831e864f038417f811b00e60dc419385d7008645d44349101228e1efc15d84eb03b2182c25c8fdb1fd236d46d8900107960f2422a926925d62b7c10a821b255e159c94f42bb9fd6201c7fb40e18236009403983771fce3f747f18fe515ba0db47ed85e901c23b8c10e82ba86ff0dfc1ef817087032cd493f437785fe1d0a1b8d0091ffe268c80f4327864e3ff21b6c1d900190c9e8038add203901ce1b683f5064e046c039800c86db046c19387b7004a0dc41b68c0d015e00321b6c371015e0db21bad28f00190dc67ed8ad906e90d9e0238e8a864f009408d87b7072a0c9c31783670bea212c1ba8371008603447ec8fdb074625bc25b89551dc50dc61bb802d06e10dde7ff86951ff90dd6057883b06e33f9434a8fe286cf003422780af1fb20dc47ef4327864e17d41b383750c6215ac09782ff219e010c86c80d11fce3f647bf80490b5e39f410e89671dc50dd67ed836d9ffe15048004367889e02bc7ec850925250c9e006844f015e3f6428482511fbd02be22780ae861718c42b542ff893e407c34b901a85cb420434b908485c71a5441d42e18f7e1fc216fd0770d2a41d2169ceb30d2e3aba0fcc0a303f10b4627582e08597086432884a706e50aee27589110a4e29da15bc2190d2a2402117c793045e12ca155c86b0ec10a4602d863307d6105c20c845d04b909fe22b8a3684d721ac43b83cd09360f0a0d5c4cf0a9e1e340d584c884d30bfc42c41f9842e07e2127c44f04d508be30f858115590816282830b0f99046611f845715c20f1408c919e84031f6421241f988ae08fc16992b483ef115c35841eb8bbe0ee20f3c5db0b650736024893d079a397a0deceb9079e41aa0dbc44f1219038631880e08367087c213806c83630e849158865050e1f5c0088105174e01ba0c4c427031106be03e87e2831b006c0f14189847e16620b1c21915090576155856882a70df42c140d381a612ca097c3951095049632580248237192c08d411d8432191208dc025021317f450f40f98d3a10ca079c44d182d03be99d83bd10d209ac1fb92ae819b2a8445b40c5898e261434b90968187183c79a40b7a31a135c28f8a8f096102a650683b2813f1a5c0244047879e2582013c5f70c4d00960128047004e027c2df83391f123fbc80b8f31016e3fec227829106e202a47f040b7805a0e8c3c680b71fc212dc2728695140a405430e900c816f0e8c4b784b712aa3ba2057c0d106ae21dc13f409f804e3cc40128047013e4062054c1bf2019027e2df8fef202e1a6c14e900d037e1d0c7f040558aa202ca024c3cf1279009e01383f504a61134023802500920ce40c58881015e01541268f27047e29bc03ec11b02322aca02ac33911020fd41058a1f013e2bb42fc8f2909ca3cbc1e692ab22ea04a40624049804e0fd4129844d008e01f4126820b07b215c40248055047e12ec5de81091fc901267f3804925b606ba02acf3500aa3c9a03ec027089a011c012807d0152287c16485f9050a0bdc05b85071e5e155480840b79fea124c79440a989ee058c33b82d106c202a203ec3f504a6113410583d9143e0b2492285710bf20a1406683ed05ee03e42728ae11e5239542e183cf189d01562268239035e4b6c4bf4027808e009c02a8f2b00fa400419c8881013e3f6c1c081f680fb082c7ff811d00fa0bdc56a8fda80ab) (q (ReplayFast.packedGroup 6 0x7142a585ef01fa05d40e3829f1af60f3420e839b0e8e3efc10e912d022a11ea0e3c5eb0bde05d4844829f018235ec3d340eb810a152c2f79075053e35ec13c4085838a152c2f580fd0d321a54042899321161c747b3408581fa1a5434c81c50a9617ac2f7801d05be021414f8a071982275c4f381c30076064c1108ce7048e03ac83941c5800203f42a585ef053e265433441a7879a058437086ed23e5067e434910103bd02168388085079a123a042d07120e6021483b416d92de1e340b6828c830f061c93c41778c66282c2d38b2682db152c14f8545128905863cf8c5a828741fc12284f70166162425f8142828b136452c40cb8f32032a096c9d714b504ae0e18084823f115c18f40d181a23d2207eccc105ee03f208ec01d15d503f614f8281055e010c00e804b0386064c1098144810b0f342fd8793010a0abc8cb870709ca1c3c3d29278810b069c261881b09ca22a404240eb8e6e0edc37d40cb823e1d92054c7930c5e46d418c819a81030e94012407580861efc3a682f70c5e433c4598423221a230c853400180020e940af4001831e020400085b30bd2135c25884b30b3a007c03a80a90a2a089406583f10b8a12442ae89f31261032e00084d7096612c404080750152167421a857d013102a62ce84d7003e0ed43e88437157a03242ae4075810200042d985e913be01d4065812d009a05dc0fd852280eb020400084d7096212cc2ce801f072202a429f8435076a01d4238408180020204050cb3b03ce0282040c001151a06742d985e907ea003459d84d709621394259859d13be007c06b89fb152a10bc04083b515120f1c0bb85231bba095a065d2bd09ae007c27a84f1231a15e42ae8a17076902862188183019502061ee842b0769014e117804f8d3e1a64841403f80a6223c4e74001831e000401f815f0706013c0cf838302da086407e80430f7e293c0e58f710b5e07f478e404f81d60e0c08e80fd0cc6293a000c03f02be00041c185e90432013c1f187fb03a2106c26d8081018a05bc11b88c70fe6070c33d8026809f0e0c10a821901fa010c40c91fb1cb9000602780008103086445a88c90c86293c33d81c3004e0bbc316400184320e0c000869f0d32058475e84692139000610c8383116a03f488791fb149e07140e38e6700861efc10c85af116a443c8fd88ab01fa17a4301801f19c6398c72980811222028400084770516390c39482690a2500fe01f815f070604ac0cfc1f3033e072c463816e83e703f452781cb1ec104ae095816d8d3e1a6484d81cb118e3dea095c219008603f43df8a4f039607140e38f590fe2056c578823504323dc420782fb088e3db46a88859010103ae0758500823b1a7c34c8ebd0596426a01fc383007d01d6246808280bf0e4403a81b4807f07cc3fd81d109be00fc3fc816d091a11ac2ab841b02be04ac02f88b51192047202fc2290ff6106c0148603043203f4021815b00be22d457887bf063a23241068643046a056433a88e11316211c39d8bfc83e7057c00f821b007e057c00f81f30d3e1a647888f7b07a63af201fc15f040e00fc095c12b018900fe3fd841b116a232401f811d81fa2ce408e403f872203041df803e840f007c103821a845f41e434b9074843707cc10ac16f04aa0b4a103c2070d3e1a647bd82551d79081e00f81f3916a443c10c80fd03e647ec11c84891cb507ce02187bf116a22ac88785e90c06086407e91fb1cc6399c6718081122202843f8847704b60a2c1448502833f422434b908c82ef22d4887821901fa47ec1a4416f9eca1a5c7b4416d803e0dfa0b0c631251d057e0c7804c826f0e5c47f41218aca0b92062c9810189032600b86608187046c7ee40a18d2e0cd2029c00300a5024e10e8092809b046c0398f27018600b402680a11e5a0e5401280c90c423cbc4ef87c503223ca428f84e5083a0ff488e92788193046c0398f27018600b40268f3301423cb4012839512da3cd43c983af045e147c0648f290be610741fe8885140e1efc4f389d706b200ec17b868906b60842064c07301423cb406180250c5e3ccc08d8f27005a01344b68f35072a0ebc11785530a3e081c1a784ef030a0e1420082490fa2058476182f7187d030e03980c301420cc479640c380e63cdc0398f330ed24cf409088c901863cac09b8f2912d63b0c02d8967019104de0398f2b00e602847968a8d1e260c0c1d488b8818701cc0508f2d1e66048446487690d2e0e548538ec301863ca420e863d0c7239541df8f12818701cc7998697116e22b485790e100e60284796811b1e4e009426b85b303ce2834258918d0bb23cbc272851f026e0f0c8868e55078e4a5a050c073018605b4039811b1e4e030c016804d01423ca424a86651e66169406083bd1d863c4c28f91d0818701cc79b80c3023600940af819f1e55057e0398f370d3e02843a08f28818701cc34f80a11e523ccc2eb80c11e26030c795839300ba06d4064c0250c6201cc79482d51ca9030e34f86ca8143046c03980251e4e0284016804d0c5e03240bb80c281930284503807302363c9c050802d009a009406180c902c1028605080730722009408d816f02be3caa0b7c0a11816106c03981f31e6d0286039802501423cac318811b06e902860398f3300e6007c79b869f0a5a0e4424a81f30086106c3df83f500e63cdc45c912f05ee) (ReplayFast.packedGroup 6 0x1c9c17a8511014e0bac3be41218bb200aa08ed02f204640ec38e8f3c81ab06d474d40d1836a3a3a027c427162a06ca020c7e7098900de0c38909030e00d4027802d01a205e408e816d133e200c1a9831506fa0cbc196804100b605cc00b815d006e0cca020c99f055e0a8c4cc8035005a010400181a701aa041472e869f1ccd04760bc839300ba05b44cf82a30082005c08e404190060bdc4cf82af0546266401a802d072605140088197008205bc4118031176604820cbc1970d3e3b3c38c8f76832f3b2438c8f6282df0e4c3188041014e0f340758eca828b00d4016839302de208c01890ab1766065c0a2416f806a00b40d4816f0c622c440d141a990d245d401a81c923e60e1c9258499166905be0b7880f1c961a7c728416f9d5a1a7c75d416d82f200d401681fb02de1a7c0b64179825200d401681fb02f1068e1c983970c6201040538eab0d3e06f20cbc04102410516787869f1e0d0486782869f1e19013e0c38197009d02d60a38017035a022405a8144809f24241d28121009e1a7c34e89a1210904861d28121025226841324121874a014c1058120832f03440c38909034604a440182f7133e0abc4cc83a50432107419b8b890952065a0d3c1c9079e275441f41a392120e940d1869f0d32128471e8e3b0a41068e1d281e902de10740d141979ed21a6c0cb41a3846e113c15a41979ece14d47b04187806a0132065c05b019503460008035009a07ec0688f4b006a01341d28f550d3e00d4484804c81a300d402683a50252034448441798f6e148a0aac5f70381051611381e5065a0a0a07ec2170b15031e3178793018d01062f38040819718c4102407f850e01fa05fc44f10ee221496e88ec80ff12dc08b40398be203f2002c5eb028a01fc00281970346055401c80be815317d40c3407f828a00140aa829900fe032c01d407f8bea17ac0f7807f0d12146c31340398bd602a4187803904960fa40bc41a38bee17ac0a2862f0f26002c0028009032e46d40aa8299061e09ec01d91970e0e07bc34485110c4e47f433741878bde18bc0c340cb861e032a0cbc0050055064608a8126819718bc0654187a6460e320b6c6991ef50586180865c82ab17ac9874085884602120a7c7db0f7e0536037811382261d3208bc6970ed2045a0a2c5eb25ad050e1aa8126826b00642f88572825b00642f5802b0526065a08ac30f0229049e01d824b0b0d0456162828481fb078c069c1ab0745031601081e2815f000c146404b81a612d2022d21912bd00d602580c519820a7c1408353055e152c2f585db0bb20bdc01a801d00020674057812b029e0c541be87b90446053412481931446070c01e8045096e2adc274841b087237c42de84810aba19cc25a84e501fa08cc86b81a281fb0a041578b4d030e0552057c001006a0314057829f01ce03f44ca80d19eaa1a5c7a840af8096330414f828106a600d400e8135018a0a7c140801d0806012c66083530a9617ac17b803501ce0c1c01d81ed0326084c9178995041e20dc43480af0d2e3b3c37c8f70815f3db437c8ecc8097330414f828106a6152c2f58035033a012c0968142809703142a58cc1006a0a7c1408353033a00742f58403022a0c543dd80e7059a012c29180af0241012e0938001006a03142a58cc1053e0a041a9819d003a17ac2018115062a1eec15785db0bb2010c025915d01a2070c0d48851032608cc222822a824f00d4062854b053e17ac0738281059a265429181cc822b0df419686f081cf17bc0a28127022a039c19e4115822a1f143fa812789b228d2073c395003a136415687c50322051406d80e7024d031601a801d01fa0e344c980c4828704ac18a4077853e0e4c00e80772292259c0828945033501de1c981b500ba01da096c01d06fa0dec15482230de104ae14f82810bba007402c811d93b211d208ac01d0552088c0cd4085a19e443486c88b30d4d00d6042816d006903ae2138114806b071407e854b0bde0214660830f05ee0a7c0678a0701d6265408e829f003a00d472e8f6514b61a544eb8f66806b0a7c00e8699006a04b4731411d8bd617bc08e812b1d921be462a874c82571a642c940eb838a007407e854b0bde17ac14f8281055e03ac4ca811d9ec21a647b64115843a10143a640eb98b62a4c41140858a9617bc07e801d010a03ac08a812b02860f3414f8cc1140e0d7c14082f7055e0584057811d034e296c0e381f0834f398c34a8e6482870454042854b0bd617bc07e80af023a3dbc34a8f6c8257007404280eb022a281c19c829f0b060a040748942823b082c04241158a9617bc07e81150d2a0a7c4ca8f5c822b045408e80eb010a152c14f835f05020abc0b08995048e3d7c503829f003a275c52d824b1d4a04ac0c94115810a152c2f585ef0bb2045407e411d81d602142a585ef01fa050c0e58695034e0a7c5038339023a3a9a0e5c0eb01fa152c0428143053e281c19c8281055e0584105811d1d51071e109820f124e20da0a1c5eb0bde176408ac1750eda1a540a18cc081d702142a585ef02ea00040758a9f015e3d42075c0fd0d2a02140758001015e082c7a940eb80020a7c4ca8f48810b152c07e81c5010a03ac08a81c7079a17bc20e871d07363d920e3c54b0bd617bc07e801d21120a7c5038cc10d3a10741cd8281061e42641e782bf14b63ad208ac0eb010a)))) (q (q (ReplayFast.packedGroup 6 0x3cf40578f470d3e22ec48783830122017c7a285d90bd2069202fc3830db6017c04840af803602bc79e40838122017c0c785a10099017e7a2801b1e7a017c72b875b00363cf434c84eb10723cfc2f4929b0836020c79d85e90722006c79e933b0ea644047a080f101a5020e00d8f3d0d3213ac41c8f3f0bd224ac76280c11e2a033c4f78f4680bf006c79e8f4500be3cfc43a82af01de030478a8391027e04140ae8083077e26a2077c01b07c2068202fc0111e8a017c79c801b1e7a1a6406080ef1e2a05a479d405f87221fec1f1805f027e020c08289a681a74b5c7a340c58a1601344d08f45003601d479e40ad803602b479e40bd80363cf44d083991e8902be06780ad81823c5203fc07f0036046c65d807f0592006a03fc19d00fd024609080371e8501fe01b801b809e3d1c3db8f450d36006c048804d00fe3ce445a80491192395c1d68f430ed225ac4b38ec480ff0244026804f1e8e00842f880c5080e00ac03f8f4281231edc7a2804f1e8e1a6c02187bf0122165478a40918036154404887c51e85024600d8551096a13940278f470f6e3d1434d88b711ea0c943dd83950bca18c47a080ad055e12cc25b8b17022d006e0278f470f6e3d1434d8091009a056c47b801a8123024450c8f388037013c7a387b71e8a1a6c0948f43117622f43b480911e7202bc00d8117087e12dc79f85e9080d02be76281291e863cec02789f91e8d02460278f470f6e3d1434d80911e2a0e540248e57077e3cec3db8f45009e3d1c34d87cb1d890246094804f1e8e3cec2998f4301221edc7a2804f1e8e1a6c5068ba91e71024608587b71e8a013c7a3869b1e7e0ecc79c83cd009225741768e56809f0484027816f0ca6024479c8a0d010e135c8c6801f1e7612c42a4853709de05c41848f408123013c0b7809112b63cea048c297009f05bc0278f43012214a479d409182de0e54048804f1e8618841a58f40809f02440b78f450d421a540278c0d1e8205e4028c5e9015e034a027c16f1e8a1a5435080910c063ce4024933b219e1f644598051009a05fc32392d9017a3b1410f804e82ff0144026816f1e723d1434a893d078e010c40c80491cae3d041618f3b12de1d5c762405182de3ce47a28695012224f41e380491cae1a842f58013110e07d496c8f4105863cec1a6896f0f1a2ca4028417985863cea048c16f1e8a3cfc0868f4302de1a5414e8f390d2a05bc043818f01223cea0b7c035074a01320a9cf910182408a0a2c2dd023504861f9811a807302bc01c411d820a0044259816f0131000e0c5800300ad03860da8e4681a306d474940a7818240fa016c035005901a608a8aaa80c706e414240618c9e09e2003c21700c200444e1818103860a1c0a987008007000c0008063014e17ec0018069000e191c06085610706033c4c0890880c7000c03481eb014e018c2fe85f5000e17ec2f085d90d3a13ac068805d0bae182c8ba9147078e007c1e291d7088a12dc07089e881a303042758f971da6087c1c183731f3639ac19082af10e901a62fe85f50bf6001c03490492062076479f4069800e029c03485fd0bf6030e81b80758d3a2422034c5fd0bf6000c00380691e8a03042fe85fb000e093c05289a320ae191c8f6856080d31a740ec8069018204fc55a859f00ea3d1a053c0630099029634e869920a501a60348e5680f346cc97c8d6e80c7063c0014033871a40fa003c0630006001c0c780c2800f17f403185f50bf6000c00385d9207640bc79e904100661a541c1903e8067113c49085d1002a3a4a003c063000617ec2fa85fd0bc207ac0198ef5208206d4003805d00f211cc81f4033800617f403181eb1dea17d481d82171e7a3a4c336803280c70004001c03700c602942fd85f50bfa191c00180c1014e4094824849d206247b41cc904a814f03042f080a720563e44810869d23da0de48168fd913460f943288ab501a1029e1e6860b130640dc2278f448007018c06085fb0bea17f42f08003205640947c8805d00d20342001c063018217ec2fa85fd0bc2177c32380032092127434e805d036a011c74a400380c609ac40c87d3018202942fa85fd0bb2029c001805b00ba0e340268ed31e2a1f0c4e182a31cd6070c26e8952814f0f341fa8063018202942fd85f50bfa17842ec8647014e15840da91ed06f23a6482b800d03aa1a7c35c40a7879a182c031c5fd0bea0294811811d0bfa17d40318ef50bbe40ec1e68121014e00c40bc4121a076000c1c680c3006221a437c40638bfa17d481d83cd0bf641042ef805b014e018c2ad904280c71764148801700c502962fe80370242408c81f80a5205e17f42fa903b0bf6410434a88ca814b17f401b8121204617d481f80a507da17f481f80a51d2617d481d85fb2082177c2ec814482f30de4061414587ea152c0ff800d03aa0512052c5fd0bea40ec2fd90410d2a177c00883cd0dba02948d482510836016c02e84b7088a104404c810502df15f468d41218bfa17d401b85fb0bb20484814902b204a13ac0b7817f0b6e3f640e1801d22d505be2fe85e10bf640ac0b7902101823e4402e80d082df076479c41218bf617d42fe8121208e2bfc829416d819e3e6a090c5fb0bea17f425e8687209213ac2f09243078e0f3c74a8011036a057414f812082bb041401f888f0b921df20a2c3cd0e2248f457988c50e4a) (q (ReplayFast.packedGroup 6 0x23e0b980df08e901f604480630122051c02c8001001210c403e40898112023c23a814700b20a04558835105d200ea04ac28101ca11d2047c29b052a01640a3835100760226033841b00c600dc0488088811b48ac81687690cb1022600d804d14ea398203ec08f044e019e0a38059002e022413781ac80c7024408d4057871a00fe00a8fe3007e40a402b903f00c603047cd8993053e414c6bd839920a9018e03190550012015c03e903e80c7015c81f80090d3e015c81f803f205200547f185d722ea264c03b90530aee3a5a02bc057002a152c7f14057807e40a400a8fe30bd6411c1e685db0bb2018c826829d0556012c3df824519821edc14f828105ee147417e83530422061455582310d1619c2029c0151fc617c41c88063209a029434f83af20a900fe00a818f1fc50056484821900ae40fc2d0851d06220054004805312de0e8c8148efb096e0eaa00ac063209a14743179053043207a48148c0d208e019c74b80150046025427a803f0ec612cc17b84cf231610d404681c305ad00fe29e803e812b018c82681e92052303425884b5099e152401f406784320dcc1ea86df127500fe0ba813f086a00fa02bc063209a1a7c0529055018e015a031c067014e009e013806700c640a400d811908ae13941538682804f019c74b80271df6259c004801b089a08fc0d780be804f3a5c04a80632052009c7f1864707ce16fc08a80090f46153c3198ae6812b009c7f180670c8e415418180951df6085c91785bf0a39025604a89670011025603383030a662acc00d4087879e012a033c06720aa021c8298a6d0035021e32385bf176a40fc17b869f10ba006a033cf9b004e05b419c864f001240fc3079052804f009c0338009010e40fc2a786330c8e02cc3c683a3081a05da043c02700ce002403ec0c102d9019e0c79029083a019c74b801b031e40a43b7825f079a297482340678036114411f818f2052047c0fb83cf068e3bec43886f70246106c00c87df00fa084c04e85ab1f35018e02985370011009e00d9055004e40fc4c982d120a5009e82a80270012019c17b84bb00c5019e55992db15c1009e22b905500a640a40ed887b12ee20c482990e111aa07dc45183c108ca3a5c82383c70cf617ac0fa802680c72ed482940619076006a02bc0c11f35014e3db8087031e14744848fe2802305a47ca4009801202647ed400980ae40840048029205d0026004805720410026030872b1fb6004402980c100ce025418990390d3e0024031409580c21cac7ed88030021018e3a4872b1fb623a4779406180c202547ed406180a6018c34f869d2072018481b4063802240c415e852a805304a4008d03500520044031902e80230044060805300ce002410f8ef2801300241df4063853a018c8184011a06a00a4057881902fa070c0c08287015a0044082833b12b102be81a8029008502b60568053205d02b60248e9080a73a441e784950c1640dc03089a100a64cbc81a40998a9617ac04a406380ae40840248e910022008c08283ef00c60f1c4ac8aa915620a6c2b4811d158e0a0a031c06300af026402b902e81330e0c81a8699031e24247ed4095831e02542af9034812b40848188029012a40bc105903700920f3474882ed12b902568109031097a00a42954091803201640a3829f0256066423a819b05e2092c186898d04f9003e007829f14b5018e49e902080af16cc02b90390be217b47ed90350d2e242202bc057031a40d450c8fdb04160adc81b40579de6015c10f8a191fb5015e26b8a19108a28342588fdb206213941b9811d1d2100a634c8695206e082c817400b883a40ba004c5dd00160a942ee800b001e02bc004800b006a018c014833f01220d841ae8363183a006c1ca85e30726178444e80e309f619e427e851100ae251c4a4894112521b940804091858a273a004c00b006a018c1c9801b015a0024129824d00ae025449f8091134608fc82840098132002c2ee800f001202be1259221024d00262f185e1059e1e6c38680090cf1026604c8bb4815b002c2ee8299032102662ee800b00c609240a1400980120e4c00784f904ce121c2304091967a40ca02bc457089e40ca005c03707261784005805700c6013400d80c1072a018c1c88393001e408c817844f020a024443e910f2222026489583a1078e12dc4ac853901b502661ca8063072640bc1c8841d204502461ca8063072640bc1c888072045002e0268037072a02440568391001617840a380b513420264166857f0d22138a056c39500c60e4c061902e81230e540318037003601341c880912046113c0ec8219205602b41ff817b110902b6296864f20590246195828700c600dc00d844f0122013204ac3950726094c371893e81231a9410c80948107408c1e6903a80c717742f081650235017e4bc82c900c6491200dc01b1e7a017c79d80831e7202b404880c11e2a03e42968f471af60a1c189851f097a330468b804d08763b12056c0831e72017c79d801b1e7a030478a91ed017a3d1a041c3830105017e00d8f3d00be3ce40578f470d3e433c86c80ad01a63b140628091097a045c14380ef82e6239c23a851909c616e42e2854301be052a069c01b1e7a0544048880305ee1d3202fc01f0706024402f8f45015e3d1c06980ef135a045a077c0af1e8e12dc8a683bb1d8a106c4f740d38036) (ReplayFast.packedGroup 6 0x409a00cc0351432409c8378695248e41b2007c071008200dc0369045004e0094285803f0032002420e8715068e1a5434b8e952092001c4de89e70532003a00cc03f12de006434b90cf21b2006c536857b209201547cb4027806e0104036904500e207a4014896f0032023404f8129004d01c60028041006e3bdc036c3f3024901060028041006e0f3403f8a6302423be2020c06d00b60e5433580410a16009414e8219011620ac036896f00e2001c34d87b71d3101c6020850b023501b6020850b006e00940f4864b00110106020806d006a048401f406d804a192c415803e808301b40128071023620ac020800880e30f34458882b00df192c00d406d87e600d41e6801b11620244020c96f00321a5c14e4005800a109c020821d00e62444038806d07421ecc43286810cfe1f5c86c930700de4c743a692b50636193411e83050d0602c44274073806e08740208427000a2444038806d07421ecc43287d721b24c1c037931d0e9a096418d8341060a213441e89e3048611fc95a809713820562036c21d084e1aa4260807b12d6233c46887d90f7e01bc3a6831b00d901c610e8427008224440028043245e255403887db0f7e13043b9806f263a01b60a0834123a501062138005043a01cc020806f0fb2233c4b5856d106e4c743a68341063a024c0368774808301cc2138005092a021c4b588cf11a221a43df839d0e9a0f2c18d8040810f0dac1948427010e0e741e580418ade0102043c42710d2024a039c21d084e00141d0886510d21f5c86c88b300de4c743a6896b0682024c19483a700db4aec4894005843a109c00283a110ca1f5c86c814c800b0014213806d092a12dc25884e500e62b2c1ce407380be109c10e83cb00e623444b580870fb220dc3a682f90dcd021e09e806e80e708740a7405f884e087434a933b040248ba002c00500be02742138073000a1b64050883710d2067c60a8087012a3aa2050d13b0e990276213821d013901ce00286d900da087421380731d7e02764af83cf10ca11ec86c811280e7001402fca1f0592017c2fe804f8c520092002c037000a002410583e71fca08742c787bf243e3302002c06d006e001c3c683a312b6013c27284b702320874213882d209e2c24824800500e501b61818495043a109c3a68837105e1efc3ec8869119205ac036806f0df2257c1ce83a112d6463c321847d0ade0f2c25b876904c612c425984c509ca147c44c8895237e1f244f1885b0b821a1422981570f0e166a047c8f70a2502364b38e948117472440c82aa8113116c210408792be3ada041c5ef072a039c26c82ad0c92188445383af13b60bcc31240038222000c7cc406b870600fa034c8110d36413a033c0670a39018e2af803e8093046c0b7801b009a0e5c10b80310fb221a4900839d00d23a4c1e381390105008e0068ef4800f007c003820b004604a401f4023803e415c003800905c6006a00fc01f000e01aa00fd02d2086007c7f380070012023c77e841f003a022c36e904b0046249474d4023879e182c4c99056803f410c04480070012003477e841f003e3a6c10b80a2803f00340118efc800f0e4c00c8efd01423f9c003904301823e7c02e81b51d36007c8168023879e182c07e9056803f001c82180c11f3e01740508fe70706018a003c0191dfa02847f38007205a087c59d801f011a135c04e84090965001e0508fe700323bf404381290f6e147402488b51d36443c0118105000d021e1c9805d0aa2021c06a40a18142063c81640a180323bf400e829f03b603aa04ec4d7257a463452183b519ae13942ce8fe7086a412c1b98e9a811b007c59d918d03ce135c546854701ae27ec2178183082900660468019205a259c74d80998f6e04a428e80488033006405090428033125400c805b0862302c031c13f00c500667f380190132410c045809c81333f9c04c902d032a03d204ec099205a3f9c21882db078e06548288343003502667f3809912ce3a6a04cc099013a18c4023c05b008d026600c808b0132410a04ec01920a2259c74d83cf0036115c1a18683013a022c25b85d52085028e05187d7102a21940be85970739028e0d884b7027601ba04ec38d0a39026628587b7026a40b4596851d0092008c74d400581520012029c69900a502563198144812300d4004408d811e410a035c009011a006a031d043011e410c74d803f00c637a477e801b0146085c45a90cf161e48bc3ea90d90182073c0e992a900d60834214831b0476059a047c0c1001a3e7a046c0b7089e0fd40468849001a3bf42c6803f00c62692046c44f0b1a00fc03190f481171a6402b4089a08603047cf4081818200347c8407d806a0202033c10d09b202ac15182b901b9018e34c86972085002e7ca800b0c7101667238ef9068e3bc2006c0630112019c0768059001a439c03e829b0262037c2b4400d8112018c0068067806e0022006c037028e016400b800d120e04c4099830d0a9a022c077829504f600ec033825d0176041c07b408b82e60a8c04a400d801a02540b9400d801a023c06482a3035a0244026841b096e018c01f8287019e0864046400d811e032425b8063054600fc14d8287019e02240488213044e022c033826d04e2150c2d1841b09c61c0c28b862d011a0032047c0df02e5022e68b809104260bdc02c81470266013404782870115))) (q (ReplayFast.packedGroup 6 0xe4c0878b232075001e0008035003e18cc1c980070026006c4b38ef5071a00fc34a9041021e40ec0c4800e800f000401a801f000e000401a8e930c660e4c285803f0d2a4104087903b001a003e3b5903c801b0f5c01a8a630035001e00080351d26007c77a80cf013a3e52002c04d001a0014048801d000e003c25b872f053e288c00b828305020cbc2d6401780020a7c01a8023073e0a0a003c001006a001a007c001072600d4007805d23520f3c068400f8002433c86c801d0e5e00d47ca85af04260a7c0cd81930bd60a0c140903b06a6196c4aa83151d263bd43dc803d01350036026800501221a7c2eb9175001e03040068015806a264c03b8f9d0aee39aa006c04d072600d402e800d23520f3c4aa80e0801f013400e8035001712f402b4005800200d400e86d1000a001e34b8032800b000401a86d1000a0214011400580021b441fa80350015000e00080050006006400b9022800b000448480050b42410434a806a800b24241c18052800705d410c80050042001c00480031782440400a4007800a242434f800702ea003a010c005002f242434c869f007e47b400340058432005400080051dea005c004805b121216844b390411d261a6c16a8633000d005e10c80152202201c0374015902e20dc48b4005800a000400b842702ea087400a90d91166144c4b58739000e23dc91584a10091005600b8427043a21941d08015004223443df821d102a023c0c04021902a06040be82d9084e21941ce896b0c860c8c61c88eb10860a3a00bc21d000a109c2eb90cf0086204490d87d911662064321817d05b2075c0179306800b242400084270c8e05d40188869220230541ce83a101e60f1c25b8009002a00fc00280070d3e1a6c81d90410e422a1c2fb820901fe0fec163878e800b0004002811b005a005c81e80272075001600086330726179c1b2802d0236005c81e90410432033c002890910060bdc107883111aa006c4db81190dd227f200cc00102a50016000811b005a00147ca4017805a046c007c0c1000b02e406785a100ea3e72000c037001e005c00c81750042000c004801b0002001c2ca910b036d0006007801700321edc0048029000a006c00083950c4200fc17181e9205500860948021001e1edc19c851c802f1edc0078005000217d4318812f007e00a400b80252055005e00780190432001400085f50c6204bc01f802b000e153c1d1878d096e139400b8b0910ee106c5e18a1c80571a5c0104029941a00163db8004804b1a54010400580320864007801b000a2424314801710ee02fc00480250a9e0e8c4b7878d051a13941e283c3088a0f1c50e838f00ca110c812848d06e603a40818e8e804b003c003851d0d36277c8154017803220643df8916802b1aa4356894e800b0014007801b00320e5c000802107a200241858017079a0aac02587bf0a9e001c34b869b0b2a00fc00a80fb1f39005e00780011dee005c065896f00cd00864848019809a063c01a800f003200243db8001010600fc00d8cc1053e0a040f080210d2a40ac38e90488043003c01a804100331edc01a800f0002020c01f801d053e0c2c14080190a1a25bc1b4878c8033003c14f8281198207841a9854b0bb20bdc000830b0c62007486d922f0462084c0c98abb00ee0914101837d04ea0c540448672802b003c76980051f21003e08480018002003c142828100520004506800f009e0054010807d001200e40078285061e0bdc1168281000217ac149812d007600ac00c8137004a161c22688328073003c4cf4025802a008403e800900aa0062010c00f050200e401b8025000d005601b80150042009601f800f05020a1c14282f7022e077445c401580420054000800712de01440154021802a003c1408287050a00044ef82a1005600944b78219000e05540344015801e0a0400a800700421a5c01f80398542013a010c8b5221e003c1408287007243a40124015801e0a1417b878d00fe1394570400f806e16fc007801500b20084003863312de153c3c6807f005613944148148801f008401c8025001e1cbc48480d90a39003e01c802500420054030806d000a391c4b780070b7e003c74c406d8042018400a83cf0096153c04c406180b200e40128021002a409c74785a12056003c003896f00fe07e4778401580b200e40128021006e018448485a120561a54094801480c3008401b8009007207a40124059941a000200cc02b007e23fc2da86950031015609b800500b100e639580008057409c0028ef88053046c14981ba804306fc000400f8d362422000c001024a0fcc000c055006e003c0148001003608fc22b80610d2a006434b8007049a1a8401085f10072101c12984cf00f200ac5dd81610d462ee2030c457047e175c86780cd22ea43641e092b5078e202c10e867d001240944ce8ef680ab00040148037004a006c11f81630d2e001c02a878d0432139495a8cc7147d015600d800905c202fa014c029004a00d403140298002003c01b803f13be4094013c27f00dd00662df902a8003009c0008a190049000601380290032433c86c88b5221e00045648ef901ea0106030800880530ec4013c019001e009c4848024804f0fcc01b9026803316fc0078019004e00dc08d904e804f009c4ef800f0032009434a803702360052013c00f20de1a548368037248e) (q (ReplayFast.packedGroup 3 0xd4778821d204600741c6803f19821a643de4005809a00140038009001600d434c8062801700740038035001a002c00085d722ea024401a801f18be106c3e08014801b03040034009809a00140008007006a007c14c801d1982152c14f838d05ee0c4c18785eb050200fc34c85d7245e21a410980c103263e5c1738bb1007607b47354007800e000401a80090abe00fc34a89932081002601a8009219e2efc01a88070035001e0008035003e001c0068e93001e011477a400f800200d40068e930c66011a006c001006a00344b38ef4801b000401a80130022000401a8013071a00fc006805f2081003600080350c66) (ReplayFast.packedGroup 0 0x1b81210006057c02683f3000a01340038001006a020481140078002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41428 : (runProg 6 (evenMask 217) (s41428,get4 s41428 0) p41428).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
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
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 60] [63] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h35 h50 h51 h53 h54 h71 h74 h75 h85 h89 h99 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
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
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s41428 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3452,Z7545,(R u65 Z19 65)⟩,⟨Z1039,Z5070,Z1039,Z1039⟩,⟨Z1899,Z5669,Z1899,Z1899⟩,⟨(R Z2626 u99 99),Z6564,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z289,Z3665,Z7815,Z289⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5256,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2058 112),Z5807,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u54 Z2844 54),Z6798,(R u54 Z2844 54),(R u54 Z2844 54)⟩⟩,⟨⟨(R Z590 u11 11),Z3861,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1482,Z5391,Z1482,Z1482⟩,⟨(R u48 Z2253 48),Z6014,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3044,Z6995,Z3044,Z3044⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4801,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1651 96),Z5504,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2386 112),Z6319,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3211,Z7401,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3503,Z7589,(R u65 Z71 65)⟩,⟨Z1133,Z5111,Z1133,Z1133⟩,⟨(R u54 Z1932 54),Z5728,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2674,Z6644,Z2674,Z2674⟩⟩,⟨⟨Z353,Z3741,Z353,Z353⟩,⟨(R u89 Z1342 89),Z5288,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u9 Z2093 9),Z5835,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z2946,Z6856,Z2946,Z2946⟩⟩,⟨⟨Z646,Z3883,Z646,Z646⟩,⟨(R u32 Z1531 32),Z5417,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2300,Z6074,Z2300,Z2300⟩,⟨Z3080,(R Z7079 u71 71),Z3080,Z3080⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4839,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5540,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2430 112),Z6345,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3261,Z7445,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z180,Z3566,Z7616,Z180⟩,⟨Z1167,Z5185,Z1167,Z1167⟩,⟨(R Z1975 u118 118),Z5753,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),Z6712,(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z3793,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u75 Z1394 75),Z5322,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2153,Z5865,Z2153,Z2153⟩,⟨Z2985,(R Z6886 u71 71),Z2985,Z2985⟩⟩,⟨⟨(R Z694 u10 10),Z4484,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1574 32),Z5459,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2329,(R Z6130 u71 71),Z2329,Z2329⟩,⟨Z3121,(R Z7103 u71 71),Z3121,Z3121⟩⟩,⟨⟨(R Z988 u81 81),Z4882,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),Z5569,(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51)⟩,⟨(R u112 Z2476 112),Z6388,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3331,Z7472,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z247,Z3632,Z7750,Z247⟩,⟨(R u32 Z1219 32),Z5217,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2025 u71 71) u99 99),Z5780,(R (R Z2025 u71 71) u99 99),(R (R Z2025 u71 71) u99 99)⟩,⟨Z2823,(R Z6744 u71 71),Z2823,Z2823⟩⟩,⟨⟨(R u75 Z544 75),Z3826,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1431 32),Z5370,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2182 74),Z5956,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3003,Z6944,Z3003,Z3003⟩⟩,⟨⟨(R Z774 u71 71),Z4762,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u96 Z1606 96),Z5484,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2347,(R Z6162 u71 71),Z2347,Z2347⟩,⟨(R Z3154 u121 121),(R Z7152 u71 71),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z1019,Z4971,Z1019,Z1019⟩,⟨Z1859,Z5603,Z1859,Z1859⟩,⟨(R u113 Z2513 113),Z6440,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3388,Z7497,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3458,Z7550,(R u65 Z27 65)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5088,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1906,Z5681,Z1906,Z1906⟩,⟨Z2647,Z6606,Z2647,Z2647⟩⟩,⟨⟨Z295,Z3699,Z7820,Z295⟩,⟨Z1322,Z5260,Z1322,Z1322⟩,⟨(R u112 Z2067 112),Z5813,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2873,Z6803,Z2873,Z2873⟩⟩,⟨⟨(R u74 Z606 74),Z3866,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u89 Z1499 89),Z5401,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2260 48),Z6026,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3048 u121 121),Z7019,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z924,Z4807,Z924,Z924⟩,⟨(R u96 Z1655 96),Z5508,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2390 112),Z6323,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3229,Z7407,Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z141,Z3512,Z7594,Z141⟩,⟨(R (R Z1144 u85 85) u118 118),Z5143,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u54 Z1944 54),Z5734,(R u54 Z1944 54),(R u54 Z1944 54)⟩,⟨Z2678,Z6660,Z2678,Z2678⟩⟩,⟨⟨Z359,Z3759,Z359,Z359⟩,⟨(R u74 Z1350 74),Z5303,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u9 Z2102 9),Z5847,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z2952,Z6861,Z2952,Z2952⟩⟩,⟨⟨Z654,Z4092,Z654,Z654⟩,⟨(R u32 Z1535 32),Z5423,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2309,Z6088,Z2309,Z2309⟩,⟨Z3101,(R Z7085 u71 71),Z3101,Z3101⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4853,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1752,Z5548,Z1752,Z1752⟩,⟨(R u112 Z2434 112),Z6350,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7450,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z186,Z3591,Z7621,Z186⟩,⟨(R (R Z1195 u71 71) u85 85),Z5189,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u35 Z1984 35),Z5760,(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨Z2795,Z6721,Z2795,Z2795⟩⟩,⟨⟨(R u74 Z499 74),Z3810,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5330,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨Z2164,Z5869,Z2164,Z2164⟩,⟨Z2990,(R Z6894 u71 71),Z2990,Z2990⟩⟩,⟨⟨(R u74 Z703 74),Z4648,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1578 32),Z5467,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2333,(R Z6139 u71 71),Z2333,Z2333⟩,⟨(R Z3130 u53 53),(R Z7129 u71 71),(R Z3130 u53 53),(R Z3130 u53 53)⟩⟩,⟨⟨Z992,Z4903,Z992,Z992⟩,⟨(R u35 Z1819 35),Z5575,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u112 Z2480 112),Z6400,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3339,Z7477,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z267,Z3639,Z7755,Z267⟩,⟨(R u96 Z1235 96),Z5223,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2029 u71 71) u99 99),Z5785,(R (R Z2029 u71 71) u99 99),(R (R Z2029 u71 71) u99 99)⟩,⟨Z2831,Z6779,Z2831,Z2831⟩⟩,⟨⟨(R u75 Z548 75),Z3831,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1445 96),Z5374,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u35 Z2200 35),Z5969,(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨Z3011,Z6955,Z3011,Z3011⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4770,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1629 32),Z5490,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2351 48),(R Z6168 u71 71),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u54 Z3163 54),(R Z7157 u71 71),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨Z1024,Z5047,Z1024,Z1024⟩,⟨(R Z1865 u99 99),Z5624,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u113 Z2551 113),Z6447,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3394,Z7523,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3488,Z7555,(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5100,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1918,Z5703,Z1918,Z1918⟩,⟨(R (R Z2651 u50 50) u51 51),Z6622,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z299,Z3708,Z7828,Z299⟩,⟨(R Z1333 u10 10),Z5265,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2074 112),Z5819,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2890 u118 118),Z6810,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z622,Z3872,Z622,Z622⟩,⟨Z1508,Z5408,Z1508,Z1508⟩,⟨(R u112 Z2274 112),Z6042,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3054,Z7035,Z3054,Z3054⟩⟩,⟨⟨Z929,Z4814,Z929,Z929⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5524,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2406 48),Z6334,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3236,Z7413,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z161,Z3519,Z7606,Z161⟩,⟨Z1148,Z5147,Z1148,Z1148⟩,⟨Z1957,Z5745,Z1957,Z1957⟩,⟨(R u113 Z2719 113),Z6690,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z378,Z3763,Z378,Z378⟩,⟨Z1369,Z5307,Z1369,Z1369⟩,⟨(R (R Z2133 u73 73) u121 121),Z5852,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2959,Z6867,Z2959,Z2959⟩⟩,⟨⟨(R Z665 u73 73),Z4212,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1549 96),Z5428,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2314,Z6098,Z2314,Z2314⟩,⟨Z3106,(R Z7091 u71 71),Z3106,Z3106⟩⟩,⟨⟨Z970,Z4860,Z970,Z970⟩,⟨Z1758,Z5558,Z1758,Z1758⟩,⟨(R u48 Z2462 48),Z6369,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7462,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z190,Z3613,Z7629,Z190⟩,⟨(R Z1199 u71 71),Z5197,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z1993,Z5768,Z1993,Z1993⟩,⟨(R (R Z2808 u51 51) u53 53),Z6730,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R u74 Z503 74),Z3817,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u75 Z1406 75),Z5338,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2168,Z5895,Z2168,Z2168⟩,⟨(R Z2994 u121 121),Z6932,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z721,Z4732,Z721,Z721⟩,⟨(R u32 Z1582 32),Z5473,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2339,(R Z6145 u71 71),Z2339,Z2339⟩,⟨Z3139,(R Z7134 u71 71),Z3139,Z3139⟩⟩,⟨⟨Z1002,Z4923,Z1002,Z1002⟩,⟨(R u35 Z1824 35),Z5580,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u112 Z2484 112),Z6420,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3357,Z7485,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z275,Z3645,Z7797,Z275⟩,⟨(R u96 Z1242 96),Z5229,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2038 48),Z5792,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2835,Z6786,Z2835,Z2835⟩⟩,⟨⟨(R u75 Z558 75),Z3849,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u96 Z1456 96),Z5378,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u75 Z2219 75),Z5978,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R Z3020 u51 51),Z6961,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4776,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1643 96),Z5496,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2362 48),Z6298,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u54 Z3175 54),(R Z7162 u71 71),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z1029,Z5059,Z1029,Z1029⟩,⟨(R Z1869 u99 99),Z5643,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u113 Z2558 113),Z6542,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3401,Z7528,Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3496,Z7563,(R u65 Z67 65)⟩,⟨(R u54 (R u21 Z1102 21) 54),Z5106,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨Z1923,Z5712,Z1923,Z1923⟩,⟨Z2664,Z6632,Z2664,Z2664⟩⟩,⟨⟨Z320,Z3715,Z7840,Z320⟩,⟨(R u89 Z1338 89),Z5274,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2086,Z5831,Z2086,Z2086⟩,⟨(R u49 Z2901 49),Z6816,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u9 Z630 9),Z3876,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1521 32),Z5413,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2281 112),Z6062,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3066,(R Z7074 u71 71),Z3066,Z3066⟩⟩,⟨⟨(R Z933 u81 81),Z4820,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1723,Z5534,Z1723,Z1723⟩,⟨(R u48 Z2411 48),Z6341,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3252,Z7419,Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z173,Z3525,Z7611,Z173⟩,⟨(R u21 Z1161 21),Z5178,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R Z1971 u118 118),Z5749,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u54 Z2749 54),Z6704,(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨(R Z401 u71 71),Z3769,(R Z401 u71 71),(R Z401 u71 71)⟩,⟨(R Z1385 u11 11),Z5311,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2138,Z5861,Z2138,Z2138⟩,⟨(R Z2968 u50 50),Z6873,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R Z670 u73 73),Z4240,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1559 96),Z5453,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2319,(R Z6114 u71 71),Z2319,Z2319⟩,⟨Z3112,(R Z7097 u71 71),Z3112,Z3112⟩⟩,⟨⟨(R Z983 u81 81),Z4875,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1762,Z5563,Z1762,Z1762⟩,⟨(R u112 Z2472 112),Z6373,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3320,Z7467,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3617,Z7741,(R u65 Z225 65)⟩,⟨(R u32 Z1209 32),Z5210,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2001,Z5775,Z2001,Z2001⟩,⟨Z2815,(R Z6738 u71 71),Z2815,Z2815⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3822,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1424 32),Z5362,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u74 Z2172 74),Z5938,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2998,Z6939,Z2998,Z2998⟩⟩,⟨⟨Z740,Z4754,Z740,Z740⟩,⟨(R u96 Z1602 96),Z5478,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2343,(R Z6156 u71 71),Z2343,Z2343⟩,⟨Z3147,(R Z7146 u71 71),Z3147,Z3147⟩⟩,⟨⟨Z1015,Z4935,Z1015,Z1015⟩,⟨Z1844,Z5584,Z1844,Z1844⟩,⟨(R u113 Z2506 113),Z6433,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3378,Z7491,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z282,Z3656,Z7802,Z282⟩,⟨Z1250,Z5233,Z1250,Z1250⟩,⟨(R u48 Z2045 48),Z5800,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2839,Z6791,Z2839,Z2839⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z3855,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u21 Z1474 21),Z5386,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u75 Z2234 75),Z6000,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3031,Z6967,Z3031,Z3031⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4782,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1647 96),Z5500,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2376 112),Z6311,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3206 u118 118),(R Z7170 u71 71),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z1035,Z5065,Z1035,Z1035⟩,⟨(R (R Z1892 u33 33) u53 53),Z5652,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2605 113),Z6554,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3436,Z7540,Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3454,Z7546,(R u65 Z20 65)⟩,⟨Z1040,Z5071,Z1040,Z1040⟩,⟨Z1900,Z5670,Z1900,Z1900⟩,⟨Z2628,Z6568,Z2628,Z2628⟩⟩,⟨⟨Z292,Z3668,Z7816,Z292⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5257,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2061 112),Z5809,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u54 Z2853 54),Z6799,(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨(R Z591 u10 10),Z3862,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u21 Z1486 21),Z5393,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2254 48),Z6016,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3045,Z6997,Z3045,Z3045⟩⟩,⟨⟨Z920,Z4802,Z920,Z920⟩,⟨(R u96 Z1652 96),Z5505,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2387 112),Z6320,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3222,Z7403,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3505,Z7590,(R u75 (R u65 Z116 65) 75)⟩,⟨Z1138,Z5114,Z1138,Z1138⟩,⟨(R u54 Z1934 54),Z5730,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2675,Z6648,Z2675,Z2675⟩⟩,⟨⟨Z354,Z3756,Z354,Z354⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5289,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨Z2095,Z5836,Z2095,Z2095⟩,⟨Z2947,Z6857,Z2947,Z2947⟩⟩,⟨⟨Z647,Z3885,Z647,Z647⟩,⟨(R u32 Z1532 32),Z5419,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2303,Z6076,Z2303,Z2303⟩,⟨Z3093,(R Z7080 u71 71),Z3093,Z3093⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4840,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1749,Z5541,Z1749,Z1749⟩,⟨(R u112 Z2431 112),Z6346,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3262,Z7446,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z183,Z3570,Z7617,Z183⟩,⟨Z1173,Z5186,Z1173,Z1173⟩,⟨(R Z1976 u118 118),Z5757,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),(R Z6713 u71 71),(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩⟩,⟨⟨(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25),Z3794,(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25),(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25)⟩,⟨(R u89 Z1397 89),Z5323,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R Z2158 u10 10),Z5866,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2987,(R Z6887 u71 71),Z2987,Z2987⟩⟩,⟨⟨Z695,Z4512,Z695,Z695⟩,⟨(R u32 Z1575 32),Z5462,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2330,(R Z6132 u71 71),Z2330,Z2330⟩,⟨Z3124,(R Z7104 u71 71),Z3124,Z3124⟩⟩,⟨⟨Z989,Z4899,Z989,Z989⟩,⟨(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),Z5570,(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51)⟩,⟨(R u112 Z2477 112),Z6392,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3333,Z7473,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z261,Z3633,Z7751,Z261⟩,⟨(R u32 Z1221 32),Z5219,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2026 u71 71) u99 99),Z5781,(R (R Z2026 u71 71) u99 99),(R (R Z2026 u71 71) u99 99)⟩,⟨Z2827,(R Z6745 u71 71),Z2827,Z2827⟩⟩,⟨⟨(R u75 Z545 75),Z3827,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1432 32),Z5371,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2183,(R Z5957 u71 71),Z2183,Z2183⟩,⟨Z3005,Z6946,Z3005,Z3005⟩⟩,⟨⟨Z777,Z4763,Z777,Z777⟩,⟨(R u96 Z1608 96),Z5485,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2348,(R Z6163 u71 71),Z2348,Z2348⟩,⟨(R Z3156 u121 121),(R Z7154 u71 71),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z1021,Z5001,Z1021,Z1021⟩,⟨Z1860,Z5608,Z1860,Z1860⟩,⟨(R u113 Z2516 113),Z6442,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3390,Z7498,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3460,Z7551,(R u65 Z30 65)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5091,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1907,Z5692,Z1907,Z1907⟩,⟨Z2648,Z6608,Z2648,Z2648⟩⟩,⟨⟨Z296,Z3701,Z7821,Z296⟩,⟨Z1325,Z5262,Z1325,Z1325⟩,⟨(R u112 Z2070 112),Z5814,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2876,Z6804,Z2876,Z2876⟩⟩,⟨⟨Z618,Z3868,Z618,Z618⟩,⟨Z1502,Z5403,Z1502,Z1502⟩,⟨(R u48 Z2261 48),Z6028,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3049 u121 121),Z7020,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z925,Z4808,Z925,Z925⟩,⟨(R u96 Z1656 96),Z5513,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2403 48),Z6324,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3232,Z7408,Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z158,Z3514,Z7595,Z158⟩,⟨(R (R Z1145 u85 85) u118 118),Z5144,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1951,Z5739,Z1951,Z1951⟩,⟨Z2679,Z6664,Z2679,Z2679⟩⟩,⟨⟨Z360,Z3760,Z360,Z360⟩,⟨(R u74 Z1352 74),Z5304,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2104 u33 33),Z5848,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2953,Z6863,Z2953,Z2953⟩⟩,⟨⟨Z658,Z4124,Z658,Z658⟩,⟨(R u96 Z1546 96),Z5425,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2311,Z6092,Z2311,Z2311⟩,⟨Z3103,(R Z7087 u71 71),Z3103,Z3103⟩⟩,⟨⟨Z967,Z4854,Z967,Z967⟩,⟨Z1755,Z5550,Z1755,Z1755⟩,⟨(R u112 Z2435 112),Z6352,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7451,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z187,Z3593,Z7622,Z187⟩,⟨(R Z1196 u85 85),Z5192,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u35 Z1988 35),Z5764,(R u35 Z1988 35),(R u35 Z1988 35)⟩,⟨Z2796,Z6724,Z2796,Z2796⟩⟩,⟨⟨(R u74 Z500 74),Z3811,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u89 Z1401 89),Z5332,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2165,Z5870,Z2165,Z2165⟩,⟨Z2991,(R Z6895 u71 71),Z2991,Z2991⟩⟩,⟨⟨Z706,Z4716,Z706,Z706⟩,⟨(R u32 Z1579 32),Z5469,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2335,(R Z6140 u71 71),Z2335,Z2335⟩,⟨(R Z3131 u53 53),(R Z7130 u71 71),(R Z3131 u53 53),(R Z3131 u53 53)⟩⟩,⟨⟨Z993,Z4904,Z993,Z993⟩,⟨(R u35 Z1820 35),Z5576,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u112 Z2481 112),Z6410,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3341,Z7478,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3641,Z7758,(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1236 96),Z5224,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2030,Z5786,Z2030,Z2030⟩,⟨Z2832,Z6780,Z2832,Z2832⟩⟩,⟨⟨(R u75 Z555 75),Z3832,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R u96 Z1446 96),Z5375,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u35 Z2203 35),Z5970,(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨Z3012,Z6956,Z3012,Z3012⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4773,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1631 32),Z5492,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2352 48),Z6294,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3165,(R Z7159 u71 71),Z3165,Z3165⟩⟩,⟨⟨Z1025,Z5053,Z1025,Z1025⟩,⟨(R Z1866 u99 99),Z5628,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u113 Z2552 113),Z6448,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3395,Z7524,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3489,Z7556,(R u65 Z64 65)⟩,⟨Z1095,Z5101,Z1095,Z1095⟩,⟨Z1919,Z5704,Z1919,Z1919⟩,⟨(R (R Z2652 u50 50) u51 51),Z6624,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z308,Z3710,Z7830,Z308⟩,⟨(R u89 Z1335 89),Z5266,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2076 112),Z5824,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2892 u118 118),Z6811,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u9 Z624 9),Z3873,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u89 Z1511 89),Z5409,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2275 112),Z6048,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3055,(R Z7068 u71 71),Z3055,Z3055⟩⟩,⟨⟨(R Z930 u81 81),Z4816,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5526,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2408 48),Z6336,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3248,Z7415,Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3521,Z7608,(R (R Z164 u2 2) u3 3)⟩,⟨(R u21 Z1149 21),Z5152,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1959,Z5746,Z1959,Z1959⟩,⟨(R u113 Z2724 113),Z6692,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z379,Z3764,Z379,Z379⟩,⟨Z1378,Z5308,Z1378,Z1378⟩,⟨(R (R Z2134 u73 73) u121 121),Z5857,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2962,Z6868,Z2962,Z2962⟩⟩,⟨⟨(R Z666 u73 73),Z4220,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1556 96),Z5429,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2315,Z6100,Z2315,Z2315⟩,⟨Z3108,(R Z7092 u71 71),Z3108,Z3108⟩⟩,⟨⟨Z971,Z4865,Z971,Z971⟩,⟨Z1759,Z5560,Z1759,Z1759⟩,⟨(R u48 Z2465 48),Z6370,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7464,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z191,Z3614,Z7630,Z191⟩,⟨(R (R Z1200 u71 71) u85 85),Z5198,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u35 Z1994 35),Z5770,(R u35 Z1994 35),(R u35 Z1994 35)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z6733 u71 71),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R u74 Z504 74),Z3818,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1418 32),Z5353,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u74 Z2169 74),Z5914,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R Z2995 u121 121),Z6933,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z724,Z4739,Z724,Z724⟩,⟨(R u96 Z1599 96),Z5475,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2340,(R Z6146 u71 71),Z2340,Z2340⟩,⟨Z3140,(R Z7135 u71 71),Z3140,Z3140⟩⟩,⟨⟨Z1003,Z4925,Z1003,Z1003⟩,⟨(R u35 Z1826 35),Z5581,(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R u112 Z2485 112),Z6422,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3359,Z7486,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z276,Z3647,Z7799,Z276⟩,⟨(R u96 Z1244 96),Z5230,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2039 48),Z5793,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2836,Z6787,Z2836,Z2836⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z3850,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u96 Z1457 96),Z5379,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2227,Z5990,Z2227,Z2227⟩,⟨(R Z3021 u51 51),Z6963,(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4778,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1644 96),Z5497,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2363 48),Z6300,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u54 Z3176 54),(R Z7167 u71 71),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨Z1030,Z5060,Z1030,Z1030⟩,⟨Z1870,Z5647,Z1870,Z1870⟩,⟨(R Z2574 u118 118),Z6544,(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3432,Z7529,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3498,Z7564,(R u65 Z68 65)⟩,⟨(R u54 (R u21 Z1104 21) 54),Z5107,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨Z1924,Z5713,Z1924,Z1924⟩,⟨Z2670,Z6637,Z2670,Z2670⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3719,Z7841,(R (R Z321 u3 3) u5 5)⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5277,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u9 Z2087 9),Z5832,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R u49 Z2904 49),Z6817,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R u9 Z631 9),Z3878,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1522 32),Z5414,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2285 112),Z6064,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3075,(R Z7075 u71 71),Z3075,Z3075⟩⟩,⟨⟨(R Z934 u81 81),Z4822,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5536,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2427,Z6342,Z2427,Z2427⟩,⟨Z3255,Z7420,Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z174,Z3536,Z7612,Z174⟩,⟨(R u21 Z1162 21),Z5179,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1972,Z5750,Z1972,Z1972⟩,⟨(R u54 Z2750 54),Z6705,(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨(R Z403 u71 71),Z3771,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u89 Z1388 89),Z5312,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2141,Z5862,Z2141,Z2141⟩,⟨(R Z2970 u50 50),Z6880,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z671,Z4248,Z671,Z671⟩,⟨(R u96 Z1560 96),Z5454,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2326,(R Z6116 u71 71),Z2326,Z2326⟩,⟨Z3115,(R Z7099 u71 71),Z3115,Z3115⟩⟩,⟨⟨(R Z984 u81 81),Z4877,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1763,Z5564,Z1763,Z1763⟩,⟨(R u112 Z2473 112),Z6374,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3322,Z7468,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3618,Z7745,(R u65 Z227 65)⟩,⟨(R u32 Z1210 32),Z5211,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2006,Z5776,Z2006,Z2006⟩,⟨Z2818,(R Z6740 u71 71),Z2818,Z2818⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z3823,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u32 Z1425 32),Z5363,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2177 74),Z5946,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2999,Z6940,Z2999,Z2999⟩⟩,⟨⟨(R Z747 u11 11),Z4756,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1603 96),Z5479,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2344,(R Z6157 u71 71),Z2344,Z2344⟩,⟨Z3151,(R Z7148 u71 71),Z3151,Z3151⟩⟩,⟨⟨Z1016,Z4955,Z1016,Z1016⟩,⟨Z1856,Z5585,Z1856,Z1856⟩,⟨(R u113 Z2507 113),Z6434,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3380,Z7493,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z283,Z3660,Z7804,Z283⟩,⟨(R u89 Z1281 89),Z5234,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2047 48),Z5801,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2840,Z6792,Z2840,Z2840⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z3858,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u21 Z1475 21),Z5387,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R Z2236 u99 99),Z6002,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3032,Z6968,Z3032,Z3032⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4787,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1648 96),Z5501,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2377 112),Z6312,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3207,(R Z7171 u71 71),Z3207,Z3207⟩⟩,⟨⟨Z1036,Z5066,Z1036,Z1036⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5658,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2612 113),Z6556,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3437,Z7542,Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3455,Z7548,(R u65 Z23 65)⟩,⟨Z1041,Z5072,Z1041,Z1041⟩,⟨Z1901,Z5671,Z1901,Z1901⟩,⟨Z2645,Z6602,Z2645,Z2645⟩⟩,⟨⟨Z293,Z3670,Z7817,Z293⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5258,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2064 112),Z5811,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2865,Z6800,Z2865,Z2865⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z3863,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R Z1489 u25 25),Z5394,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2255 48),Z6020,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3046 u121 121),Z7016,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z922,Z4804,Z922,Z922⟩,⟨(R u96 Z1653 96),Z5506,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2388 112),Z6321,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3223,Z7404,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3506,Z7591,(R u65 Z117 65)⟩,⟨(R Z1142 u85 85),Z5137,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u54 Z1941 54),Z5731,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨Z2676,Z6652,Z2676,Z2676⟩⟩,⟨⟨Z356,Z3757,Z356,Z356⟩,⟨(R u74 Z1347 74),Z5290,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u9 Z2096 9),Z5837,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z2949,Z6859,Z2949,Z2949⟩⟩,⟨⟨Z652,Z3886,Z652,Z652⟩,⟨(R u32 Z1533 32),Z5420,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2305,Z6080,Z2305,Z2305⟩,⟨Z3099,(R Z7081 u71 71),Z3099,Z3099⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4846,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1750,Z5543,Z1750,Z1750⟩,⟨(R u112 Z2432 112),Z6347,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3264,Z7447,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z184,Z3572,Z7619,Z184⟩,⟨Z1181,Z5187,Z1181,Z1181⟩,⟨Z1977,Z5758,Z1977,Z1977⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),Z6716,(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩⟩,⟨⟨(R u74 Z497 74),Z3799,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5324,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R Z2159 u10 10),Z5867,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2988,(R Z6888 u71 71),Z2988,Z2988⟩⟩,⟨⟨(R Z697 u10 10),Z4536,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1576 32),Z5463,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2331,(R Z6137 u71 71),Z2331,Z2331⟩,⟨(R Z3126 u53 53),(R Z7105 u71 71),(R Z3126 u53 53),(R Z3126 u53 53)⟩⟩,⟨⟨Z990,Z4900,Z990,Z990⟩,⟨(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),Z5573,(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51)⟩,⟨(R u112 Z2478 112),Z6396,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3335,Z7475,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z262,Z3635,Z7752,Z262⟩,⟨(R u96 Z1229 96),Z5220,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2027 u71 71),Z5782,(R Z2027 u71 71),(R Z2027 u71 71)⟩,⟨Z2828,(R Z6746 u71 71),Z2828,Z2828⟩⟩,⟨⟨(R u75 Z546 75),Z3829,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u96 Z1440 96),Z5372,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2189,(R Z5958 u71 71),Z2189,Z2189⟩,⟨Z3006,Z6949,Z3006,Z3006⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4767,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1627 32),Z5486,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2349 48),(R Z6164 u71 71),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3157 u121 121),(R Z7155 u71 71),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z1022,Z5007,Z1022,Z1022⟩,⟨Z1863,Z5621,Z1863,Z1863⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z6444,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,⟨Z3392,Z7499,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3462,Z7553,(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5093,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1911,Z5694,Z1911,Z1911⟩,⟨(R (R Z2649 u50 50) u51 51),Z6616,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z297,Z3703,Z7822,Z297⟩,⟨(R (R Z1328 u10 10) u25 25),Z5263,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R u112 Z2071 112),Z5815,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2885,Z6805,Z2885,Z2885⟩⟩,⟨⟨(R u9 Z619 9),Z3869,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u89 Z1504 89),Z5404,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2269 112),(R Z6030 u71 71),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3051 u121 121),Z7026,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z927,Z4811,Z927,Z927⟩,⟨(R u96 Z1657 96),Z5522,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2404 48),Z6326,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3234,Z7409,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z159,Z3515,Z7596,Z159⟩,⟨(R (R Z1146 u85 85) u118 118),Z5145,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1954,Z5743,Z1954,Z1954⟩,⟨Z2680,Z6668,Z2680,Z2680⟩⟩,⟨⟨Z372,Z3761,Z372,Z372⟩,⟨(R u74 Z1353 74),Z5305,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2110,Z5849,Z2110,Z2110⟩,⟨Z2956,Z6865,Z2956,Z2956⟩⟩,⟨⟨Z660,Z4196,Z660,Z660⟩,⟨(R u96 Z1547 96),Z5426,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2312,Z6094,Z2312,Z2312⟩,⟨Z3104,(R Z7088 u71 71),Z3104,Z3104⟩⟩,⟨⟨Z968,Z4856,Z968,Z968⟩,⟨Z1756,Z5555,Z1756,Z1756⟩,⟨(R u112 Z2437 112),Z6362,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7452,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z188,Z3594,Z7627,Z188⟩,⟨(R (R Z1197 u71 71) u85 85),Z5193,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u35 Z1989 35),Z5765,(R u35 Z1989 35),(R u35 Z1989 35)⟩,⟨Z2797,Z6725,Z2797,Z2797⟩⟩,⟨⟨(R u74 Z501 74),Z3813,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5336,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨(R u74 Z2166 74),Z5871,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2992,(R Z6898 u71 71),Z2992,Z2992⟩⟩,⟨⟨(R u74 Z714 74),Z4720,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1580 32),Z5470,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2336,(R Z6142 u71 71),Z2336,Z2336⟩,⟨Z3133,(R Z7131 u71 71),Z3133,Z3133⟩⟩,⟨⟨Z999,Z4910,Z999,Z999⟩,⟨(R u35 Z1821 35),Z5577,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u112 Z2482 112),Z6412,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3351,Z7483,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3642,Z7763,(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1238 96),Z5225,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2032 48),Z5787,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2833,Z6783,Z2833,Z2833⟩⟩,⟨⟨(R u75 Z556 75),Z3842,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u96 Z1450 96),Z5376,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2212 u11 11),Z5972,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3015,Z6957,Z3015,Z3015⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4774,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1636 32),Z5494,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2360 48),Z6296,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u54 Z3166 54),(R Z7160 u71 71),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z1027,Z5056,Z1027,Z1027⟩,⟨(R Z1867 u99 99),Z5630,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u113 Z2556 113),Z6538,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3397,Z7525,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3491,Z7561,(R u65 Z65 65)⟩,⟨(R u54 (R u21 Z1099 21) 54),Z5103,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨Z1920,Z5706,Z1920,Z1920⟩,⟨Z2659,Z6628,Z2659,Z2659⟩⟩,⟨⟨Z309,Z3712,Z7831,Z309⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5267,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨Z2083,Z5825,Z2083,Z2083⟩,⟨(R u49 Z2895 49),Z6812,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u9 Z625 9),Z3874,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R Z1516 u85 85),Z5410,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2279 112),Z6050,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3060,(R Z7069 u71 71),Z3060,Z3060⟩⟩,⟨⟨(R Z931 u81 81),Z4817,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5529,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2409 48),Z6338,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3249,Z7416,Z3249,Z3249⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3522,Z7609,(R (R Z165 u2 2) u3 3)⟩,⟨(R u21 Z1159 21),Z5164,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1963,Z5747,Z1963,Z1963⟩,⟨(R (R Z2731 u85 85) u118 118),Z6696,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩⟩,⟨⟨Z391,Z3765,Z391,Z391⟩,⟨(R (R Z1381 u11 11) u25 25),Z5309,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨(R (R Z2135 u73 73) u121 121),Z5859,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2965,Z6871,Z2965,Z2965⟩⟩,⟨⟨(R Z667 u73 73),Z4224,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1557 96),Z5430,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2317,(R Z6110 u71 71),Z2317,Z2317⟩,⟨Z3109,(R Z7093 u71 71),Z3109,Z3109⟩⟩,⟨⟨Z972,Z4868,Z972,Z972⟩,⟨Z1760,Z5561,Z1760,Z1760⟩,⟨(R u48 Z2467 48),Z6371,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7465,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z192,Z3615,Z7631,Z192⟩,⟨(R u32 Z1203 32),Z5205,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u35 Z1995 35),Z5771,(R u35 Z1995 35),(R u35 Z1995 35)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6734 u71 71),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z3820,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u32 Z1419 32),Z5359,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2170,Z5922,Z2170,Z2170⟩,⟨(R Z2996 u121 121),Z6936,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z738,Z4751,Z738,Z738⟩,⟨(R u96 Z1600 96),Z5476,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2341,(R Z6148 u71 71),Z2341,Z2341⟩,⟨Z3141,(R Z7136 u71 71),Z3141,Z3141⟩⟩,⟨⟨Z1005,Z4926,Z1005,Z1005⟩,⟨(R u35 Z1828 35),Z5582,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u112 Z2487 112),Z6424,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3372,Z7487,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z277,Z3649,Z7800,Z277⟩,⟨(R u96 Z1245 96),Z5231,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2041 48),Z5794,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2837,Z6789,Z2837,Z2837⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z3852,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u96 Z1458 96),Z5380,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u75 Z2228 75),Z5992,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R Z3023 u51 51),Z6964,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z883,Z4779,Z883,Z883⟩,⟨(R u96 Z1645 96),Z5498,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2364 48),Z6309,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3181,(R Z7168 u71 71),Z3181,Z3181⟩⟩,⟨⟨Z1031,Z5061,Z1031,Z1031⟩,⟨Z1871,Z5648,Z1871,Z1871⟩,⟨(R u113 Z2602 113),Z6546,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3433,Z7530,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3500,Z7565,(R u74 (R u65 Z69 65) 74)⟩,⟨(R u54 (R u21 Z1105 21) 54),Z5109,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨(R u54 Z1930 54),Z5714,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2671,Z6639,Z2671,Z2671⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3733,Z7850,(R (R Z323 u3 3) u5 5)⟩,⟨(R u89 Z1340 89),Z5284,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2089,Z5833,Z2089,Z2089⟩,⟨(R u49 Z2907 49),Z6841,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z634,Z3880,Z634,Z634⟩,⟨(R u32 Z1523 32),Z5415,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2287 112),Z6070,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3077,(R Z7076 u71 71),Z3077,Z3077⟩⟩,⟨⟨Z936,Z4824,Z936,Z936⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5537,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2428 112),Z6343,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3258,Z7421,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z175,Z3540,Z7614,Z175⟩,⟨(R u21 Z1163 21),Z5183,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R Z1973 u118 118),Z5751,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u54 Z2754 54),Z6707,(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨(R Z404 u71 71),Z3773,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5313,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨Z2144,Z5863,Z2144,Z2144⟩,⟨(R Z2971 u50 50),Z6882,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z679,Z4316,Z679,Z679⟩,⟨(R u96 Z1561 96),Z5455,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2327,(R Z6118 u71 71),Z2327,Z2327⟩,⟨Z3117,(R Z7100 u71 71),Z3117,Z3117⟩⟩,⟨⟨(R Z985 u81 81),Z4879,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u35 Z1770 35),Z5565,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u112 Z2474 112),Z6376,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3326,Z7470,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3619,Z7747,(R u65 Z238 65)⟩,⟨(R u32 Z1215 32),Z5212,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2017,Z5778,Z2017,Z2017⟩,⟨Z2821,(R Z6741 u71 71),Z2821,Z2821⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z3824,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1426 32),Z5368,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2178 74),Z5951,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3000,Z6942,Z3000,Z3000⟩⟩,⟨⟨Z748,Z4757,Z748,Z748⟩,⟨(R u96 Z1604 96),Z5480,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2345,(R Z6160 u71 71),Z2345,Z2345⟩,⟨(R Z3152 u121 121),(R Z7149 u71 71),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z1017,Z4960,Z1017,Z1017⟩,⟨Z1857,Z5586,Z1857,Z1857⟩,⟨(R u113 Z2509 113),Z6435,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3384,Z7494,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z287,Z3661,Z7805,Z287⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5248,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u48 Z2048 48),Z5803,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u54 Z2841 54),Z6793,(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨Z565,Z3859,Z565,Z565⟩,⟨Z1476,Z5388,Z1476,Z1476⟩,⟨Z2242,Z6006,Z2242,Z2242⟩,⟨Z3034,Z6970,Z3034,Z3034⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4796,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1649 96),Z5502,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2378 112),Z6317,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R Z3208 u118 118),(R Z7172 u71 71),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z1037,Z5068,Z1037,Z1037⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5659,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2614 113),Z6558,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3439,Z7543,Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3456,Z7549,(R u65 Z24 65)⟩,⟨(R u21 Z1044 21),Z5073,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1905,Z5679,Z1905,Z1905⟩,⟨Z2646,Z6604,Z2646,Z2646⟩⟩,⟨⟨Z294,Z3684,Z7819,Z294⟩,⟨Z1307,Z5259,Z1307,Z1307⟩,⟨(R u112 Z2065 112),Z5812,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2872,Z6802,Z2872,Z2872⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z3864,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u89 Z1498 89),Z5395,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2259 48),Z6024,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3047 u121 121),Z7018,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z923,Z4805,Z923,Z923⟩,⟨(R u96 Z1654 96),Z5507,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2389 112),Z6322,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3225,Z7405,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3510,Z7593,(R u75 (R u65 Z128 65) 75)⟩,⟨(R (R Z1143 u85 85) u118 118),Z5140,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u54 Z1943 54),Z5733,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2677,Z6658,Z2677,Z2677⟩⟩,⟨⟨Z357,Z3758,Z357,Z357⟩,⟨Z1348,Z5291,Z1348,Z1348⟩,⟨(R u9 Z2099 9),Z5845,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z2950,Z6860,Z2950,Z2950⟩⟩,⟨⟨Z653,Z3984,Z653,Z653⟩,⟨(R u32 Z1534 32),Z5422,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2306,Z6086,Z2306,Z2306⟩,⟨Z3100,(R Z7082 u71 71),Z3100,Z3100⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4848,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1751,Z5547,Z1751,Z1751⟩,⟨(R u112 Z2433 112),Z6348,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7449,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z185,Z3589,Z7620,Z185⟩,⟨Z1192,Z5188,Z1192,Z1192⟩,⟨(R u35 Z1978 35),Z5759,(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨Z2787,Z6718,Z2787,Z2787⟩⟩,⟨⟨(R u74 Z498 74),Z3800,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u89 Z1399 89),Z5328,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R Z2162 u10 10),Z5868,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2989,(R Z6891 u71 71),Z2989,Z2989⟩⟩,⟨⟨(R u74 Z702 74),Z4640,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1577 32),Z5464,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2332,(R Z6138 u71 71),Z2332,Z2332⟩,⟨(R Z3127 u53 53),(R Z7106 u71 71),(R Z3127 u53 53),(R Z3127 u53 53)⟩⟩,⟨⟨Z991,Z4902,Z991,Z991⟩,⟨Z1818,Z5574,Z1818,Z1818⟩,⟨(R u112 Z2479 112),Z6398,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3337,Z7476,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z263,Z3637,Z7753,Z263⟩,⟨(R u96 Z1232 96),Z5222,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2028 u71 71) u99 99),Z5784,(R (R Z2028 u71 71) u99 99),(R (R Z2028 u71 71) u99 99)⟩,⟨Z2830,(R Z6747 u71 71),Z2830,Z2830⟩⟩,⟨⟨(R u75 Z547 75),Z3830,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u96 Z1444 96),Z5373,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u35 Z2197 35),(R Z5960 u71 71),(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨Z3009,Z6952,Z3009,Z3009⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4769,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1628 32),Z5487,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2350 48),(R Z6166 u71 71),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3158,(R Z7156 u71 71),Z3158,Z3158⟩⟩,⟨⟨Z1023,Z5028,Z1023,Z1023⟩,⟨Z1864,Z5622,Z1864,Z1864⟩,⟨(R u113 Z2550 113),Z6446,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3393,Z7500,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3465,Z7554,(R u65 Z62 65)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5097,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1912,Z5702,Z1912,Z1912⟩,⟨(R (R Z2650 u50 50) u51 51),Z6620,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z298,Z3704,Z7827,Z298⟩,⟨(R (R Z1330 u10 10) u25 25),Z5264,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u112 Z2073 112),Z5816,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2887 u118 118),Z6808,(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z621,Z3870,Z621,Z621⟩,⟨(R u89 Z1505 89),Z5405,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2273 112),(R Z6032 u71 71),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3052,Z7033,Z3052,Z3052⟩⟩,⟨⟨Z928,Z4812,Z928,Z928⟩,⟨(R u96 Z1658 96),Z5523,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2405 48),Z6328,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3235,Z7410,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z160,Z3517,Z7605,Z160⟩,⟨(R Z1147 u118 118),Z5146,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1955,Z5744,Z1955,Z1955⟩,⟨(R u113 Z2718 113),Z6672,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z377,Z3762,Z377,Z377⟩,⟨Z1360,Z5306,Z1360,Z1360⟩,⟨(R Z2130 u121 121),Z5850,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2958,Z6866,Z2958,Z2958⟩⟩,⟨⟨Z664,Z4200,Z664,Z664⟩,⟨(R u96 Z1548 96),Z5427,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2313,Z6096,Z2313,Z2313⟩,⟨Z3105,(R Z7089 u71 71),Z3105,Z3105⟩⟩,⟨⟨Z969,Z4858,Z969,Z969⟩,⟨Z1757,Z5557,Z1757,Z1757⟩,⟨(R u48 Z2457 48),Z6364,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7461,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z189,Z3595,Z7628,Z189⟩,⟨(R (R Z1198 u71 71) u85 85),Z5196,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u35 Z1990 35),Z5767,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨Z2807,Z6727,Z2807,Z2807⟩⟩,⟨⟨(R u74 Z502 74),Z3816,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u75 Z1405 75),Z5337,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2167,Z5872,Z2167,Z2167⟩,⟨(R Z2993 u121 121),(R Z6900 u71 71),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R u74 Z715 74),Z4728,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1581 32),Z5471,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2338,(R Z6144 u71 71),Z2338,Z2338⟩,⟨Z3134,(R Z7133 u71 71),Z3134,Z3134⟩⟩,⟨⟨Z1001,Z4916,Z1001,Z1001⟩,⟨(R u35 Z1822 35),Z5579,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u112 Z2483 112),Z6418,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3352,Z7484,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3644,Z7764,(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1241 96),Z5227,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2035 48),Z5788,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2834,Z6785,Z2834,Z2834⟩⟩,⟨⟨(R u75 Z557 75),Z3847,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1452 96),Z5377,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2218,Z5974,Z2218,Z2218⟩,⟨Z3018,Z6958,Z3018,Z3018⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4775,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1642 32),Z5495,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2361 48),Z6297,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u54 Z3167 54),(R Z7161 u71 71),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z1028,Z5058,Z1028,Z1028⟩,⟨(R Z1868 u99 99),Z5634,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u113 Z2557 113),Z6540,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3399,Z7527,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3495,Z7562,(R u74 (R u65 Z66 65) 74)⟩,⟨(R u21 Z1101 21),Z5104,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1922,Z5707,Z1922,Z1922⟩,⟨Z2663,Z6630,Z2663,Z2663⟩⟩,⟨⟨Z310,Z3713,Z7832,Z310⟩,⟨(R u89 Z1337 89),Z5269,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2084,Z5827,Z2084,Z2084⟩,⟨(R u49 Z2898 49),Z6815,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z628,Z3875,Z628,Z628⟩,⟨(R u32 Z1520 32),Z5411,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2280 112),Z6052,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3061,(R Z7072 u71 71),Z3061,Z3061⟩⟩,⟨⟨(R Z932 u81 81),Z4818,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1712,Z5533,Z1712,Z1712⟩,⟨(R u48 Z2410 48),Z6340,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3251,Z7417,Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z172,Z3524,Z7610,Z172⟩,⟨(R u21 Z1160 21),Z5167,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1968,Z5748,Z1968,Z1968⟩,⟨(R u54 Z2748 54),Z6700,(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z398,Z3767,Z398,Z398⟩,⟨(R (R Z1383 u11 11) u25 25),Z5310,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨Z2136,Z5860,Z2136,Z2136⟩,⟨(R Z2967 u50 50),Z6872,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨(R Z669 u73 73),Z4236,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1558 96),Z5445,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2318,(R Z6112 u71 71),Z2318,Z2318⟩,⟨Z3111,(R Z7094 u71 71),Z3111,Z3111⟩⟩,⟨⟨Z979,Z4870,Z979,Z979⟩,⟨Z1761,Z5562,Z1761,Z1761⟩,⟨(R u48 Z2471 48),Z6372,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3318,Z7466,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z193,Z3616,Z7632,Z193⟩,⟨(R u32 Z1206 32),Z5208,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u35 Z1996 35),Z5772,(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6735 u71 71),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z3821,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u32 Z1420 32),Z5360,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2171 74),Z5930,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R Z2997 u121 121),Z6938,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z739,Z4753,Z739,Z739⟩,⟨(R u96 Z1601 96),Z5477,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2342,(R Z6154 u71 71),Z2342,Z2342⟩,⟨Z3146,(R Z7145 u71 71),Z3146,Z3146⟩⟩,⟨⟨Z1014,Z4932,Z1014,Z1014⟩,⟨Z1834,Z5583,Z1834,Z1834⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z6428,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,⟨Z3375,Z7488,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z281,Z3651,Z7801,Z281⟩,⟨(R u96 Z1247 96),Z5232,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2044 48),Z5798,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2838,Z6790,Z2838,Z2838⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3854,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨Z1466,Z5381,Z1466,Z1466⟩,⟨(R u75 Z2231 75),Z5998,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R Z3025 u51 51),Z6965,(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z894,Z4780,Z894,Z894⟩,⟨(R u96 Z1646 96),Z5499,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2375 112),Z6310,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R Z3205 u118 118),(R Z7169 u71 71),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z1034,Z5062,Z1034,Z1034⟩,⟨Z1873,Z5649,Z1873,Z1873⟩,⟨(R u113 Z2603 113),Z6548,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3434,Z7539,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3501,Z7566,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u54 Z1114 54),Z5110,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1931,Z5727,Z1931,Z1931⟩,⟨Z2672,Z6640,Z2672,Z2672⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3739,Z7852,(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5287,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R u9 Z2090 9),Z5834,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R u49 Z2910 49),Z6842,(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨(R u9 Z637 9),Z3881,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1530 32),Z5416,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2295,Z6072,Z2295,Z2295⟩,⟨Z3078,(R Z7078 u71 71),Z3078,Z3078⟩⟩,⟨⟨Z941,Z4825,Z941,Z941⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5538,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2429 112),Z6344,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3260,Z7422,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z177,Z3564,Z7615,Z177⟩,⟨(R u21 Z1164 21),Z5184,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z1974 u118 118),Z5752,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),Z6708,(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩⟩,⟨⟨Z405,Z3774,Z405,Z405⟩,⟨(R u89 Z1390 89),Z5318,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2150,Z5864,Z2150,Z2150⟩,⟨Z2984,Z6883,Z2984,Z2984⟩⟩,⟨⟨(R Z692 u10 10),Z4392,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1572,Z5456,Z1572,Z1572⟩,⟨Z2328,(R Z6120 u71 71),Z2328,Z2328⟩,⟨Z3118,(R Z7101 u71 71),Z3118,Z3118⟩⟩,⟨⟨(R Z986 u81 81),Z4880,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u51 51),Z5568,(R (R u35 (R Z1786 u33 33) 35) u51 51),(R (R u35 (R Z1786 u33 33) 35) u51 51)⟩,⟨(R u112 Z2475 112),Z6380,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3328,Z7471,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z244 u71 71) u85 85),Z3620,Z7748,(R (R Z244 u71 71) u85 85)⟩,⟨(R u32 Z1218 32),Z5213,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2024 u99 99),Z5779,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2822,(R Z6742 u71 71),Z2822,Z2822⟩⟩,⟨⟨(R u75 Z543 75),Z3825,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨(R u32 Z1430 32),Z5369,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2180 74),Z5954,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3002,Z6943,Z3002,Z3002⟩⟩,⟨⟨(R Z749 u11 11),Z4760,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1605 96),Z5483,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2346,(R Z6161 u71 71),Z2346,Z2346⟩,⟨(R Z3153 u121 121),(R Z7150 u71 71),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z1018,Z4967,Z1018,Z1018⟩,⟨Z1858,Z5597,Z1858,Z1858⟩,⟨(R u113 Z2511 113),Z6436,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3385,Z7495,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z288,Z3663,Z7806,Z288⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5255,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u48 Z2050 48),Z5804,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u54 Z2843 54),Z6796,(R u54 Z2843 54),(R u54 Z2843 54)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z3860,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u21 Z1481 21),Z5389,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u48 Z2248 48),Z6008,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3035,Z6994,Z3035,Z3035⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4799,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1650 96),Z5503,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2385 112),Z6318,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R Z3210 u118 118),Z7398,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z1038,Z5069,Z1038,Z1038⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5668,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2616 113),Z6560,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3451,Z7544,Z3451,Z3451⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41428 ok41428)
