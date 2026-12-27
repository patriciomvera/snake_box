import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s42263 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 115457138711704186634616894) (lf 6051207673089068548108) (lf 286731)) (node (lf 8191210140627843104910) (lf 819741997224189982) (lf 9224480056511715786868) (lf 8191210140627843104910)) (node (lf 466993) (lf 9372080983420424912926) (lf 466993) (lf 466993)) (node (lf 138003542139091) (lf 1157540562082611208) (lf 138003542139091) (lf 138003542139091))) (node (node (lf 42333143965709) (lf 3326231) (lf 134149948997646) (lf 42333143965709)) (node (lf 97318121824393) (lf 1144046255204073507) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259987013) (lf 9371756733043346669614) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105567) (lf 141298250317844) (lf 2105567) (lf 2105567))) (node (node (lf 114910844559497) (lf 3293511) (lf 84672461881366) (lf 114910844559497)) (node (lf 7583703081) (lf 7379454317788934766616) (lf 7583703081) (lf 7583703081)) (node (lf 5436465169) (lf 9150512902146787754038) (lf 5436465169) (lf 5436465169)) (node (lf 16980517037) (lf 1107975679092113444) (lf 16980517037) (lf 16980517037))) (node (node (lf 50031738724379) (lf 3375481) (lf 7748380198661611896868) (lf 50031738724379)) (node (lf 16711622837) (lf 8043618171436002656284) (lf 16711622837) (lf 16711622837)) (node (lf 48934106587159) (lf 8043744299713359953998) (lf 48934106587159) (lf 48934106587159)) (node (lf 135805995245751) (lf 6124949611188743929864) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 9597689991) (lf 2105597) (lf 91268860657676) (lf 9597689991)) (node (lf 1315075283132653602) (lf 1080956277062172707) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 2105521) (lf 9371756729744811786280) (lf 2105521) (lf 2105521)) (node (lf 6241869853) (lf 1157509776025010188) (lf 6241869853) (lf 6241869853))) (node (node (lf 774704907479523460) (lf 3359007) (lf 10066509844) (lf 774704907479523460)) (node (lf 8560118009301034107016) (lf 7526983229984559317008) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912455598217) (lf 9298086850338686091310) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990887) (lf 141304022384660) (lf 1990887) (lf 1990887))) (node (node (lf 1243039680132481045) (lf 3195219) (lf 107762206408726) (lf 1243039680132481045)) (node (lf 64324987297813) (lf 9150404799263056248856) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948497) (lf 9372062982216054931510) (lf 16174948497) (lf 16174948497)) (node (lf 1974385) (lf 13154656324) (lf 1974385) (lf 1974385))) (node (node (lf 837756402579759250) (lf 3441021) (lf 9224317882944665042980) (lf 837756402579759250)) (node (lf 138001528610971) (lf 6715371534432717832222) (lf 138001528610971) (lf 138001528610971)) (node (lf 119311441649815) (lf 9372026969911710318676) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643749955257345633878072) (lf 891787497707831304) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 1188972293469110281) (lf 3482023) (lf 738668406630416398) (lf 1188972293469110281)) (node (lf 30239724216359) (lf 963870381587218467) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377215173) (lf 8855337967672552390696) (lf 125908377215173) (lf 125908377215173)) (node (lf 1826911) (lf 1157560353560641548) (lf 1826911) (lf 1826911))) (node (node (lf 87420906365063) (lf 3326247) (lf 882796790993436692) (lf 87420906365063)) (node (lf 11879686285) (lf 8043600150440423374864) (lf 11879686285) (lf 11879686285)) (node (lf 181424653697034) (lf 9371765743541136310324) (lf 181424653697034) (lf 181424653697034)) (node (lf 15638257831) (lf 1157560354231730198) (lf 15638257831) (lf 15638257831))) (node (node (lf 118209782161559) (lf 3539297) (lf 7231862351899992031258) (lf 118209782161559)) (node (lf 11437260579666835849238) (lf 9371909843336049639448) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 8929206034056162730178) (lf 8855419042361449857082) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1675407239156768852) (lf 16778535034) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 85837127663781805736280076) (lf 900799095143424016) (lf 9224263840848648126502) (lf 85837127663781805736280076)) (node (lf 16980091067) (lf 7379508364282998194206) (lf 16980091067) (lf 16980091067)) (node (lf 9076798002144061472918) (lf 9298276037806919712880) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69827243499579) (lf 90169080578056) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 6198790635083801870468) (lf 3293455) (lf 9002704740385986658318) (lf 6198790635083801870468)) (node (lf 1035927981531652230) (lf 981897974504865827) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 118211393167559) (lf 9298140890235679752232) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587351) (lf 882794047180668942) (lf 17114587351) (lf 17114587351))) (node (node (lf 26939175854093) (lf 3408193) (lf 1107993268392067092) (lf 26939175854093)) (node (lf 3154436111) (lf 6198808653873847435288) (lf 3154436111) (lf 3154436111)) (node (lf 663631) (lf 9372026952319524274228) (lf 663631) (lf 663631)) (node (lf 128108608430249) (lf 1107974029354909722) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 84628054252200188107210772) (lf 3309935) (lf 127553684439066) (lf 84628054252200188107210772)) (node (lf 1515577) (lf 6641584557038233780252) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632852) (lf 8855401035659521736776) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 1157562556476244038) (lf 2023543) (lf 2023543))) (node (node (lf 52231030431771) (lf 963853888912646168) (lf 137452242026566) (lf 52231030431771)) (node (lf 12819325111) (lf 7896134291938117009438) (lf 12819325111) (lf 12819325111)) (node (lf 14564368537) (lf 725162012505718792) (lf 14564368537) (lf 14564368537)) (node (lf 68727732084797) (lf 9076743914961557405704) (lf 68727732084797) (lf 68727732084797))))) (node (node (node (node (lf 1597573) (lf 140204310257855) (lf 6125012663782550487052) (lf 1597573)) (node (lf 270365) (lf 981871586225446942) (lf 270365) (lf 270365)) (node (lf 1564857) (lf 7379481348182792060968) (lf 1564857) (lf 1564857)) (node (lf 122610245066907) (lf 1157559253780561928) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 9887797112474236461066) (lf 3490073) (lf 7748524301755060109326) (lf 9887797112474236461066)) (node (lf 128104447402121) (lf 6198790635077291409424) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874249) (lf 9150404811357684154414) (lf 57729796874249) (lf 57729796874249)) (node (lf 2105565) (lf 2105364) (lf 2105565) (lf 2105565))) (node (node (lf 7674638256168252850312) (lf 3457353) (lf 90170020102166) (lf 7674638256168252850312)) (node (lf 11879702673) (lf 7379472332187444281368) (lf 11879702673) (lf 11879702673)) (node (lf 7583965257) (lf 8043744286519220420662) (lf 7583965257) (lf 7583965257)) (node (lf 138554573095116) (lf 11141390374) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 50031738707979) (lf 3473785) (lf 108862657576996) (lf 50031738707979)) (node (lf 9150418326558640242840) (lf 9150539909450900865052) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 52232641470487) (lf 9371909873022863589454) (lf 52232641470487) (lf 52232641470487)) (node (lf 9372063017957968363734) (lf 5682236760618164142088) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 10134610055) (lf 3187075) (lf 8560036924712169029644) (lf 10134610055)) (node (lf 95119098552453) (lf 963864884028997667) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630403) (lf 9150404808059149271080) (lf 1630403) (lf 1630403)) (node (lf 6241755165) (lf 1157516373094875148) (lf 6241755165) (lf 6241755165))) (node (node (lf 918828892453707908) (lf 3522847) (lf 747682203089190932) (lf 918828892453707908)) (node (lf 1425580) (lf 6715371526736136437776) (lf 1425580) (lf 1425580)) (node (lf 8560262142083443769540) (lf 8855419035764380090414) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908965) (lf 747686058896179222) (lf 1908965) (lf 1908965))) (node (node (lf 47830836387863) (lf 3342675) (lf 134150485868566) (lf 47830836387863)) (node (lf 134702859460773) (lf 7527172385566955733016) (lf 134702859460773) (lf 134702859460773)) (node (lf 185823237144659) (lf 9150485882748046737466) (lf 185823237144659) (lf 185823237144659)) (node (lf 16577896691) (lf 13288611910) (lf 16577896691) (lf 16577896691))) (node (node (lf 981886983952621714) (lf 3359103) (lf 107763280150566) (lf 981886983952621714)) (node (lf 4094124085) (lf 8043537107742221467678) (lf 4094124085) (lf 4094124085)) (node (lf 122609976631447) (lf 9298140915524447191126) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775456441) (lf 1125974681820758024) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 110510650499207) (lf 3178761) (lf 945833992576466958) (lf 110510650499207)) (node (lf 100617059377319) (lf 1144014369366392867) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412670172896167502018) (lf 9298077839840896450600) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6376087583) (lf 141296773791758) (lf 6376087583) (lf 6376087583))) (node (node (lf 113810124972175) (lf 3391789) (lf 1107976775717404692) (lf 113810124972175)) (node (lf 1417381) (lf 7822320286348798918672) (lf 1417381) (lf 1417381)) (node (lf 5167947789) (lf 9150485879449511854132) (lf 5167947789) (lf 5167947789)) (node (lf 1108013067185733798) (lf 1157516374034399258) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 118208171532423) (lf 3260771) (lf 9002749782979330211866) (lf 118208171532423)) (node (lf 135802102669479) (lf 9298239960631389061144) (lf 135802102669479) (lf 135802102669479)) (node (lf 8929206034056095482002) (lf 9150666026733141884986) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 134706483601589) (lf 1044942876494856260) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 121508719730843) (lf 1116971880478433296) (lf 9224416963235979001894) (lf 121508719730843)) (node (lf 12684992669) (lf 6863008537417445982238) (lf 12684992669) (lf 12684992669)) (node (lf 5973401625) (lf 88520082333708) (lf 5973401625) (lf 5973401625)) (node (lf 1702429936633724986) (lf 8560036922513145774088) (lf 1702429936633724986) (lf 1702429936633724986)))) (node (node (node (lf 7379454317793767399558) (lf 3457297) (lf 7305649321597894688782) (lf 7379454317793767399558)) (node (lf 57727112241189) (lf 1135020368882270286) (lf 57727112241189) (lf 57727112241189)) (node (lf 118210990497927) (lf 9298275998224501112872) (lf 118210990497927) (lf 118210990497927)) (node (lf 17114587295) (lf 945844441963970574) (lf 17114587295) (lf 17114587295))) (node (node (lf 82208726765350394861289480) (lf 3522881) (lf 1098987168514752532) (lf 82208726765350394861289480)) (node (lf 12819226791) (lf 7895909108658213191704) (lf 12819226791) (lf 12819226791)) (node (lf 647183) (lf 7896044233139708969014) (lf 647183) (lf 647183)) (node (lf 136905372803273) (lf 1157516374705487908) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 119307280507017) (lf 3457393) (lf 7748515301152875118618) (lf 119307280507017)) (node (lf 3825639465) (lf 9371702679952213475356) (lf 3825639465) (lf 3825639465)) (node (lf 121510330785989) (lf 9298140907827865796680) (lf 121510330785989) (lf 121510330785989)) (node (lf 69826975031351) (lf 1157560358258262098) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 86441664234464075638292494) (lf 774704900767768604) (lf 137453047332946) (lf 86441664234464075638292494)) (node (lf 12819292335) (lf 9371873817837565493278) (lf 12819292335) (lf 12819292335)) (node (lf 1794139) (lf 1157515273314795528) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227422780) (lf 6124958620587021942796) (lf 14020102025499227422780) (lf 14020102025499227422780))))) (node (node (node (node (lf 106662426886276) (lf 1153061709118423230) (lf 7748326142271943819276) (lf 106662426886276)) (node (lf 1319069) (lf 1134993975837745182) (lf 1319069) (lf 1319069)) (node (lf 1548473) (lf 9150368779262130241576) (lf 1548473) (lf 1548473)) (node (lf 999920078253867162) (lf 1157562552315494408) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 95117487743109) (lf 3277083) (lf 8560235084195285319694) (lf 95117487743109)) (node (lf 128104447385737) (lf 8043465042451602014224) (lf 128104447385737) (lf 128104447385737)) (node (lf 119310502125765) (lf 8855337970971087274030) (lf 119310502125765) (lf 119310502125765)) (node (lf 1777825) (lf 141300398063636) (lf 1777825) (lf 1777825))) (node (node (lf 14161240211) (lf 3195211) (lf 9076536757075279380502) (lf 14161240211)) (node (lf 16174686381) (lf 7379508360984463310872) (lf 16174686381) (lf 16174686381)) (node (lf 14027448521) (lf 9371909859828724056118) (lf 14027448521) (lf 14027448521)) (node (lf 138553767592108) (lf 891803996489564198) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 87421711769747) (lf 3219847) (lf 135250937036836) (lf 87421711769747)) (node (lf 1414197357364871227) (lf 9150566931048665137180) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 65427317907527) (lf 9371927887421373104206) (lf 65427317907527) (lf 65427317907527)) (node (lf 9372063017957162926262) (lf 7305550239107557474312) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 13355901063) (lf 3252619) (lf 108861046964236) (lf 13355901063)) (node (lf 99517413499013) (lf 963865983540641827) (lf 99517413499013) (lf 99517413499013)) (node (lf 1459212463857270853) (lf 8043618178033072422952) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16980353243) (lf 1157532865769537548) (lf 16980353243) (lf 16980353243))) (node (node (lf 25840603766799) (lf 3260709) (lf 1044919782924828692) (lf 25840603766799)) (node (lf 26941055082509) (lf 9371720687753653223440) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443769480) (lf 9150666020136072118318) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 2007269) (lf 882794047717539862) (lf 2007269) (lf 2007269))) (node (node (lf 1252047979033067543) (lf 3359067) (lf 9076680872263355498518) (lf 1252047979033067543)) (node (lf 134152768102564) (lf 9298059816646293913624) (lf 134152768102564) (lf 134152768102564)) (node (lf 133605092925651) (lf 8043708259921224646714) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880275) (lf 14093918290) (lf 16577880275) (lf 16577880275))) (node (node (lf 51129237069845) (lf 107212987195422) (lf 134151559610406) (lf 51129237069845)) (node (lf 4094074909) (lf 8043555122140730982430) (lf 4094074909) (lf 4094074909)) (node (lf 135804653068487) (lf 9372062999808240975958) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445854497302812360920) (lf 7748308125674411048968) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 110510650499205) (lf 3326217) (lf 6051207674188580175886) (lf 110510650499205)) (node (lf 127004935774343) (lf 981891933633462330) (lf 127004935774343) (lf 127004935774343)) (node (lf 8412670172895966150788) (lf 9298086847040151207976) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8523604047) (lf 1157509776159227918) (lf 8523604047) (lf 8523604047))) (node (node (lf 113811198697607) (lf 3391797) (lf 14093533204) (lf 113811198697607)) (node (lf 11879686309) (lf 9298059812248247402512) (lf 11879686309) (lf 11879686309)) (node (lf 14027432077) (lf 8855364995867386429492) (lf 14027432077) (lf 14027432077)) (node (lf 62129453998121) (lf 17248239642) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7895918115861830975622) (lf 3211625) (lf 7231871359099246788634) (lf 7895918115861830975622)) (node (lf 135802505322647) (lf 6346391615862070296604) (lf 135802505322647) (lf 135802505322647)) (node (lf 51132995625029) (lf 9372062984415078187066) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664330421) (lf 1107993271278157892) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8117414157133615939724) (lf 756688302966595608) (lf 127556503011396) (lf 8117414157133615939724)) (node (lf 4228341807) (lf 8855256897381701435422) (lf 4228341807) (lf 4228341807)) (node (lf 5973286937) (lf 141301337702433) (lf 5973286937) (lf 5973286937)) (node (lf 139105067032763) (lf 108860778528776) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 106507) (lf 3277077) (lf 91268994875406) (lf 106507)) (node (lf 57727649128457) (lf 1117010363385823267) (lf 57727649128457) (lf 57727649128457)) (node (lf 8486466157489772093634) (lf 8043618180232095678508) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 761945) (lf 1157559254183215118) (lf 761945) (lf 761945))) (node (node (lf 82209907429036952849055752) (lf 3227973) (lf 1098993765584617492) (lf 82209907429036952849055752)) (node (lf 855780697969049742) (lf 7379409281792660979736) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122609439662223) (lf 7896107283534492270646) (lf 122609439662223) (lf 122609439662223)) (node (lf 9150666052579048063176) (lf 17248321572) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 972878685320454294) (lf 3178869) (lf 7748524308352129875994) (lf 972878685320454294)) (node (lf 8120639529) (lf 7600869292068403839004) (lf 8120639529) (lf 8120639529)) (node (lf 9003002018649834406084) (lf 9298276015816687157320) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1684415537855774774) (lf 1157560359734657128) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 87421577519247) (lf 918841536836894748) (lf 135256305746036) (lf 87421577519247)) (node (lf 17114325167) (lf 9371909846634584522782) (lf 17114325167) (lf 17114325167)) (node (lf 67626341195859) (lf 10805641224) (lf 67626341195859) (lf 67626341195859)) (node (lf 16980599005) (lf 9395404812) (lf 16980599005) (lf 16980599005))))) (node (node (node (node (lf 11074117765) (lf 1056893) (lf 6125057699778824273932) (lf 11074117765)) (node (lf 319523) (lf 927833887449874467) (lf 319523) (lf 319523)) (node (lf 1515697) (lf 7527082322370501181480) (lf 1515697) (lf 1515697)) (node (lf 1126021967331868826) (lf 141296639574028) (lf 1126021967331868826) (lf 1126021967331868826))) (node (node (lf 95118293049477) (lf 3391773) (lf 9076897040647423164430) (lf 95118293049477)) (node (lf 8560118009301034123428) (lf 9371648630159615164432) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107668906183) (lf 7896134300734210031662) (lf 128107668906183) (lf 128107668906183)) (node (lf 2900002) (lf 141301337702420) (lf 2900002) (lf 2900002))) (node (node (lf 46732801155093) (lf 3342667) (lf 7305658333195195957270) (lf 46732801155093)) (node (lf 8855234388183685070992) (lf 7379517368183718068248) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948557) (lf 9371927874227233570870) (lf 16174948557) (lf 16174948557)) (node (lf 8523472943) (lf 1157552658723962918) (lf 8523472943) (lf 8523472943))) (node (node (lf 120407060603027) (lf 3342715) (lf 7748524313849688014884) (lf 120407060603027)) (node (lf 16845873339) (lf 9372026939125384740892) (lf 16845873339) (lf 16845873339)) (node (lf 119311441748167) (lf 9372062995410194464846) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445950943320) (lf 693629111150739464) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 22541666230281) (lf 3326211) (lf 135249326424076) (lf 22541666230281)) (node (lf 1026915284316102788) (lf 981891933230809140) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 178126521466949) (lf 9371783751342576058408) (lf 178126521466949) (lf 178126521466949)) (node (lf 14832803997) (lf 1044923633632083980) (lf 14832803997) (lf 14832803997))) (node (node (lf 43433863667727) (lf 3211559) (lf 747687700647411732) (lf 43433863667727)) (node (lf 1351112876781576204) (lf 7379508356586416799760) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 6107537419) (lf 9372062977818008420398) (lf 6107537419) (lf 6107537419)) (node (lf 16443547813) (lf 1044923634303172630) (lf 16443547813) (lf 16443547813))) (node (node (lf 118207768879251) (lf 3440993) (lf 9224470997635414523926) (lf 118207768879251)) (node (lf 65424767508519) (lf 8043744270026546003992) (lf 65424767508519) (lf 65424767508519)) (node (lf 133604958691475) (lf 8043735281518988918842) (lf 133604958691475) (lf 133604958691475)) (node (lf 68727597867093) (lf 16375881844) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 51131384569877) (lf 711647908310794256) (lf 7748515307749944885286) (lf 51131384569877)) (node (lf 8389107741) (lf 7600842271570151194654) (lf 8389107741) (lf 8389107741)) (node (lf 9076798002144061571270) (lf 9372026973210245202010) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056315) (lf 7305604282303086018568) (lf 2056315) (lf 2056315)))) (node (node (node (lf 92919001391241) (lf 3162383) (lf 6051225688587089690638) (lf 92919001391241)) (node (lf 819750800968704134) (lf 1144024264971190307) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1468220762757857351) (lf 8855401018067335692328) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967070927) (lf 1157516373229092878) (lf 14967070927) (lf 14967070927))) (node (node (lf 927837190414786694) (lf 3391803) (lf 16778215444) (lf 927837190414786694)) (node (lf 12684992653) (lf 9371873810140984098832) (lf 12684992653) (lf 12684992653)) (node (lf 14832738445) (lf 9150548929844295155764) (lf 14832738445) (lf 14832738445)) (node (lf 1621357445551554600) (lf 1157540563290570778) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 7896026205551422750854) (lf 3211631) (lf 9224119719063502241818) (lf 7896026205551422750854)) (node (lf 1107989974287310998) (lf 7526983236581629083676) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 64327135158293) (lf 9150512912042392404040) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298276040563618382004) (lf 1044943976006484038) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 34636696870935) (lf 900803493189935128) (lf 115462009143366) (lf 34636696870935)) (node (lf 4228309023) (lf 7600959365160463040542) (lf 4228309023) (lf 4228309023)) (node (lf 16711885015) (lf 725157614459142152) (lf 16711885015) (lf 16711885015)) (node (lf 1144052860663316666) (lf 135249057988616) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 1155085) (lf 3211543) (lf 107761669537806) (lf 1155085)) (node (lf 97318121824421) (lf 1144031966183538774) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486466157489704943750) (lf 9372026947921477763116) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 106390194915959185433296928) (lf 88520752545812) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 97316511015049) (lf 3162439) (lf 1126034055449444372) (lf 97316511015049)) (node (lf 3288703017) (lf 8043492068447412797464) (lf 3288703017) (lf 3288703017)) (node (lf 122059751022734) (lf 9371846809433940754486) (lf 122059751022734) (lf 122059751022734)) (node (lf 9150666052579047833768) (lf 1044925284308811812) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 17044376608779) (lf 3211639) (lf 9224470999834437779482) (lf 17044376608779)) (node (lf 12416639129) (lf 7379517370382741323804) (lf 12416639129) (lf 12416639129)) (node (lf 1098999269653364932) (lf 9371900864724097204300) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204444672183) (lf 1126035157578367094) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 105014031999119) (lf 1080949679992365084) (lf 9224317900536851087428) (lf 105014031999119)) (node (lf 516153) (lf 9371927861033094037534) (lf 516153) (lf 516153)) (node (lf 6107586587) (lf 1157532865501102088) (lf 6107586587) (lf 6107586587)) (node (lf 9445872513900345000124) (lf 1044912086343385100) (lf 9445872513900345000124) (lf 9445872513900345000124)))))) (node (node (node (node (node (lf 17314365450) (lf 140204578889951) (lf 6124994649384040972300) (lf 17314365450)) (node (lf 8191210140627843072142) (lf 918821190502735902) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1056825) (lf 7379472340983537303592) (lf 1056825) (lf 1056825)) (node (lf 121510733439131) (lf 1044923633363648520) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 42334217707533) (lf 3408153) (lf 135249460641806) (lf 42334217707533)) (node (lf 128104984289447) (lf 1144046259834699888) (lf 128104984289447) (lf 128104984289447)) (node (lf 40136939708425) (lf 7600878309163263246382) (lf 40136939708425) (lf 40136939708425)) (node (lf 1826977) (lf 91270269943828) (lf 1826977) (lf 1826977))) (node (node (lf 6493974569610265067656) (lf 3342663) (lf 8559982887014198624278) (lf 6493974569610265067656)) (node (lf 7583703057) (lf 7895963151853741735960) (lf 7583703057) (lf 7583703057)) (node (lf 5436448841) (lf 9298086854736732602422) (lf 5436448841) (lf 5436448841)) (node (lf 16174915757) (lf 1157560355171254308) (lf 16174915757) (lf 16174915757))) (node (node (lf 32437673615371) (lf 3408249) (lf 9002758795676143108132) (lf 32437673615371)) (node (lf 12416524441) (lf 9371783744745506291740) (lf 12416524441) (lf 12416524441)) (node (lf 65426915254343) (lf 8855401038958056620110) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204310323383) (lf 76974940848136) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 10134560903) (lf 2105593) (lf 7231871351402665394188) (lf 10134560903)) (node (lf 1315079681179164706) (lf 1116985074618007587) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 2105505) (lf 7379517376979811090472) (lf 2105505) (lf 2105505)) (node (lf 6241820749) (lf 738678858970333196) (lf 6241820749) (lf 6241820749))) (node (node (lf 918820095555379332) (lf 3408159) (lf 1107967979624251412) (lf 918820095555379332)) (node (lf 12550791341) (lf 7895918111459421437968) (lf 12550791341) (lf 12550791341)) (node (lf 128107668906181) (lf 9371873826633658515502) (lf 128107668906181) (lf 128107668906181)) (node (lf 1892547) (lf 725164212468531222) (lf 1892547) (lf 1892547))) (node (node (lf 1243039680132513813) (lf 3227987) (lf 108861718052886) (lf 1243039680132513813)) (node (lf 11363716799950966136852) (lf 9371765728147973521432) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1728595) (lf 9372080996614564446262) (lf 1728595) (lf 1728595)) (node (lf 13577380161131920359472) (lf 17248583748) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 981871590655615122) (lf 3473789) (lf 9076843009546522525732) (lf 981871590655615122)) (node (lf 16845856923) (lf 7379454321087469649950) (lf 16845856923) (lf 16845856923)) (node (lf 135804250415255) (lf 9372062998708729348180) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775554793) (lf 945830694041583624) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1188989886728896521) (lf 3514795) (lf 9529622542) (lf 1188989886728896521)) (node (lf 1324083581899038754) (lf 963877534855512118) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 117111478853765) (lf 9150485872852442087464) (lf 117111478853765) (lf 117111478853765)) (node (lf 6376087639) (lf 1125988426924900364) (lf 6376087639) (lf 6376087639))) (node (node (lf 96216999387271) (lf 3424553) (lf 891803990382395412) (lf 96216999387271)) (node (lf 1450157) (lf 9371765723749927010320) (lf 1450157) (lf 1450157)) (node (lf 181425459003402) (lf 8043618184630142189620) (lf 181425459003402) (lf 181425459003402)) (node (lf 16577781959) (lf 1157562553255018518) (lf 16577781959) (lf 16577781959))) (node (node (lf 100615985488019) (lf 3162467) (lf 7305649328194964455450) (lf 100615985488019)) (node (lf 11437512781245968597014) (lf 8855419023669752184856) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 8043744303020015894674) (lf 9150566947541339553850) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1675405039931916340) (lf 17249026170) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 85837127663781805736230924) (lf 927820693310300176) (lf 8560235097389424853030) (lf 85837127663781805736230924)) (node (lf 12685058221) (lf 7822230222052832739358) (lf 12685058221) (lf 12685058221)) (node (lf 9076798001593970114710) (lf 9372063014101892137072) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1702429936701104218) (lf 9076536749378697986056) (lf 1702429936701104218) (lf 1702429936701104218)))) (node (node (node (lf 7379382255801213173892) (lf 3375377) (lf 9076491716680959082510) (lf 7379382255801213173892)) (node (lf 1384489) (lf 981897981551394894) (lf 1384489) (lf 1384489)) (node (lf 127007486189767) (lf 9371927866530652176424) (lf 127007486189767) (lf 127007486189767)) (node (lf 14967038111) (lf 1157532865903755278) (lf 14967038111) (lf 14967038111))) (node (node (lf 44531361898509) (lf 3440961) (lf 1126007667169984532) (lf 44531361898509)) (node (lf 11879702695) (lf 6715317487938654404632) (lf 11879702695) (lf 11879702695)) (node (lf 647239) (lf 9298276004821570879540) (lf 647239) (lf 647239)) (node (lf 136904835899593) (lf 1157560354500165658) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 84628054252200188107210760) (lf 3342703) (lf 134150754304026) (lf 84628054252200188107210760)) (node (lf 3825655861) (lf 7379454319987958022172) (lf 3825655861) (lf 3825655861)) (node (lf 102762974726248130400518164) (lf 9150548940839411433544) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69827109511255) (lf 1157552661676752978) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 34636696838159) (lf 1116976278524944408) (lf 127557442535506) (lf 34636696838159)) (node (lf 12819325103) (lf 8043708244528061857822) (lf 12819325103) (lf 12819325103)) (node (lf 16711885001) (lf 1157507576733286408) (lf 16711885001) (lf 16711885001)) (node (lf 68727329235005) (lf 639588114242846732) (lf 68727329235005) (lf 68727329235005))))) (node (node (node (node (lf 1204359) (lf 1153061709118619870) (lf 84671790792716) (lf 1204359)) (node (lf 270361) (lf 981891931754414110) (lf 270361) (lf 270361)) (node (lf 1564849) (lf 7600842277067709333544) (lf 1564849) (lf 1564849)) (node (lf 138003676356763) (lf 1107974028146950152) (lf 138003676356763) (lf 138003676356763))) (node (node (lf 9887797121270329483274) (lf 3522841) (lf 8560181040999756775438) (lf 9887797121270329483274)) (node (lf 97318121808009) (lf 7379382255796850196496) (lf 97318121808009) (lf 97318121808009)) (node (lf 99135754527527676485877768) (lf 9297978763947629002798) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1810593) (lf 107756703195156) (lf 1810593) (lf 1810593))) (node (node (lf 7674638256168252833928) (lf 3490121) (lf 7305649325995941199894) (lf 7674638256168252833928)) (node (lf 16174686383) (lf 8043555118842196099096) (lf 16174686383) (lf 16174686383)) (node (lf 5436416017) (lf 8855401025763917086774) (lf 5436416017) (lf 5436416017)) (node (lf 138554573095084) (lf 17248337958) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 10404224882845128286218) (lf 3506553) (lf 115459727441956) (lf 10404224882845128286218)) (node (lf 1531963) (lf 8043744272225569259548) (lf 1531963) (lf 1531963)) (node (lf 65426781003847) (lf 8855419053356566134862) (lf 65426781003847) (lf 65426781003847)) (node (lf 9372063017957968363702) (lf 6051171642093026263048) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 11208351879) (lf 3195139) (lf 9002758782482003574796) (lf 11208351879)) (node (lf 125905692598437) (lf 981891932693938220) (lf 125905692598437) (lf 125905692598437)) (node (lf 1728707) (lf 9371765736944066543656) (lf 1728707) (lf 1728707)) (node (lf 8389369885) (lf 10805673996) (lf 8389369885) (lf 8389369885))) (node (node (lf 7527046286980976582788) (lf 3178789) (lf 10334978068) (lf 7527046286980976582788)) (node (lf 1523884) (lf 7379454313390888255504) (lf 1523884) (lf 1523884)) (node (lf 7969930299079227113608) (lf 9150566940944269787182) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443580645) (lf 1157516373765963798) (lf 16443580645) (lf 16443580645))) (node (node (lf 47832447000599) (lf 3391829) (lf 135249997512726) (lf 47832447000599)) (node (lf 103366442524836) (lf 7822320290746845429784) (lf 103366442524836) (lf 103366442524836)) (node (lf 185823505580115) (lf 9298059835337991585850) (lf 185823505580115) (lf 185823505580115)) (node (lf 16846332147) (lf 17248600134) (lf 16846332147) (lf 16846332147))) (node (node (lf 1286173) (lf 3383707) (lf 108862791794726) (lf 1286173)) (node (lf 4094124061) (lf 9371702681051725103134) (lf 4094124061) (lf 4094124061)) (node (lf 135804116164807) (lf 9371927891819419615318) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775325369) (lf 6051207670890045292552) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 110512261111943) (lf 3211529) (lf 1044913185855012878) (lf 110512261111943)) (node (lf 96218610196615) (lf 1144021519950659638) (lf 96218610196615) (lf 96218610196615)) (node (lf 7822338331541218279556) (lf 7896134297435675148328) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6376054863) (lf 725162012908371982) (lf 6376054863) (lf 6376054863))) (node (node (lf 113811198713999) (lf 3440941) (lf 1125991174495322132) (lf 113811198713999)) (node (lf 12684992653) (lf 7896107262643771342864) (lf 12684992653) (lf 12684992653)) (node (lf 12249052440094493409292) (lf 9371864822732938641460) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1908841) (lf 10335035418) (lf 1908841) (lf 1908841))) (node (node (lf 118209782210711) (lf 3309923) (lf 9076536759274302636058) (lf 118209782210711)) (node (lf 135802102669463) (lf 9372026936926361485336) (lf 135802102669463) (lf 135802102669463)) (node (lf 1744981) (lf 9298239979323086733370) (lf 1744981) (lf 1744981)) (node (lf 139104933028053) (lf 1157552660737228868) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 846764701413228684) (lf 1143993478645309456) (lf 9224480013630762303526) (lf 846764701413228684)) (node (lf 16980091053) (lf 7379517371482252951582) (lf 16980091053) (lf 16980091053)) (node (lf 8120901717) (lf 10805583892) (lf 8120901717) (lf 8120901717)) (node (lf 140204713140467) (lf 9076545756577952743432) (lf 140204713140467) (lf 140204713140467)))) (node (node (node (lf 7379454317793767399556) (lf 3490065) (lf 7748371179367729233934) (lf 7379454317793767399556)) (node (lf 57727112241161) (lf 1144027563506122787) (lf 57727112241161) (lf 57727112241161)) (node (lf 127008023109831) (lf 9372062974519473537064) (lf 127008023109831) (lf 127008023109831)) (node (lf 778333) (lf 1044923633766301710) (lf 778333) (lf 778333))) (node (node (lf 82209907356971112272592904) (lf 3547567) (lf 1107994367903711252) (lf 82209907356971112272592904)) (node (lf 11745419407) (lf 8043483061248158040088) (lf 11745419407) (lf 11745419407)) (node (lf 5302181903) (lf 8043618185729653817398) (lf 5302181903) (lf 5302181903)) (node (lf 136905372803241) (lf 11006148641) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 119309428007063) (lf 3482023) (lf 9002893898167406329882) (lf 119309428007063)) (node (lf 3825639449) (lf 9371720694350722990108) (lf 3825639449) (lf 3825639449)) (node (lf 134705007206611) (lf 9371927884122838220872) (lf 134705007206611) (lf 134705007206611)) (node (lf 1684415537923154006) (lf 1157562557281550418) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 86441664369572614550798358) (lf 819740897712562204) (lf 134155988795496) (lf 86441664369572614550798358)) (node (lf 12819292319) (lf 8043735266125826129950) (lf 12819292319) (lf 12819292319)) (node (lf 67626206978131) (lf 747686057956655112) (lf 67626206978131) (lf 67626206978131)) (node (lf 14020102025498824769596) (lf 78074720927756) (lf 14020102025498824769596) (lf 14020102025498824769596))))) (node (node (node (node (lf 9463472261) (lf 1153061708849987774) (lf 8559982881516640485388) (lf 9463472261)) (node (lf 1319065) (lf 1144001175226703902) (lf 1319065) (lf 1319065)) (node (lf 1548465) (lf 9297942731852075089960) (lf 1548465) (lf 1548465)) (node (lf 9224371956933029675162) (lf 725157614727577612) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 95118293082253) (lf 3293467) (lf 9002956941965119864846) (lf 95118293082253)) (node (lf 128104984289417) (lf 5829873768000938803216) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595147973) (lf 9150485876150976970798) (lf 128106595147973) (lf 128106595147973)) (node (lf 2105553) (lf 108862456250388) (lf 2105553) (lf 2105553))) (node (node (lf 115459056910483) (lf 3244363) (lf 9224110709665224228886) (lf 115459056910483)) (node (lf 11879653521) (lf 7822230218754297856024) (lf 11879653521) (lf 11879653521)) (node (lf 16174948559) (lf 8855419040162426601526) (lf 16174948559) (lf 16174948559)) (node (lf 8523751503) (lf 1157533967026012198) (lf 8523751503) (lf 8523751503))) (node (node (lf 102815008792731) (lf 3244411) (lf 137449960325156) (lf 102815008792731)) (node (lf 11585104751533025091610) (lf 9298140883638609985564) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 65427317907479) (lf 9150666037728258162766) (lf 65427317907479) (lf 65427317907479)) (node (lf 9372058511608756486326) (lf 8559928836122088685576) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 13356032135) (lf 3260675) (lf 115458116829196) (lf 13356032135)) (node (lf 125906229502117) (lf 900818886352863267) (lf 125906229502117) (lf 125906229502117)) (node (lf 1459212463857270853) (lf 8855274917277769089064) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832853149) (lf 1157533965281181708) (lf 14832853149) (lf 14832853149))) (node (node (lf 43432789811215) (lf 3309861) (lf 1098962979258581012) (lf 43432789811215)) (node (lf 33538124849165) (lf 6715398548333900709904) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262142083443753096) (lf 9298239972726016966702) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1876165) (lf 1157533965952270358) (lf 1876165) (lf 1876165))) (node (node (lf 1252047979033116695) (lf 3318163) (lf 7748524306153106620438) (lf 1252047979033116695)) (node (lf 134153036538020) (lf 7896134288639582126104) (lf 134153036538020) (lf 134153036538020)) (node (lf 118211795902611) (lf 9150512904345811009594) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846315731) (lf 17248698450) (lf 16846315731) (lf 16846315731))) (node (node (lf 33537051025421) (lf 113262784528419) (lf 135251071254566) (lf 33537051025421)) (node (lf 8389107765) (lf 9371720695450234617886) (lf 8389107765) (lf 8389107765)) (node (lf 122609976533143) (lf 9372081014206750490710) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445854497302812229816) (lf 9076473698983914684424) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 92919001325701) (lf 3178765) (lf 82472901722126) (lf 92919001325701)) (node (lf 100617059360903) (lf 927851479636181027) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 9371873823335123632168) (lf 1630279) (lf 1630279)) (node (lf 6375989279) (lf 738678859104550926) (lf 6375989279) (lf 6375989279))) (node (node (lf 113811198828687) (lf 3424565) (lf 15570108436) (lf 113811198828687)) (node (lf 11879686285) (lf 9371846788543219826704) (lf 11879686285) (lf 11879686285)) (node (lf 14832738501) (lf 9371873829932193398836) (lf 14832738501) (lf 14832738501)) (node (lf 66527500509225) (lf 882794047985975322) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7896026205551489900690) (lf 3309929) (lf 7305658335394219212826) (lf 7896026205551489900690)) (node (lf 135801968320663) (lf 6641539521041959993372) (lf 135801968320663) (lf 135801968320663)) (node (lf 51132995624981) (lf 9372080998813587701818) (lf 51132995624981) (lf 51132995624981)) (node (lf 134705544077493) (lf 1157560357318737988) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 990895282853224588) (lf 774702701744513048) (lf 134153572876356) (lf 990895282853224588)) (node (lf 4228341791) (lf 9150404802561591132190) (lf 4228341791) (lf 4228341791)) (node (lf 8120901657) (lf 134151224172660) (lf 8120901657) (lf 8120901657)) (node (lf 140204578660539) (lf 115457848393736) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 1812062219) (lf 3293461) (lf 7305658328797149446158) (lf 1812062219)) (node (lf 89462576903014139050622984) (lf 1135024762163740707) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 7896134315035445444742) (lf 8855419034664868462636) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 761937) (lf 1157560353694859278) (lf 761937) (lf 761937))) (node (node (lf 79724190736521) (lf 3260741) (lf 1126015363751493652) (lf 79724190736521)) (node (lf 3288719405) (lf 7600770210677578252312) (lf 3288719405) (lf 3288719405)) (node (lf 122059751022790) (lf 8043681236124437119030) (lf 122059751022790) (lf 122059751022790)) (node (lf 9150666052579048063144) (lf 882795697723179044) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7969822190145161576584) (lf 3277173) (lf 9002902905366661087258) (lf 7969822190145161576584)) (node (lf 8120639513) (lf 8043591149838238384156) (lf 8120639513) (lf 8120639513)) (node (lf 990910679573217476) (lf 9372062992111659581512) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136905775538391) (lf 1157562558757945448) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 122606218076311) (lf 927827290380066844) (lf 137455463252086) (lf 122606218076311)) (node (lf 17114325151) (lf 8855419026968287068190) (lf 17114325151) (lf 17114325151)) (node (lf 52232909905947) (lf 9127862280) (lf 52232909905947) (lf 52232909905947)) (node (lf 16980598973) (lf 882782497342128140) (lf 16980598973) (lf 16980598973))))) (node (node (node (node (lf 13221601413) (lf 1056889) (lf 90169349013516) (lf 13221601413)) (node (lf 1351717) (lf 954855485616750627) (lf 1351717) (lf 1351717)) (node (lf 1515681) (lf 7822230227550390878248) (lf 1515681) (lf 1515681)) (node (lf 6241869909) (lf 725162012774154252) (lf 6241869909) (lf 6241869909))) (node (node (lf 112710479093893) (lf 3440925) (lf 9224470993237368012814) (lf 112710479093893)) (node (lf 8560081976655523119240) (lf 6346391609265000529936) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 119310502125705) (lf 8043708253324154880046) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892581) (lf 141302814277652) (lf 1892581) (lf 1892581))) (node (node (lf 46732801187861) (lf 3391821) (lf 7748380190965030502422) (lf 46732801187861)) (node (lf 1482805) (lf 7600878297068635340824) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 9150666024534118629430) (lf 14027432081) (lf 14027432081)) (node (lf 201219084517422) (lf 1157559255793827878) (lf 201219084517422) (lf 201219084517422))) (node (node (lf 120409073885339) (lf 3375485) (lf 9002902910864219226148) (lf 120409073885339)) (node (lf 138001394393243) (lf 9298275991627431346204) (lf 138001394393243) (lf 138001394393243)) (node (lf 135804250415315) (lf 9372081009808703979598) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445950943288) (lf 747672307484491784) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 40133852274697) (lf 3350935) (lf 137448349712396) (lf 40133852274697)) (node (lf 1026919682362613892) (lf 900819985864507427) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 117111747322053) (lf 7600959370658021179432) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353229) (lf 1157552656979132428) (lf 16980353229) (lf 16980353229))) (node (node (lf 9961593097067841052682) (lf 3227943) (lf 11006148628) (lf 9961593097067841052682)) (node (lf 1351112876580175884) (lf 9371756716550672252944) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 6107553803) (lf 9372080992216517935150) (lf 6107553803) (lf 6107553803)) (node (lf 15369543845) (lf 1157552657650221078) (lf 15369543845) (lf 15369543845))) (node (node (lf 100615985504407) (lf 3473761) (lf 9224480004834669281302) (lf 100615985504407)) (node (lf 65424767508503) (lf 8855401009271242670104) (lf 65424767508503) (lf 65424767508503)) (node (lf 133605361377491) (lf 8043744288718243676218) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867061) (lf 17248977012) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 85835946946058649289785356) (lf 756683904920084496) (lf 9002893904764476096550) (lf 85835946946058649289785356)) (node (lf 12685107381) (lf 8043564129339985739806) (lf 12685107381) (lf 12685107381)) (node (lf 8191327264458147414166) (lf 9298276025712291807322) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69827377979483) (lf 8559982879317617229832) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 110511187435657) (lf 3211535) (lf 6125012664882062114830) (lf 110511187435657)) (node (lf 1035927981531660455) (lf 927853678659469347) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 179225630408775) (lf 9150548923247225389096) (lf 179225630408775) (lf 179225630408775)) (node (lf 17114587355) (lf 9529729038) (lf 17114587355) (lf 17114587355))) (node (node (lf 927837191354310790) (lf 3440955) (lf 891820483057057812) (lf 927837191354310790)) (node (lf 1433647) (lf 9372026932528314974224) (lf 1433647) (lf 1433647)) (node (lf 990906280989720716) (lf 8855419039062914973748) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1621361843598065704) (lf 1157552657918656538) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 1253401) (lf 3244399) (lf 107762474844186) (lf 1253401)) (node (lf 1107986675685179542) (lf 7895918118056491204636) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 48933972254741) (lf 9298086864632337252424) (lf 48933972254741) (lf 48933972254741)) (node (lf 9150688575524852891828) (lf 1157552660871446598) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 52228882915351) (lf 918817891967852568) (lf 127556637229126) (lf 52228882915351)) (node (lf 4228243487) (lf 7896107270340352737310) (lf 4228243487) (lf 4228243487)) (node (lf 14564384921) (lf 1157503178686709768) (lf 14564384921) (lf 14564384921)) (node (lf 1135045111048782010) (lf 137448081276936) (lf 1135045111048782010) (lf 1135045111048782010)))) (node (node (node (lf 15944059559947) (lf 3227927) (lf 108861181181966) (lf 15944059559947)) (node (lf 101716168335525) (lf 1080983764853276707) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646665) (lf 9298276000423524368428) (lf 1646665) (lf 1646665)) (node (lf 1827037) (lf 141297310679060) (lf 1827037) (lf 1827037))) (node (node (lf 114908697059465) (lf 3211591) (lf 1126035154961088532) (lf 114908697059465)) (node (lf 3288702993) (lf 6346436649659320827928) (lf 3288702993) (lf 3288702993)) (node (lf 999913480378695822) (lf 7896134305132256542774) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 9150666052578913616040) (lf 1157552658589745188) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 32437673631771) (lf 3252619) (lf 9224480007033692536858) (lf 32437673631771)) (node (lf 16711622839) (lf 7527091322972686172188) (lf 16711622839) (lf 16711622839)) (node (lf 1098999269854716100) (lf 9372026965513663807564) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 136905775440087) (lf 1157562559697469558) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 122606218043535) (lf 1116978477548199964) (lf 9076843028238220197958) (lf 122606218043535)) (node (lf 516145) (lf 9372026940224896368670) (lf 516145) (lf 516145)) (node (lf 67626072694811) (lf 891801246032773128) (lf 67626072694811) (lf 67626072694811)) (node (lf 2089087) (lf 1098955282677137420) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 1106053) (lf 140204578889919) (lf 82472767504396) (lf 1106053)) (node (lf 1318945) (lf 927828389891694622) (lf 1318945) (lf 1318945)) (node (lf 96718788214909369626001440) (lf 8043555127638289121320) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003542139035) (lf 1157552656710696968) (lf 138003542139035) (lf 138003542139035))) (node (node (lf 42334217805837) (lf 3424537) (lf 137448483930126) (lf 42334217805837)) (node (lf 101716168335497) (lf 1144050653250650147) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259986953) (lf 7822239238048180518958) (lf 57729259986953) (lf 57729259986953)) (node (lf 1810649) (lf 141298384551956) (lf 1810649) (lf 1810649))) (node (node (lf 7674566190327676371080) (lf 3375433) (lf 9002704744784033169430) (lf 7674566190327676371080)) (node (lf 11879702701) (lf 8043537104443686584344) (lf 11879702701) (lf 11879702701)) (node (lf 7583965261) (lf 8855392018564662329398) (lf 7583965261) (lf 7583965261)) (node (lf 16980418733) (lf 1125990077601628196) (lf 16980418733) (lf 16980418733))) (node (node (lf 50029859659787) (lf 3424633) (lf 9224119724561060380708) (lf 50029859659787)) (node (lf 16711622825) (lf 7896125283639350624284) (lf 16711622825) (lf 16711622825)) (node (lf 52232641470535) (lf 9150548944137946316878) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204310192311) (lf 9224002615577585745928) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 11208302727) (lf 2105585) (lf 7305658327697637818380) (lf 11208302727)) (node (lf 1315079681447600162) (lf 1144006672784883747) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 9445588753034933305504) (lf 7896026211044618059816) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241820701) (lf 1157515273583230988) (lf 6241820701) (lf 6241820701))) (node (node (lf 918828891648401540) (lf 3440927) (lf 1125982378402168852) (lf 918828891648401540)) (node (lf 12483674284) (lf 8043492064049366286352) (lf 12483674284) (lf 12483674284)) (node (lf 128106595131529) (lf 9150548926545760272430) (lf 128106595131529) (lf 128106595131529)) (node (lf 1990851) (lf 738678859641421846) (lf 1990851) (lf 1990851))) (node (node (lf 1237015) (lf 3277139) (lf 115458787917846) (lf 1237015)) (node (lf 93091568025198314593222676) (lf 7379535382582227583000) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 50033618231379) (lf 8043681238323460374586) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175145137) (lf 13288128545) (lf 16175145137) (lf 16175145137))) (node (node (lf 981886983952629915) (lf 3506557) (lf 9224416962136467374116) (lf 981886983952629915)) (node (lf 1126004373065261210) (lf 7600815249972386922526) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 122609976631495) (lf 9372081013107238862932) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775554777) (lf 1044909887320129544) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 1188989886728962057) (lf 3547567) (lf 882783596853755918) (lf 1188989886728962057)) (node (lf 1324087979945549858) (lf 1080963973643681827) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 125907571875973) (lf 9371846801737359360040) (lf 125907571875973) (lf 125907571875973)) (node (lf 6376087631) (lf 1157562552583929868) (lf 6376087631) (lf 6376087631))) (node (node (lf 113809185431687) (lf 3457321) (lf 945847186716147732) (lf 113809185431687)) (node (lf 12684992677) (lf 8043618164838932889616) (lf 12684992677) (lf 12684992677)) (node (lf 181425459019786) (lf 7822320306140008218676) (lf 181425459019786) (lf 181425459019786)) (node (lf 16577781927) (lf 738678859909857306) (lf 16577781927) (lf 16577781927))) (node (node (lf 118208171532435) (lf 3195235) (lf 7748371185964799000602) (lf 118208171532435)) (node (lf 93696104730989123407757334) (lf 9150566928849641881624) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8929188018558074372242) (lf 9298140900131284402234) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1675407238955171892) (lf 1157533969039278148) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 103914386186381) (lf 954842291477176336) (lf 9002956955159259398182) (lf 103914386186381)) (node (lf 12685058205) (lf 8043591150937750011934) (lf 12685058205) (lf 12685058205)) (node (lf 5973401673) (lf 9372081028500401651824) (lf 5973401673) (lf 5973401673)) (node (lf 1702429936701104186) (lf 91268592222216) (lf 1702429936701104186) (lf 1702429936701104186)))) (node (node (node (lf 7379454313395251101828) (lf 3408145) (lf 6125057700878335901710) (lf 7379454313395251101828)) (node (lf 31338833174565) (lf 1080977167783411747) (lf 31338833174565) (lf 31338833174565)) (node (lf 113812943986823) (lf 9298239969427482083368) (lf 113812943986823) (lf 113812943986823)) (node (lf 17114587343) (lf 891801246435426318) (lf 17114587343) (lf 17114587343))) (node (node (lf 26939175854089) (lf 3473729) (lf 945864778902454292) (lf 26939175854089)) (node (lf 11879702671) (lf 7379400274593406222360) (lf 11879702671) (lf 11879702671)) (node (lf 5302181903) (lf 9372062981116543303732) (lf 5302181903) (lf 5302181903)) (node (lf 136904835899561) (lf 1157562553523453978) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 84628054252200188107194376) (lf 3408241) (lf 135250265948186) (lf 84628054252200188107194376)) (node (lf 3825655833) (lf 8043537106642709839900) (lf 3825655833) (lf 3825655833)) (node (lf 119311307530437) (lf 8855419050058031251528) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827109511223) (lf 1157559258746617938) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 52228882882575) (lf 1143997876691820568) (lf 134154512400466) (lf 52228882882575)) (node (lf 12819325087) (lf 8855364983772758523934) (lf 12819325087) (lf 12819325087)) (node (lf 14564270233) (lf 725164211529007112) (lf 14564270233) (lf 14564270233)) (node (lf 14020102025499227619420) (lf 5682236762817187397644) (lf 14020102025499227619420) (lf 14020102025499227619420))))) (node (node (node (node (lf 1597575) (lf 1153061709118619838) (lf 7231817308207136849932) (lf 1597575)) (node (lf 270353) (lf 1080950779503992862) (lf 270353) (lf 270353)) (node (lf 1564833) (lf 8043564134837543878696) (lf 1564833) (lf 1564833)) (node (lf 138003407855771) (lf 1157560353292206088) (lf 138003407855771) (lf 138003407855771))) (node (node (lf 9887797121271134789642) (lf 3195163) (lf 9002902898769591320590) (lf 9887797121271134789642)) (node (lf 101716168319113) (lf 7600743184681767469072) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135754527527676485861384) (lf 8043618181331607306286) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1777873) (lf 107762944606228) (lf 1777873) (lf 1777873))) (node (node (lf 10403111059) (lf 3539273) (lf 7748371183765775745046) (lf 10403111059)) (node (lf 11879686313) (lf 7379481339386699038744) (lf 11879686313) (lf 11879686313)) (node (lf 7583965201) (lf 9150548930943806783542) (lf 7583965201) (lf 7583965201)) (node (lf 131956697825452) (lf 882796797234806822) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 10404369013426366930954) (lf 3539321) (lf 127554355527716) (lf 10404369013426366930954)) (node (lf 67624193450011) (lf 9371909845535072895004) (lf 67624193450011) (lf 67624193450011)) (node (lf 47834326425623) (lf 9150566958536455831630) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372063017957968232630) (lf 6124958618387998687240) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 13355835527) (lf 3219847) (lf 9224119711366920847372) (lf 13355835527)) (node (lf 99517145063557) (lf 810743593928343587) (lf 99517145063557) (lf 99517145063557)) (node (lf 1613893) (lf 7379535391378320605224) (lf 1613893) (lf 1613893)) (node (lf 14832853205) (lf 17248124940) (lf 14832853205) (lf 14832853205))) (node (node (lf 1171471) (lf 3195173) (lf 882790193923571732) (lf 1171471)) (node (lf 1523886) (lf 7600815242275805528080) (lf 1523886) (lf 1523886)) (node (lf 8560226109437932765320) (lf 9298140893534214635566) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241477) (lf 10805755926) (lf 15638241477) (lf 15638241477))) (node (node (lf 47832447049751) (lf 3424597) (lf 137449020801046) (lf 47832447049751)) (node (lf 1098981675520925860) (lf 7896107267041817853976) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 185823505596499) (lf 9371846811632964010042) (lf 185823505596499) (lf 185823505596499)) (node (lf 16443662547) (lf 14093533217) (lf 16443662547) (lf 16443662547))) (node (node (lf 15944730714125) (lf 3539327) (lf 115459861659686) (lf 15944730714125)) (node (lf 8389107771) (lf 6862963501421172195358) (lf 8389107771) (lf 8389107771)) (node (lf 118211661586583) (lf 9150666042126304673878) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641238745) (lf 6124994647185017716744) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 84122371432581) (lf 3260681) (lf 1107963581577723918) (lf 84122371432581)) (node (lf 127005338443943) (lf 927843783054671907) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412634141899923931268) (lf 8855364989270316662824) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8523604055) (lf 1157507577135939598) (lf 8523604055) (lf 8523604055))) (node (node (lf 96217938911367) (lf 3457325) (lf 13153894420) (lf 96217938911367)) (node (lf 1548461) (lf 8043681215233716191248) (lf 1548461) (lf 1548461)) (node (lf 14027432133) (lf 7822347327737772490804) (lf 14027432133) (lf 14027432133)) (node (lf 66528037642313) (lf 10805788698) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 118209782145159) (lf 3342691) (lf 9224110711864247484442) (lf 118209782145159)) (node (lf 105015642742935) (lf 9298275989428408090648) (lf 105015642742935) (lf 105015642742935)) (node (lf 48933972369477) (lf 9372026955618059157562) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104933028021) (lf 1098986072023400516) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 990879889489084556) (lf 702645107102547992) (lf 108864805060676) (lf 990879889489084556)) (node (lf 16980091037) (lf 7600878300367170224158) (lf 16980091037) (lf 16980091037)) (node (lf 5973385241) (lf 88520753422358) (lf 5973385241) (lf 5973385241)) (node (lf 140204713140411) (lf 9224119709167897591816) (lf 140204713140411) (lf 140204713140411)))) (node (node (node (lf 1006739467) (lf 3522833) (lf 8560027918612425900046) (lf 1006739467)) (node (lf 26940786647049) (lf 1144027568137027662) (lf 26940786647049) (lf 26940786647049)) (node (lf 118211393151111) (lf 9372080988917983051816) (lf 118211393151111) (lf 118211393151111)) (node (lf 778329) (lf 1157552657113350158) (lf 778329) (lf 778329))) (node (node (lf 82209907429036952849072140) (lf 3178821) (lf 1126008766681628692) (lf 82209907429036952849072140)) (node (lf 12819226767) (lf 6198817661073102192664) (lf 12819226767) (lf 12819226767)) (node (lf 6375989263) (lf 9297996782744185028662) (lf 6375989263) (lf 6375989263)) (node (lf 132506789159081) (lf 11007172644) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 828750302635278472) (lf 3506545) (lf 9076680874462378754074) (lf 828750302635278472)) (node (lf 8120639541) (lf 7379481341585722294300) (lf 8120639541) (lf 8120639541)) (node (lf 134704470319301) (lf 9298239987019668127816) (lf 134704470319301) (lf 134704470319301)) (node (lf 1684415537923153974) (lf 1099005863232700520) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 86441664369572614550798350) (lf 900805692213190684) (lf 135255500439656) (lf 86441664369572614550798350)) (node (lf 17114325175) (lf 9371900839435329765406) (lf 17114325175) (lf 17114325175)) (node (lf 8255152219) (lf 1157516372826439688) (lf 8255152219) (lf 8255152219)) (node (lf 16980599029) (lf 693631310173995020) (lf 16980599029) (lf 16980599029))))) (node (node (node (node (lf 11074084997) (lf 2105473) (lf 9002704739286475030540) (lf 11074084997)) (node (lf 1319057) (lf 774711497837576227) (lf 1319057) (lf 1319057)) (node (lf 1548449) (lf 9371729708147047514152) (lf 1548449) (lf 1548449)) (node (lf 1126021967399051418) (lf 1157503178955145228) (lf 1126021967399051418) (lf 1126021967399051418))) (node (node (lf 112710479126669) (lf 3326235) (lf 9003056021156922195982) (lf 112710479126669)) (node (lf 128105521160329) (lf 6715317483540607893520) (lf 128105521160329) (lf 128105521160329)) (node (lf 110514274869385) (lf 9298059828740921819182) (lf 110514274869385) (lf 110514274869385)) (node (lf 1712289) (lf 141300532297748) (lf 1712289) (lf 1712289))) (node (node (lf 29139004497941) (lf 3260747) (lf 91269531746326) (lf 29139004497941)) (node (lf 16174686377) (lf 7896017195049270280216) (lf 16174686377) (lf 16174686377)) (node (lf 14027448465) (lf 9150566945342316298294) (lf 14027448465) (lf 14027448465)) (node (lf 8523751471) (lf 1157540564095877158) (lf 8523751471) (lf 8523751471))) (node (node (lf 120407194837147) (lf 3277179) (lf 7305793448880598712356) (lf 120407194837147)) (node (lf 1414197357364863002) (lf 9371927859933582409756) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 65426780905495) (lf 9298239990318203011150) (lf 65426780905495) (lf 65426780905495)) (node (lf 2039929) (lf 9002650693891923230728) (lf 2039929) (lf 2039929)))) (node (node (node (lf 7305658333200028598407) (lf 3293443) (lf 127552744914956) (lf 7305658333200028598407)) (node (lf 810742502202318980) (lf 927840484519739427) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 178125984563269) (lf 9150422822457658785832) (lf 178125984563269) (lf 178125984563269)) (node (lf 14832804045) (lf 945844441829752844) (lf 14832804045) (lf 14832804045))) (node (node (lf 43433863553039) (lf 3326245) (lf 1107970178647539732) (lf 43433863553039)) (node (lf 11068316686594672459788) (lf 7379481334988652527632) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 6107553869) (lf 9372026949020989390894) (lf 6107553869) (lf 6107553869)) (node (lf 1876133) (lf 945844442500841494) (lf 1876133) (lf 1876133))) (node (node (lf 87421443301523) (lf 3375457) (lf 9076743922658138800150) (lf 87421443301523)) (node (lf 1098981675520925860) (lf 8043708241229526974488) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 133605361361107) (lf 9298086856935755857978) (lf 133605361361107) (lf 133605361361107)) (node (lf 1126035163149394130) (lf 15570575464) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 51129237069837) (lf 684626310546522128) (lf 137450094542886) (lf 51129237069837)) (node (lf 4094009373) (lf 6715398556030482104350) (lf 4094009373) (lf 4094009373)) (node (lf 135804653068439) (lf 9150666044325327929434) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445854497302006923448) (lf 6051225685288554807304) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 110511187370117) (lf 3244301) (lf 8559964868217642598414) (lf 110511187370117)) (node (lf 127005875364007) (lf 954873077803057187) (lf 127005875364007) (lf 127005875364007)) (node (lf 47834058006599) (lf 8855392010868080934952) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523603999) (lf 1157515273717448718) (lf 8523603999) (lf 8523603999))) (node (node (lf 783713206245908614) (lf 3359031) (lf 16375513108) (lf 783713206245908614)) (node (lf 12684992677) (lf 8855364976076177129488) (lf 12684992677) (lf 12684992677)) (node (lf 121509793800333) (lf 9150539922645040398388) (lf 121509793800333) (lf 121509793800333)) (node (lf 1621361844068098120) (lf 1157532866709061658) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 7896026202252887867526) (lf 3342697) (lf 7748380193164053757978) (lf 7896026202252887867526)) (node (lf 855785096552431766) (lf 6862900449926877265948) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 64327135158341) (lf 9371864833728054919240) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298276040563618513108) (lf 1157562556342026308) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1302559) (lf 783709901133471768) (lf 135253084520516) (lf 1302559)) (node (lf 8523341883) (lf 8043618172535514284062) (lf 8523341883) (lf 8523341883)) (node (lf 14564384981) (lf 725156514947497992) (lf 14564384981) (lf 14564384981)) (node (lf 1144052860663513306) (lf 127552476479496) (lf 1144052860663513306) (lf 1144052860663513306)))) (node (node (node (lf 122891) (lf 3326229) (lf 7748380186566983991310) (lf 122891)) (node (lf 89464347826477860678582280) (lf 1135024766928781398) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8486430125394151096454) (lf 9150566939844758159404) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 729169) (lf 1125988427059118094) (lf 729169) (lf 729169))) (node (node (lf 97316511015053) (lf 3293509) (lf 1099005860212703252) (lf 97316511015053)) (node (lf 3288719377) (lf 7822131139562495524888) (lf 3288719377) (lf 3288719377)) (node (lf 999913480378695822) (lf 8855337975369133785142) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 8855486620552901755048) (lf 1157532867380150308) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 972878685320454280) (lf 3309941) (lf 9076843004048964386842) (lf 972878685320454280)) (node (lf 12416639157) (lf 9371756723147742019612) (lf 12416639157) (lf 12416639157)) (node (lf 1098999269854716114) (lf 9372081006510169096264) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905775538359) (lf 1157560360539963508) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 105014032031887) (lf 963856087935901724) (lf 9076689904751377694788) (lf 105014032031887)) (node (lf 9371806279240076607646) (lf 9150566932148176764958) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376087579) (lf 17248092168) (lf 6376087579) (lf 6376087579)) (node (lf 16980549853) (lf 891789696731086860) (lf 16980549853) (lf 16980549853))))) (node (node (node (node (lf 13221798021) (lf 1056881) (lf 7305649320498383061004) (lf 13221798021)) (node (lf 29140078370853) (lf 963862685005709347) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105529) (lf 8043591156435308150824) (lf 2105529) (lf 2105529)) (node (lf 6241869901) (lf 1157507577001721868) (lf 6241869901) (lf 6241869901))) (node (node (lf 112711552835717) (lf 3473693) (lf 693636807732150292) (lf 112711552835717)) (node (lf 8560118005452542083208) (lf 6715326490739862650896) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595147913) (lf 8855364992568851546158) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990885) (lf 141303619682324) (lf 1990885) (lf 1990885))) (node (node (lf 1243022086335823893) (lf 3490125) (lf 9002758787979561713686) (lf 1243022086335823893)) (node (lf 31339638464533) (lf 7896026202248525037592) (lf 31339638464533) (lf 31339638464533)) (node (lf 16174948553) (lf 9298239977124063477814) (lf 16174948553) (lf 16174948553)) (node (lf 201218144714798) (lf 1157560355305472038) (lf 201218144714798) (lf 201218144714798))) (node (node (lf 102815008776339) (lf 3391869) (lf 9076689887159191650340) (lf 102815008776339)) (node (lf 12819325083) (lf 9372062967922403770396) (lf 12819325083) (lf 12819325083)) (node (lf 119311441748119) (lf 9371909876321398472788) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955258445950812216) (lf 9126969352) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 40134926016521) (lf 3416479) (lf 9224470992137856385036) (lf 40134926016521)) (node (lf 1026919682631049348) (lf 918834384642424867) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125907840344261) (lf 7822320299542938452008) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832738461) (lf 1098966829160628236) (lf 14832738461) (lf 14832738461))) (node (node (lf 9961593105863934074890) (lf 3260711) (lf 891802890870751252) (lf 9961593105863934074890)) (node (lf 11068316686594672459788) (lf 7379517363785671557136) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 181425459019852) (lf 8855256909476329340980) (lf 181425459019852) (lf 181425459019852)) (node (lf 16577798375) (lf 1157559254720086038) (lf 16577798375) (lf 16577798375))) (node (node (lf 118208171548823) (lf 3490145) (lf 6125057707475405668378) (lf 118208171548823)) (node (lf 65425170161703) (lf 9150548914451132366872) (lf 65425170161703) (lf 65425170161703)) (node (lf 120410953375891) (lf 9298122885732774887482) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528305913909) (lf 16510099574) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 85837127537679366701088780) (lf 810727101253836816) (lf 9224254833649393369126) (lf 85837127537679366701088780)) (node (lf 12685107373) (lf 9371729702649489375262) (lf 12685107373) (lf 12685107373)) (node (lf 9076798002144061571222) (lf 9372063002007264231514) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69827377979451) (lf 9002704737087451774984) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 110512261177481) (lf 3244303) (lf 84671925010446) (lf 110512261177481)) (node (lf 1035923583082487942) (lf 1144026463994478627) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 179226167279687) (lf 8855419032465845207080) (lf 179226167279687) (lf 179226167279687)) (node (lf 14967070879) (lf 10805690382) (lf 14967070879) (lf 14967070879))) (node (node (lf 1187857) (lf 3350935) (lf 945863679390810132) (lf 1187857)) (node (lf 3288719399) (lf 9372062961325334003728) (lf 3288719399) (lf 3288719399)) (node (lf 1695823) (lf 9150566944242804670516) (lf 1695823) (lf 1695823)) (node (lf 136905372803303) (lf 1098966830100152346) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13745439023113) (lf 3260783) (lf 108861986488346) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 8043492070646436053020) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51132995510293) (lf 9371873840927309676616) (lf 51132995510293) (lf 51132995510293)) (node (lf 9298262528114529304756) (lf 1157559257941311558) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 34636696870927) (lf 927825091356811288) (lf 134153707094086) (lf 34636696870927)) (node (lf 8523341871) (lf 8043681222930297585694) (lf 8523341871) (lf 8523341871)) (node (lf 14564368585) (lf 88519813005320) (lf 14564368585) (lf 14564368585)) (node (lf 1144052310303523002) (lf 8560181037701221892104) (lf 1144052310303523002) (lf 1144052310303523002)))) (node (node (node (lf 24740957888523) (lf 3277079) (lf 115458251046926) (lf 24740957888523)) (node (lf 92919941079177) (lf 1144034160575987747) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453701) (lf 9372080991117006307372) (lf 44535120453701) (lf 44535120453701)) (node (lf 1827033) (lf 88521021014036) (lf 1827033) (lf 1827033))) (node (node (lf 97316510998665) (lf 3227975) (lf 6051225692985136201750) (lf 97316510998665)) (node (lf 7583703085) (lf 6641584554839210524696) (lf 7583703085) (lf 7583703085)) (node (lf 122059683840142) (lf 8043708257722201391158) (lf 122059683840142) (lf 122059683840142)) (node (lf 16980517093) (lf 1098968479837356068) (lf 16980517093) (lf 16980517093))) (node (node (lf 50029859676187) (lf 3277175) (lf 91270471270436) (lf 50029859676187)) (node (lf 12416622761) (lf 9150404801462079504412) (lf 12416622761) (lf 12416622761)) (node (lf 1761367) (lf 9372062994310682837068) (lf 1761367) (lf 1761367)) (node (lf 136905775440055) (lf 630578715964833800) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 8191075032088930599054) (lf 1144000075715076124) (lf 9076843034835289964626) (lf 8191075032088930599054)) (node (lf 499769) (lf 9298275992726942973982) (lf 499769) (lf 499769)) (node (lf 8255135771) (lf 1157533965012746248) (lf 8255135771) (lf 8255135771)) (node (lf 8523833463) (lf 1107962482066096140) (lf 8523833463) (lf 8523833463)))))) (node (node (node (node (node (lf 1204357) (lf 140204578693311) (lf 6051225687487578062860) (lf 1204357)) (node (lf 270367) (lf 963857187447529502) (lf 270367) (lf 270367)) (node (lf 1564861) (lf 9297933724652820332584) (lf 1564861) (lf 1564861)) (node (lf 138003676356819) (lf 1098966828892192776) (lf 138003676356819) (lf 138003676356819))) (node (node (lf 9887652997286160605194) (lf 3473689) (lf 7748515294555805351950) (lf 9887652997286160605194)) (node (lf 128105521160359) (lf 1144052856904466556) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259970569) (lf 7896026214343152943150) (lf 57729259970569) (lf 57729259970569)) (node (lf 1810641) (lf 1318932) (lf 1810641) (lf 1810641))) (node (node (lf 7674638256168252850316) (lf 3424585) (lf 6125057705276382412822) (lf 7674638256168252850316)) (node (lf 11879702697) (lf 9297915701458217795608) (lf 11879702697) (lf 11879702697)) (node (lf 5436448785) (lf 9371900852629469298742) (lf 5436448785) (lf 5436448785)) (node (lf 16980222125) (lf 1157562554194542628) (lf 16980222125) (lf 16980222125))) (node (node (lf 50031738740763) (lf 3449251) (lf 107763145932836) (lf 50031738740763)) (node (lf 16711622809) (lf 8043699236229295472668) (lf 16711622809) (lf 16711622809)) (node (lf 65427317907539) (lf 9298122896727891165262) (lf 65427317907539) (lf 65427317907539)) (node (lf 135805189939383) (lf 639585915219591176) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 13355786375) (lf 3162371) (lf 7748380185467472363532) (lf 13355786375)) (node (lf 99517413531813) (lf 927836086473162787) (lf 99517413531813) (lf 99517413531813)) (node (lf 1614019) (lf 8855256902879259574312) (lf 1614019) (lf 1614019)) (node (lf 8389369933) (lf 747686058225090572) (lf 8389369933) (lf 8389369933))) (node (node (lf 918828892453732493) (lf 3490079) (lf 738675003700232212) (lf 918828892453732493)) (node (lf 12483674284) (lf 9371657637358869921808) (lf 12483674284) (lf 12483674284)) (node (lf 128107668906121) (lf 9371909855430677545006) (lf 128107668906121) (lf 128107668906121)) (node (lf 133056343867586) (lf 1157515274254319638) (lf 133056343867586) (lf 133056343867586))) (node (node (lf 30238650343447) (lf 3293523) (lf 127553416003606) (lf 30238650343447)) (node (lf 134702591025317) (lf 8043618169236979400728) (lf 134702591025317) (lf 134702591025317)) (node (lf 1522266157846528083) (lf 8855337977568157040698) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1153054011328954544) (lf 13288874054) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 981886983818403986) (lf 3539325) (lf 9224480012531250675748) (lf 981886983818403986)) (node (lf 1548349) (lf 7895963155152276619294) (lf 1548349) (lf 1548349)) (node (lf 135804653068499) (lf 9150566962934502342742) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905775456473) (lf 1107960283042840584) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 92918464454791) (lf 3383707) (lf 891790796242714638) (lf 92918464454791)) (node (lf 1324087980348203042) (lf 1116992771199516707) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 117111747289221) (lf 9150503887250951602216) (lf 117111747289221) (lf 117111747289221)) (node (lf 8523604059) (lf 88520215658510) (lf 8523604059) (lf 8523604059))) (node (node (lf 96217938927759) (lf 3522857) (lf 1098969576328445972) (lf 96217938927759)) (node (lf 11611185293) (lf 7600959357463881646096) (lf 11611185293) (lf 11611185293)) (node (lf 1679437) (lf 7896107282434980642868) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 747686059164614682) (lf 15503777959) (lf 15503777959))) (node (node (lf 118209782145171) (lf 3228003) (lf 8560027925209495666714) (lf 118209782145171)) (node (lf 101717107859607) (lf 9371927857734559154200) (lf 101717107859607) (lf 101717107859607)) (node (lf 8929206032956583854226) (lf 9371927876426256826426) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104664576181) (lf 1157540566109143108) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 121506572230797) (lf 963849490866135056) (lf 9224317884044176670758) (lf 121506572230797)) (node (lf 16980091061) (lf 9371756724247253647390) (lf 16980091061) (lf 16980091061)) (node (lf 8120901719) (lf 9372081032898448162936) (lf 8120901719) (lf 8120901719)) (node (lf 1702428837122097210) (lf 7748380183268449107976) (lf 1702428837122097210) (lf 1702428837122097210)))) (node (node (node (lf 7379454317793297612932) (lf 3440913) (lf 90169483231246) (lf 7379454317793297612932)) (node (lf 22542605918217) (lf 1117005965339246627) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023060679) (lf 9372026945722454507560) (lf 127008023060679) (lf 127008023060679)) (node (lf 14966972575) (lf 1157533965415399438) (lf 14966972575) (lf 14966972575))) (node (node (lf 44531361882121) (lf 3506497) (lf 1044943972181000212) (lf 44531361882121)) (node (lf 97318524477583) (lf 7526974227183351070744) (lf 97318524477583) (lf 97318524477583)) (node (lf 778319) (lf 9372080995515052818484) (lf 778319) (lf 778319)) (node (lf 128108474212521) (lf 747687708901818404) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 101715094462601) (lf 3441009) (lf 137449289236506) (lf 101715094462601)) (node (lf 8120639543) (lf 9297915703657241051164) (lf 8120639543) (lf 8120639543)) (node (lf 134704738771155) (lf 9150566955237920948296) (lf 134704738771155) (lf 134704738771155)) (node (lf 66528440148023) (lf 1108000967859552338) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 86440483642843358226989070) (lf 711654505380560924) (lf 135254024044626) (lf 86440483642843358226989070)) (node (lf 17114325179) (lf 9150512888952648220702) (lf 17114325179) (lf 17114325179)) (node (lf 16711884953) (lf 738678858701897736) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792889672658288700) (lf 6051171644292049518604) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 1597587) (lf 9445881521099733975230) (lf 7305604284502109274124) (lf 1597587)) (node (lf 1319071) (lf 1116979577059827742) (lf 1319071) (lf 1319071)) (node (lf 2105535) (lf 8855220874082240544808) (lf 2105535) (lf 2105535)) (node (lf 1126021967399051474) (lf 1125988426656464904) (lf 1126021967399051474) (lf 1126021967399051474))) (node (node (lf 86321394720901) (lf 3244315) (lf 9076689875064563744782) (lf 86321394720901)) (node (lf 128105521160357) (lf 7895891089861657165840) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455614661) (lf 7600959373956556062766) (lf 114912455614661) (lf 114912455614661)) (node (lf 2105561) (lf 107760797122580) (lf 2105561) (lf 2105561))) (node (node (lf 14161207443) (lf 3162443) (lf 8560027923010472411158) (lf 14161207443)) (node (lf 11879686289) (lf 7600842268271616311320) (lf 11879686289) (lf 11879686289)) (node (lf 14027448525) (lf 9298122883533751631926) (lf 14027448525) (lf 14027448525)) (node (lf 138554572898476) (lf 1157532867514368038) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 10404369013426501148682) (lf 3187075) (lf 134151425392676) (lf 10404369013426501148682)) (node (lf 1414164371881811994) (lf 8855419025868775440412) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 65426781003799) (lf 9298140911126400680014) (lf 65426781003799) (lf 65426781003799)) (node (lf 9150697582724241866934) (lf 78074452492296) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 11208417415) (lf 3227907) (lf 107761535320076) (lf 11208417415)) (node (lf 125905424130181) (lf 927837185984806947) (lf 125905424130181) (lf 125905424130181)) (node (lf 46734412161093) (lf 7600896320263237877800) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832853197) (lf 882794047046451212) (lf 14832853197) (lf 14832853197))) (node (node (lf 17043571204107) (lf 3227941) (lf 891797393312530452) (lf 17043571204107)) (node (lf 1417261) (lf 9371702673355143708688) (lf 1417261) (lf 1417261)) (node (lf 8560262138234951729288) (lf 9371927869829187059758) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241445) (lf 17248206870) (lf 15638241445) (lf 15638241445))) (node (node (lf 1252047977422454807) (lf 3359063) (lf 7748515298953851863062) (lf 1252047977422454807)) (node (lf 134153036562613) (lf 8043681219631762702360) (lf 134153036562613) (lf 134153036562613)) (node (lf 120410953392339) (lf 8043699252721969889338) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846348531) (lf 14094180434) (lf 16846348531) (lf 16846348531))) (node (node (lf 33537051025429) (lf 107212047671312) (lf 127554489745446) (lf 33537051025429)) (node (lf 4094074925) (lf 7527046288075924013086) (lf 4094074925) (lf 4094074925)) (node (lf 135804116164759) (lf 9372026971011221946454) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641107641) (lf 82472499068936) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 92918464454789) (lf 3293449) (lf 1125977980355641358) (lf 92918464454789)) (node (lf 127005875314855) (lf 963872580610506787) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670170696942895236) (lf 9150512894450206359592) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6376054815) (lf 725164211931660302) (lf 6376054815) (lf 6376054815))) (node (node (lf 113810124955783) (lf 3506477) (lf 13288128532) (lf 113810124955783)) (node (lf 1417357) (lf 9150485859658302554128) (lf 1417357) (lf 1417357)) (node (lf 114912724033677) (lf 7896134304032744914996) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528037642281) (lf 10335821850) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 6715326495144419672198) (lf 3178857) (lf 91269800181786) (lf 6715326495144419672198)) (node (lf 135802505322663) (lf 9372080980121890029592) (lf 135802505322663) (lf 135802505322663)) (node (lf 48933972369429) (lf 9298276008120105762874) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905641074869) (lf 1157559257807093828) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 990895282853224602) (lf 711652306357305368) (lf 115461874925636) (lf 990895282853224602)) (node (lf 4228341815) (lf 8043600158137004769310) (lf 4228341815) (lf 4228341815)) (node (lf 8120901705) (lf 141300532297761) (lf 8120901705) (lf 8120901705)) (node (lf 139105067229371) (lf 107761266884616) (lf 139105067229371) (lf 139105067229371)))) (node (node (node (lf 1812045835) (lf 3178773) (lf 9076536752677232869390) (lf 1812045835)) (node (lf 57727112224777) (lf 1080981565829988387) (lf 57727112224777) (lf 57727112224777)) (node (lf 127007486173319) (lf 9371729710346070769708) (lf 127007486173319) (lf 127007486173319)) (node (lf 778321) (lf 1098966829294845966) (lf 778321) (lf 778321))) (node (node (lf 82209907429036952849072136) (lf 3195205) (lf 1044950569250865172) (lf 82209907429036952849072136)) (node (lf 105015105872015) (lf 6715326495137909162008) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858267791) (lf 9371783759039157452854) (lf 114912858267791) (lf 114912858267791)) (node (lf 136904835670185) (lf 11006910500) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 972865490711134344) (lf 3539313) (lf 9224254827052323602458) (lf 972865490711134344)) (node (lf 3825541145) (lf 6862999529118679597084) (lf 3825541145) (lf 3825541145)) (node (lf 134704738771141) (lf 9372026963314640552008) (lf 134704738771141) (lf 134704738771141)) (node (lf 1684412239320891446) (lf 1157559260223012968) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 86441664369572614550765582) (lf 918820090991108124) (lf 137454523727976) (lf 86441664369572614550765582)) (node (lf 12819226783) (lf 8043744273325080887326) (lf 12819226783) (lf 12819226783)) (node (lf 6376087635) (lf 9127075848) (lf 6376087635) (lf 6376087635)) (node (lf 139105067245789) (lf 747674506507747340) (lf 139105067245789) (lf 139105067245789))))) (node (node (node (node (lf 13221568645) (lf 1056895) (lf 9076491715581447454732) (lf 13221568645)) (node (lf 303139) (lf 837761893560287267) (lf 303139) (lf 303139)) (node (lf 2105533) (lf 7379508369780556333096) (lf 2105533) (lf 2105533)) (node (lf 1126020867820241050) (lf 88520081440780) (lf 1126020867820241050) (lf 1126020867820241050))) (node (node (lf 112711552868493) (lf 3375389) (lf 9076842997451894620174) (lf 112711552868493)) (node (lf 6789194545579406164104) (lf 7379400270195359711248) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107132035271) (lf 9371846805035894243374) (lf 128107132035271) (lf 128107132035271)) (node (lf 9445732885817342951584) (lf 115459526115348) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 46731190542357) (lf 3293515) (lf 7231871356900223533078) (lf 46731190542357)) (node (lf 16174686353) (lf 9371756720948718764056) (lf 16174686353) (lf 16174686353)) (node (lf 14027432137) (lf 9298140897932261146678) (lf 14027432137) (lf 14027432137)) (node (lf 7583948847) (lf 1044926383820439590) (lf 7583948847) (lf 7583948847))) (node (node (lf 102814874558611) (lf 3309947) (lf 9076680879959936892964) (lf 102814874558611)) (node (lf 12685107355) (lf 9298239962830412316700) (lf 12685107355) (lf 12685107355)) (node (lf 103366625961301253300994070) (lf 9372026966613175435342) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528440393833) (lf 675614712372822024) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 1122313) (lf 3318163) (lf 134149814779916) (lf 1122313)) (node (lf 1026919682631073957) (lf 963869282075574307) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 178126521434181) (lf 9297996775047603634216) (lf 178126521434181) (lf 178126521434181)) (node (lf 16980353237) (lf 1157540562351046668) (lf 16980353237) (lf 16980353237))) (node (node (lf 25840603750411) (lf 3162407) (lf 1125984577425457172) (lf 25840603750411)) (node (lf 1351112876781576228) (lf 7600842263873569800208) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 5302231051) (lf 9298276001523035996206) (lf 5302231051) (lf 5302231051)) (node (lf 16443547845) (lf 1157540563022135318) (lf 16443547845) (lf 16443547845))) (node (node (lf 100615582834835) (lf 3408225) (lf 9076843001849941131286) (lf 100615582834835)) (node (lf 1499191) (lf 8043735262827291246616) (lf 1499191) (lf 1499191)) (node (lf 120410819158163) (lf 9371873833230728282170) (lf 120410819158163) (lf 120410819158163)) (node (lf 2007157) (lf 17248878696) (lf 2007157) (lf 2007157))) (node (node (lf 51129237020685) (lf 702640709056036880) (lf 7305793449980110340134) (lf 51129237020685)) (node (lf 8389107757) (lf 7379481342685233922078) (lf 8389107757) (lf 8389107757)) (node (lf 135804116066455) (lf 9298239996915272777818) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445854496202495295672) (lf 84671522357256) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 110512261111941) (lf 3326221) (lf 9002686725987477143566) (lf 110512261111941)) (node (lf 127005338427527) (lf 1117002666804314147) (lf 127005338427527) (lf 127005338427527)) (node (lf 1468220762757857351) (lf 9371900844932887904296) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967070935) (lf 747686058359308302) (lf 14967070935) (lf 14967070935))) (node (node (lf 927828394321764486) (lf 3424567) (lf 16509747220) (lf 927828394321764486)) (node (lf 11611185293) (lf 9150512881256066826256) (lf 11611185293) (lf 11611185293)) (node (lf 13758931085) (lf 8043744285419708792884) (lf 13758931085) (lf 13758931085)) (node (lf 1621361844068098088) (lf 891801247240732698) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 7896026205551489900678) (lf 3162479) (lf 8560036932408750424090) (lf 7896026205551489900678)) (node (lf 1107989974287311014) (lf 7379409283991684235292) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 46734814781461) (lf 8855365006862502707272) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298276040563618513076) (lf 1157540566243360838) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 17044242358287) (lf 837753097467224088) (lf 137452107808836) (lf 17044242358287)) (node (lf 4228309039) (lf 9371783745845017919518) (lf 4228309039) (lf 4228309039)) (node (lf 14564384969) (lf 1157502079175065608) (lf 14564384969) (lf 14564384969)) (node (lf 1144052860663513274) (lf 134149546344456) (lf 1144052860663513274) (lf 1144052860663513274)))) (node (node (node (lf 221195) (lf 3162391) (lf 8560036925811680657422) (lf 221195)) (node (lf 89464347826477860678565896) (lf 1144031961552699427) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8486466154191170060422) (lf 9298239971626505338924) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1056857) (lf 1157562552718147598) (lf 1056857) (lf 1056857))) (node (node (lf 114908697059469) (lf 3342661) (lf 1126027458379579412) (lf 114908697059469)) (node (lf 7583703087) (lf 7895918115857467949080) (lf 7583703087) (lf 7583703087)) (node (lf 114363102445710) (lf 9150485880549023481910) (lf 114363102445710) (lf 114363102445710)) (node (lf 9150634525732254580904) (lf 945846092506480676) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1269787) (lf 3342709) (lf 9076897047244492931098) (lf 1269787)) (node (lf 12416639145) (lf 6863008536317934354460) (lf 12416639145) (lf 12416639145)) (node (lf 1098997070630109380) (lf 8043708269816829296716) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140204444672215) (lf 1157562559563251828) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 122606218076303) (lf 963877533110681628) (lf 9076743947946906239044) (lf 122606218076303)) (node (lf 516157) (lf 9298140884738121613342) (lf 516157) (lf 516157)) (node (lf 8255135827) (lf 882794046778015752) (lf 8255135827) (lf 8255135827)) (node (lf 16980549821) (lf 945832893064839180) (lf 16980549821) (lf 16980549821))))) (node (node (node (node (lf 882795696314450053) (lf 2105599) (lf 9076536751577721241612) (lf 882795696314450053)) (node (lf 10773132750418941878306) (lf 981891932425502760) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1450145) (lf 9297969753449839362088) (lf 1450145) (lf 1450145)) (node (lf 8389369947) (lf 725164211797442572) (lf 8389369947) (lf 8389369947))) (node (node (lf 112711552966797) (lf 3490077) (lf 747680004065902612) (lf 112711552966797)) (node (lf 8560118009301034123400) (lf 7379409277394614468624) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107132035269) (lf 9150512897748741242926) (lf 128107132035269) (lf 128107132035269)) (node (lf 1876163) (lf 141303753916436) (lf 1876163) (lf 1876163))) (node (node (lf 1243039678521868309) (lf 3162451) (lf 9224119716864478986262) (lf 1243039678521868309)) (node (lf 33538661720085) (lf 8043600154838469885976) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027399313) (lf 9372026953419035902006) (lf 14027399313) (lf 14027399313)) (node (lf 201219084238894) (lf 1157562554328760358) (lf 201219084238894) (lf 201219084238894))) (node (node (lf 120409073901723) (lf 3416479) (lf 9076743930354720194596) (lf 120409073901723)) (node (lf 16845889723) (lf 9372080982320913285148) (lf 16845889723) (lf 16845889723)) (node (lf 135804250415303) (lf 9150666041026793046100) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445145505848) (lf 882780298318872584) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 693632409685622798) (lf 40134926082057)) (node (lf 1368103) (lf 927841584031383587) (lf 1368103) (lf 1368103)) (node (lf 112713432342661) (lf 7896107275837910876200) (lf 112713432342661) (lf 112713432342661)) (node (lf 16980353181) (lf 1157559254048997388) (lf 16980353181) (lf 16980353181))) (node (node (lf 9961593105864873598986) (lf 3309863) (lf 11140382740) (lf 9961593105864873598986)) (node (lf 11879686309) (lf 7896026197850478526480) (lf 11879686309) (lf 11879686309)) (node (lf 1486237360290627594) (lf 9150404814656219037748) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 15638257863) (lf 1107974029086474262) (lf 15638257863) (lf 15638257863))) (node (node (lf 118207768879239) (lf 3514795) (lf 90170288537626) (lf 118207768879239)) (node (lf 65424633159703) (lf 9298122867041077215256) (lf 65424633159703) (lf 65424633159703)) (node (lf 133605092909203) (lf 9371909862027747311674) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727329169461) (lf 17248993398) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 85837127663781805736280084) (lf 819734300642795536) (lf 7748524314949199642662) (lf 85837127663781805736280084)) (node (lf 12685107357) (lf 6862999530218191224862) (lf 12685107357) (lf 12685107357)) (node (lf 9076770979996205891734) (lf 9372081016405773746266) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727731871803) (lf 9076491713382424199176) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 110512261243017) (lf 3260687) (lf 8559982882616152113166) (lf 110512261243017)) (node (lf 1035927981128999046) (lf 963883575726948387) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 179226167328839) (lf 9150566937645734903848) (lf 179226167328839) (lf 179226167328839)) (node (lf 14967038159) (lf 17248141326) (lf 14967038159) (lf 14967038159))) (node (node (lf 9346855575561) (lf 3375425) (lf 1098986069003108372) (lf 9346855575561)) (node (lf 4228243495) (lf 9372080975723843518480) (lf 4228243495) (lf 4228243495)) (node (lf 5436465223) (lf 9298239976024551850036) (lf 5436465223) (lf 5436465223)) (node (lf 132506789404873) (lf 1157559254988521498) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 31337759301641) (lf 3285391) (lf 115459056353306) (lf 31337759301641)) (node (lf 1107989974220062870) (lf 9371657643955939688476) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 64327135043605) (lf 8855392028460266979400) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040562678857908) (lf 1157560357452955718) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 52228882915343) (lf 954846689523687448) (lf 135253218738246) (lf 52228882915343)) (node (lf 8523341855) (lf 8043699237328807100446) (lf 8523341855) (lf 8523341855)) (node (lf 16711885013) (lf 141296371138568) (lf 16711885013) (lf 16711885013)) (node (lf 2072701) (lf 9076689871766028861448) (lf 2072701) (lf 2072701)))) (node (node (node (lf 24740957921293) (lf 3293463) (lf 127552879132686) (lf 24740957921293)) (node (lf 128104447402149) (lf 1117024657037197347) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933166964805) (lf 7379508373079091216430) (lf 48933166964805) (lf 48933166964805)) (node (lf 1827025) (lf 90170758299668) (lf 1827025) (lf 1827025))) (node (node (lf 114908697043081) (lf 3260743) (lf 6125012669280108625942) (lf 114908697043081)) (node (lf 3288670225) (lf 6715371531134182948888) (lf 3288670225) (lf 3288670225)) (node (lf 5436465225) (lf 8855364996966898057270) (lf 5436465225) (lf 5436465225)) (node (lf 16980517069) (lf 1157559255659610148) (lf 16980517069) (lf 16980517069))) (node (node (lf 50029725442059) (lf 3309943) (lf 7305658340891777351716) (lf 50029725442059)) (node (lf 12416622745) (lf 9371765730346996776988) (lf 12416622745) (lf 12416622745)) (node (lf 48934106587207) (lf 9372081008709192351820) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775308983) (lf 5682227753418909384712) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 8191210140627843104918) (lf 756691601501478942) (lf 9224471030620763357266) (lf 8191210140627843104918)) (node (lf 499761) (lf 9372062969021915398174) (lf 499761) (lf 499761)) (node (lf 104576584825608357357961242) (lf 945844441561317384) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8523800671) (lf 1125976880844013580) (lf 8523800671) (lf 8523800671)))))))
set_option maxRecDepth 524288 in
private def p42263 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d229a6c8231042108420e86a70eae1b1c1138298a6931a3c3448573103e208c69088251a3e1b3c6158821083a105c9a4534b904a208435887090e16207c68f88231a421b3467c86cf1856107420b843b26931d7c9a3c22706554d1602b80109d3f3a7c3cb8e9aa6874adc4c15341886a23b634c88ed267f263c4a1533d904a208499dc6b50e154ce63478423083a05c40118174a66f1a24211841703a54cd60e98b7ea667105c207883107494a563999294a66301d4260532f84d2319a492c4e31ec120ce001892512be20ca996c1f103454cae349868f0036004c2594849931e2122994d263048d4c9e04781d2a52b208440f87d50c1a20c2460c8c1252a1172992c5ad26294c8e0189314a6430444008531f8642089298ec82510421c2298dc6eb0f6d4c661868227052d4c5e40d85c70c8619e298ac42908f14c2e28b930a9a331a0427d4cef8ece1d8c5bf8cef03023462989c40f0d020802988c197002124ae10881ce8ac719e44958562a61f4bfc308530d8e561a9a985c43b09554c262ee8574a5eb109c32c930325e938c67178e3108494c1e340868308494c1621d863509b54c0e316862f08a13a067408e7f08494c064708404a5eb144497a8696a5ff150c2a287330c292ede97f80b501662eda97fcbd90162323a97ec29705421b0413052fb884e113a97cc22705414afe3c692bf0f161a94398801108d216ea97bc7290f154bd624884f4a5e710a423280108f1b1e343508790a5e31a9400852ef908a2502976c24906a94bae41f89849d0b3a140dd52e9880a0ad4973c8e125cb267c46452e3842218f404f81d0925724dc4cf892a927b210c49e8678923b0edc313c627057a132c467893f12394b86466896b134526a64d589a890f3264443c51a18bf2468296fc29f006612c296ec40511a2267c47052db8bc61ed296cc18f1246223e4bd888e9deb3bd47798424a5af1ab422752d58a46044a969c6ef0f6d3c1e18683c3044e38967128e2308493c167828f0708494b4610992c10d1e1092469c98711a54b3e39786a6a59b089c965c3c306594b2635486a6a58f0f0c186842482db084c0b652c5887612ca742c89f080a210c4734e839d063a1421252c38cba1842576c20f04262bb2960c21302e5216e42d899112214afe35186c50d8600d40084c19983222e295ec91312454aee49989968b1325ec42e45818b12160433c4471885211c295cc8190c5610140e188e1256f267c44c52b5880a25a44b588e4a567248c958c97b13254abe213849308e14ab616380a0a5571ae4353492f935624ba954d26304854a9e4a28698986b22f443ec95f10f930ce4128821103e366c38a8d94985b20944118c35185a1b3461952a58e62311a946d28d08b54a8e4998900a543008406b529fa4aa22da94ec82f111d4a16412882325094a6e2629299a466116a41dc83b11814a5e460845f252b20ec481482d905a23ec22f488d83ae063c05f888d2527264442d52918b5a00c40ac528f8432209441186f10de611ec131845b04864a364808933117d4a2e4198002a513005c0085287904a208c36886d31a354a1636886d31b594a0e0878010a503162c923c45f0a5a23ec60cc9911241244e4bd89129063208440f8c190faa1a7439787331061345621c882991da20a4413c827000520c67998d15124620c44898ed1104a208438484c724fe491a68acd151046207c79f927f0a5a1d9c3b48dbc9a2b103c11f841d06ae3cfc68a852d24ff17e4768527d8aea341a68aced1104649f42fc8d14a4fb207c3b185f91a3122d641d88b4a4f748bc48f5279883a105c1975267904a208493352238006488c112486f931e21ba60cc6890d023064308418d80de06b40c65277859208e267fc7190e2a33fa928c21924a149d6258927380460042493c933124d49c61978ce69293252434c526f8d3214ac4a4c94924db257c492526b904a208c410881f1b861cec6e2526985461c2a933c2c90e15499624986f0a4c71a6445c899112894946170824698331ccc9288c189c5b09a41224c1988561a9c2f48ed100ee3062624c01b0021311e411881f083a103c3c4878b0b5e0d5260cc23f043220944108421083a105c35886b30d6a1aa479d832d1de23cdc14c826918320b3c931870e98333c8c41188210d261a2426d8e2d09923124623873b1831498e263923ca4c3046474e525f8d1e1a2400e857aa4a317a4928525d835a048a92dc9490d3149564c788aaa4a31a6c412882124aa49442638708a4b3208c410841d082e495e1958756a4ab2094410807700e23884929c2cf0e15494610c923c90a7263c429524fa416244a417c97b105d4936079802101b1492e3b48cb8a4931d9c6cc524780ee130a922d2390989490e26292419266245a91fc02d002148f62618913106248ee4178002a47348444895237898a48d622f9233a4262442918c90f245f263c476522d9046207c2d58788a45701540ba5229848e486690c88b8a44f1a644a58835906e20d40014caf904a207c6548caf0e261312912c0290021488e455898f104d48860d6808ca43f0084008521d88be486e47d9219905a20ae4158002a42f1a6422f9215928a484e4c888faa42320c44a3c9470d31483e6c887151b1548362d68548a41725ec4a35209932222e2903c219048d4816362878aa407108420e82490531) (q (ReplayFast.packedGroup 6 0x2094387881f14ba208c6be8d7b16ea08cc3844b8d90422094387881f14ba208c6be8d7f1af6332c55d873b05922dd641088250e1e0abc77f931d0d521acc7b78f4f0d9a1b3c21a935504412b76167870e9577209441086b10e112a9e44c899f110529e642089688fc31cdc19a46fb883a105c19a4645904a208c379805f0de10bde41288231ede3bfc14880c98df61a6c37c4093824a027c09380c906ca20944118821103e20543448423082e0bdc39b864518022fec5ff86cd19821e845af898503a620fc4b3872305fa0c0c5d98093154d191617b8737024a027c09380c902560d943408423081e080c0ff864514f21d243f047e39bfa37e42408e048fc304943f18823103e1a3c340841d082e0cac3f08abb0f161e343618add0b752aee3f18abb15bb044400880211be92aee4128823103e205434786890d0215cc2de842d1b5e36c43668aaf8f4212344c4890992d6242253cc47b024a20944118821103e1a3c34086b10eae1a84394872d0de216f46d78db10ebf1b3479b46458e6e027c095812506ca208c4108a790c8a1d663af869d0eb129e641288231042207c40a81171b4236946d186cd1981191620e8417065620944118821103e1a3c34486810846105c35c87550e521cb42de8b8d03a60b5c38542f7824a027c09380c902561a04211840f05ee29e4322820294f311ec41288231042207c20e841718022fec5ff8bed0d9a1ce408c8e091ede2f1c35486fb05220cd2498c119022e2dd2322c41d082e0cbc32247e3903e1a3c3408429085616ec53c47e184624cf2322c09f024a049c09580c905ee103c340842303fe1f841b28823103e19146d1811919c91916092881f102a1a3c34086cd1e7619143918967107e241c4c2848d09161e7c2af84530ec217046ce47e1904a208c410881f0d12108c20e8417150637146e18da10e72046408b8e0919c22e64010833503a606442ffc01900210326412881f0d02108c20785090a1613fc5fd8adb1b2e032410142f78d1e1a242bd84270aea0d94412881f0d261a042118421081e17fc17b820317e22fec299830106062eac5538109020e004c023801085ef1a3c344857b084e15d4412881f0d26108c21087e117e22fec29982f706062ef455380c30022312400b810a8fc31a3c344857b085a15d44128823103e1a04211840f03fe04449ac848d121221044c487e11b860bdc1818cb9018e2b723f0c68f0d1215d42078681084607fc088857b084e209440f8815083a105c3d0879f0ec219146d7926b0b823384016833524be0042322c821103e0bdc17e83010606191439d8adf018e32ea322c81f083a105c32280c715762ac49a98aae8c8b207c20e8417190231bc9a98c148bff10b43408423081e19142ff82028c8b2094411881f102a2fec5ff86cd091a1c8c483898712cd17fe0568523085a0d9410588251046208440f88150d02108c20781ff02ee04449ac848d120a241c4848847107e2104498886712ce2624077872315b637146e18daf24fa03243d0852f0fc21f8c6cb8db90c8a17fa9acc427104a207c210841d0d964d6c36686d326b2319a9adc6cb084e2094411881f084210746e186d118d64d669a4802b002200749a8c01705414d26210841d05320a7c99ac015243d49f605683650416209440f881510ce238c077840515b60f5c0638cb49a430a4411c4d1f9046208420e84170d6e1d7c228801d0655344608680109a0f1cb43534cf9887615ea615d22f11f1292e181850d01e1027e40f88231a422084691868f0d124d2404f86b30d521ac47b787390af6341a04fc81f1046348441288210d1e1a243848a4b013e172c2e78d0719f210ec2b94b7f860614343914b2387661faa04fca4b104a2084384870b103e1a2421184171a222c8c5bf809f03a52c8e9a4881f104634844128d1f1042348c40a868f0846107431583b90fd633044ce840106e20dcc41e8c2b164625940ba872300be142467c4d11903e208c69088211a461a3c34487370e7249f2660c3b90c561e843f58ac39306267c4ce4a4b904a2084384870b2692207c4118d211a3e348c40a86890846105c9a88c2b06e20c046608a4b0f42260c4c2883d107e26744b387230ce614343f58ac30772025c99a4a4b903e208c6908a4b0d1e108c20e85c70b96173c2e98d111a0e33e4591853302ea4ce402a80109983208440f88231a42348c20e84170e6e1cec660926706694d5e9ab8438886310c49abc8f7116a08929a8c82510421c2c411841d082e4d4439693470ead4d5645988f5926623d29a8c81f104a2084385841d082e4d449a98cc0a6a3207c4118d2110424d3c6915349903e208c69088251a3e292c41086930d1e1b2c36786cd185633e49a493510d621cb438587090eaa4d3421d84a8a6a3207c4118d211042348c4128d1f0d9e30ac20e93550e164b349a85355903e208c69088211a46107420b86b5065a4d46660934f8e763cea9a4c81f104a347c4118d210d9a33e4410934926a21c2c384934f0876208440f8d231046348468387391e754d3e40f88251a3e208c69086cf1856107420b934f26a7089c19a5351a692207c4118d211042348c34786890d6615c468387391eca4d2c7a7488b908a222a9a7c81f104634844108d2319821cec7b2868f0d1215c47a78d072697155c74e5349904a2084358870b2696) (ReplayFast.packedGroup 6 0x207c4128adb19f2033c0258d6f0a16009401b8421083a0a6410d881f104a4e145a5820b00f220846e282c718f20edc17d82b501e223244cf8864819f33e440f882515b64e145a5846d019e35bc01d80d11bb637f4412881f0d261a0427d84eb1b2d03460058825103e2a0c4118421083a00a401593491bc60a5c9c986af0d7a1bc2067ccf90326207c4128adb1046370c9c28b4b06e6174c10588211b8a20543448423083a105c5e386cb1a3202b4014802b019e365c280866f196a03345fd865301a20fec17d8c792632338439d81150f422e644c081cf108e05dc9b540d1903e208c4128dc3270a2d2c1b985d3041601e440a841d081e03b44338841107e0f64068466f903e208c4128dc3270a2d2c1b985d3041601e440a841d081e0bd40768867108220fc1eb80d1930a027c3cf876106b9033e68c802b015a33e45e386cb103e20949c28b4b15b611b40c988231b860dcc2e9820b00f220846e288150d1e033c0688bfb196a0f6c17a884101da03a4337850702ba08cc0f7930b11423684423873913021e82420c81f104620946e183730ba6082c4108dc5102a10744338869107e21044c288e50f42101439d83b719c24c6463c4d19903e20949c28b4b15b633e423686931a3233e440f882515b6365c9c58cb5016a138c733538b8842103c979c24b05e111b60058005104a207c41186810846108420e840f006200b40198203053e0a5c5fd86bf0d5e11b43788daf25e604a46cb80b31c9933e640f882515b6002c00293851696082c03c8c6700720bfc67c8db1271620fc43380f101d214040568d9725e64e329c5c2ff0072207c41188251b860dcc2e9820b102a1a4c3478885118626140b18125271612c436582750f3e08fc3b09392a717002c0028825103e1a04211840f25e600b46cb8ddb040602cc5fd4cf9903e209456d8c6705fe4e145a580391046370c1b985d3041601e43408423083a103c0108023004e00941018bfb19f203c4433883f110a058c6bcc12706aa027a67cc81f104a1a4c9c54193903e209456d819319f214042858d971ade001400592f30d261a042794193903e208c4128dc3270a2d2c1b985d304162054210841d05ea0bfc17d8cb518ce31e4125819302ca377c4448023004e210c73d898b058e4e4c14c87610d961e7a67cc81f104a2b6c00288231b864e145a583730ba601e44108dc50d1e1a24210841d273200dc01d80391ade319c5e386cb27360a5c0c98c79014a35e439b873919f236826bcc821103e20946e283b70436208c6e1938516960dcc2e98079102a1e844c1883d11920ad20c9c037083a108440f88250072319c9cd8297043600ec6b78bc70d96208c6e183730ba620846e2881503264c64670873b1af20c929cdc825103e1a04211840f005600bc1258e49040632d40588bfa8327208440f88251b8a1a24211841d082e0ee41d983ad173233846a681cf2632064c015824b17f639240588cb4a733082c0b280f1272f22144c38866a72b1a4c3478421083a0a7c2588db0a727209440f868f0d02107420785c106ba4e466d7812b013d4e3e2fe8db888db209440f869308461084236802708d2365c0848d6f15b600ec0598ddaa71b207c41286930842108c0848adb27171a0428084f51b2d4e1699c937f270a4e26412881f1046370c09c8137270f36bc04f878d0ece3cfa9c2d3812707209440f8a8300214e063478423083a004c0ba537f884610743478170a6fb262c9bdc93f11114de62408f530b163d1a9bbce0909063d3a99ec6d126794dd62718f5aa6e700ac008535987b210127a2c3b903852c8e39d8b229bf30db43d047e39bf21f8c7a284851e953116412881f188a1b349ac4c45904a207c6228d6ea5f3108420e92f898df1b3c6375371904a2084354870aa6df22144c38938a6db2104434536b914207b29b4c4e31b314d9e4d588a0a6cb059455381c292f326444bc5363842e3bc29adc823103e4d6a9b0c823103e1b0c3c5535f8d721d5a9aec823103e1074207835506ae1ca4361935b8b6e1e226fcc7e3090e37e29acc6d318cd4d5e35c823a988b1b3c622533d807a381296fc821103e208c6e388251b8a1a4c34784b31aea1b3401d8e04a4fb1d9c6d7526b9046208440f8dc70ece36ca23fc821103e1a042078423040630044118dc7102a1a4c34784a91cda3d2c7ad8ebb1aea079423f86790f424bac49c526181860314927ccbb0e2e366a90ac421083a105c2078025005e4b426fcc4831eb536c641288230192207c6e18b4b18ce35bc369803f1c09368e41288230d261a3c210841d052e12ac36086f09b3b1d9c7604d7d883a105c2078359049204341d282ac9af71cec9304d798f4223444cf89829aab107420b832a99cb12942264ccb904a208c36082890de53206422886c98df00e4702445788ae2ffe90a869897e3208c410868f0d121d5c3ac872d0ae52fb60148108978f1a4c3478421083a012c96f4bbd8d26108c210805d02152ece3eb8bab874620c25c6c6af104a208c360827f0de5250e4a1869896eb171c3d04a5d80e210c634c924f098108ce55d8b8d06362084412870f055e207c52e88231afa35fc6bd86930d1e1a2411987391af22dd498e869b0d3a1aa4359857117561e5c3668d55095248b47a984311e052eae77d93571e952dd6410882505921c3a119cb8d1042))) (q (ReplayFast.packedGroup 6 0x370c9c28b4b06e6174c1058a83102a1a4c347841d081e12cc6b787e30d8e11d423b82f5049232d41ed82f3080a238c41f89850f3a1d841ac814700210bd6410881f104a37141db80d117f6031406088231b864e145a583730ba6082c40a809f04c2049c1ec82f515b60bec01d840502c6238c329c98711090bd634984230842032c08442b5903e20949c28b4b0842107420b80190026006c15a82f505421aac1958bf0856b208440f88251b8a208c6e1868f0d12107420b82b485eb006c0099385104a208c349868f1b624cac25586bf0d561bca068c0c1270a209440f88211b8a2a0c4118dc30842107420b840f01a20bd41ac814300220064009801b0656338439d8f3b17e21aac99582a11b610bd606280c1103e20949c28b4b1042371454188231b861a4c347841d082e1b1417a801118920064009832b19c21cec1a28731245a12ac6b78db10fc6368c355846da6ee3d721a2c82310421a3c34480eb0ae61d6217ac81f104a103c340842301a203141a981ff02ee1d844118dc3270a2d2c1b985d3041601e44108dc5102a06440888b9901d618ac1dc873703824d0c3ce40d1818a207c41293851696208c06886c50f161ca439880eb9042207c4128dc51046370c3478689083a105c197857501d50346068809e85bf2e6431581151e8a2a9c0b040d181a23a2215dc8e308090346412881f01822a0c0688011082e107400c832b19c24e145a58821022a2e6404c809b0e1d09c6704815d1d39034640f8823104a370c34786810846103c06887671b5e05142de811103fd034640f8825270a2d2c347868101a204340888ec10b7a0bd2068c6810846103c06881fe83231a2421184170322073a068c125018a08fc40f8823104a370c9c28b4b06e6174c4108dc5102a1a242118417081e03440e7873717321e7431583b91302260c423883d11aa26741a287e7079e1ee41d28d4c818b0304412881f1506208c6e182bb018a00441388bfb028605149c342719042207c4128dc5082e031415d80c11506004408686890846073c5cc83b9270a2d2c0688737024a208c6e183730ba6082c40a8421083a103c16f883d110623844c181630f421e7401b86cb0ec20a7c1ab8c67013e09c49ac42df9042207c4128dc5082e031415d80c11506004408686890846073c5cc83b90c564e145a580d10e6e043c1058079102a1a0444c899d03821f9c0be87b90c2636e2068c821103e20946e288231b861a3c3448423083a105c087810d065e15d40e78ce11b4224c439d8e9c818b0aec060881f104a4e145a58a83083a105c062801101a20b7c19788251046208440f868f0d02107420786b908da0d543aa809f025636bc29985bb26c216f216fc8251046208440f8ce105be1ae4236875685bf208440f88251b8a208c9a78dc281a3207c41288211b8a208c6e18d5519c21cec79d9385018a207c4128b4b01a2030454182bb0022355416f88231b86208434786890846108420e8417081e1d6423687570d361aac35b82990ae6018429b81110a66311c07987d5039e0e946d783551ca233bc73942df9042207c4128dc51046370c670873b16961a4c3478421083a0a5c6338db105be1d6423687570d561104259446d904a207c3478681083a103c394872d06ba16f49c842f5825636ba16fcf1b1dfe099c70442bb903e20949c28b4b104237144118dc30d261a3c3448421083a105c00c801300360a5c6d8932b09561afc37986ab056b15ec19a80eb9b4235ec67040d1818a207c412938516961a04211841d081e02b41018d7917f50316210840f01a2031417840cf8d5a1bc2062c0c1019e207c41188251b864e145a583730ba6082c03c8421083a02b40628037002603cc0b18adb00c2018c442849d107e0a6443382c701d20bec63c40c5818a0ad46f18eab104a207c210841d1d760a7c07540d19d56207c41188251b864e145a58373041601e44108dc5102a32d417082df05ba393406880c504360b1c63c83b725d1064e973840481d709ac63340cf903e208c4128dc3270a2d2c1b985d3041620846e28815083a105c067803702c62224421898b01d61b2c3d087370e760cbc67040eb903e208c4128dc3270a2d2c1b985d30416033c01b8163110620f44648eab0842107475d80eb05324cbc75340eb903e209403c88211b8a086c1638c79076e0aea067c40f01d6108417880ce81d73aac759938503260b6c0759395018a0ad6357926681d702b4060881f104620946e1938516960dcc2e9820b00f22a0401b801301e6058c56d806100c62214131847b107e090c43388bf01d620dc280890108b5064e40f8825196a033c068c0ad103e208c4128dc3270a2d2c1b985d3041601e401b80f302c62b6c44282f5107e219c07440cf818a0b1c15440c59bc63aac412881f0842107414b8ea704ce319a060c81f104a4e145a580cf01a200b401480c51b2e03042718eb28183207c41280cf270a2d2c06880c117f600ac014841d081e35e2068c81f104620946e186930d02108c210841d081e042401180250092011c1018c4501922fec6bc8eba819f207c4128421081e2b6c67c80cf006e00840118027004a012c6b7850b01a21b2c0c982f11969064e40f88250d02103c211820317f6208c6e1938516960dcc2e9820b00f2205417a80b101e239344339393107e1d844c2879e81a3) (q (ReplayFast.packedGroup 6 0x20946e188211b8a031409283b90c561a3c211841d026e172c1048373022e06fe0b28aa7037d04fe20e840f06aa1b141ac4139818a04949bf40eb81d604de0b88b4a81d7207c412840f0d020314092842303fe2fec4108dc51506208c6e188150d1e1a242e983730252049c6d7809f0a5e16f430987610f0e1e043dc86a701d61cdc39d857119c21aec6aa40eb877218ac3f38ac30f3903462978572818b208440f88251b8a0ee431588231b86205420e8417018a20f44ce80d116461fac3f08ce081cb4a0c2b940e38d76113a068c0d1002a207c4128a8301c60394670811516964ce40088423083a1a3c9c4817081c7086c062883d11a2208440f88251b8a0ee44118dc301c63384072c1370e6e49e2071c73b06da0c92068c0c5107a207c41281370e6e038c07580c1103e209434984210846042c56d88211b8a18ac10480c5107a226409b873701c63d14040823301ca368434780d12589038e412881f01ca36843498421084603040858adb123620846e2862b0d1e1a24071857b085a10ec11980810a0e132a09bc825103e031441e899d104237141dc862b102a1faa071c81f104a108c20e868f02ea2d2c08a8ce10d261084060810b15b635bc6d880e3044e01fc63c40eb9ade207c41286930842108c060810b15b61a3c20e81751bbe00ec5a540e5903e20944ce88211b8a0ee431588231b86205439c87ea81c7207c41286930842108c060810b15b61a3c20e8dd7007605d45a540d1971a207c41286930842108c060810b15b6031441e8899104237141dc862b04121a2434080d1087608cc04081c11c5205dc4188e450c2a4e3a068c6af171a207c41286930842108c060810b15b6031441e899d1042371431588231b86205434784ab0d7e1bcc068807f18f2089c5918ce081a31a3c3448423083a387401881750ae615ec08785ad26ba0552062c821103e20946e283b9041203044118dc3102a1a4c3478689084610844418983018a33840688b4b0ba60dcc0b18161006e045c0858da115b600e401d8c671ade039410d822718f201fc07584b301c615ea075c2fb085a10ec11985070c4d039640a8421083a105c19a82a101c71cdc36587a081a31a3c211841d02e2260c060881f104620946e188150d26108c21080d11b5e171c0728adb021607a402c805b18ce03241b88e3b1d361e7c0d680e281cb207c41188251b8603446d780eb06e2039463340eb903e20940628ce101a236bc40f8825102a260c4118dc30b8e1a3c211841d082e05d409b801501d60cd439b87a0826f4ce420e881f104620946e185c71506205420b8011026e0cbc39b879c81cb108c20e868f02ea4ce440f8823104a370c2e389371042371431582091506205402f80531ade142c33c864f17f604d400840d1903e209447088211b8a0ee410488231b86205409e8139028204fc5fd809f06ce0f64202881f104a228c10480c11046370c349868f0846108420e817501a2039456d8059020e07a406480ad1d3638ec0d681e681cb209440f8a8305fe319c070c05300210346412881f00b6017c56d82ff18cd031647088a31106208440f88251b8a0ee410480c11046370c40a8693084610841b680c51696034433685c70b9e36bc6b7937f027a05045fd809f07b210140f780ad020e2b6c0728825103e1a3c20e83fb05fe038463381ef00be2fec09e92c081cb207c41288231b8603442e78d6f0b8e36bc3368883018a2d2c1b688e1114620846e283b90412030440a8e1d027a05045fd809f07b210140f782ff01ca319c02f8dd683d3016402d8c4481c724dc4518821103e20946e2862b041203044118dc3102a1a4c21184210ece027c09d8bfb0c9e19e40f480ad01c6041c56d4137903e208c41281371b85034640f8823104a370c1b688211b8a1cec40a89830f3a1e8444180c516961a3c211841d02ea05c407580d1026f04e409b8daf0ece027a075c05500a63112068d339270503161b682090ba604540b040c19042207c4128dc51046370c03c93851696082c2e98373018a338407582df01d60ad440f882501a22fec06093851696082c54186890846105c0e7817726220d140088d4d133606641e988471b72228432481ea868b208440f88251b8a208c6e180c519c21cec1d982b501822a0c40a9311002235340cc8db90c3e1efc3f340eb9042207c4128dc51046370c0628ce10e760ad40688bfb01824e145a583730ba601e45418815083a103c0928129024e36bc04f83590ec21e043ce8983107a22644428b991086004408880eb068a1adc3ab4885841618ac08a8f4490871a242118417039d20de76d87971dc519be74f8e9c818b031415a841d082e49e419586b9058e08e217ac20b26c9031615a881f104a03445fd80c501824e145a586930d12108c210841d082e0cac197821b171a1ae413e82270e6e31e417a866f013e049c41b826110822194421814f021a073c05082eb02112196411881f25ed210e40f8823104a370c34786811d8216f493e4841904620842b6872d0ea920de40f882501a22fec9c28b4b013e049c06280c11046370c410868f0d021a8436386c50eaa15b42dc8daf02ae3672337c821103e20946e283b701a22fec06288231b864e145a58373041601e440a8249196a0f6c17992e885eb208440f88251b8a31e41db82b501a22fec06280c11046) (ReplayFast.packedGroup 6 0x1a3c34485731586369202cc81f10422e7c10487371046371c049881508461a3c20e842d108217cc6ba85090d9a173c74d8f6316be00dc557848d07f210041b3837106e6241448589071a4631b45a789ab127e261c02c81711142262c4338adf024a050409d879901e236cc60081ad0b0e07aa5afc0931042207c4118dc70d9a3d8c74d8a8708461a4c34786890d02108420e81751c0a2d3c01d815d15be3aec0858c49021a184476d85f91b7d17ce420881f10422d2c6738b9f04121cdc4118dc7150e024c40a84230d261a3c3448681083a16040ba84b1169e039c1b985d300361e6c6bf80a90a0a18a497c8c6d0d9e3a6c7028f630f4205744c28ebb130e004449c810d0cf23b6c2f986111b7d1e6e42086b11046208440f86890d0210ec6d28755022e1cac74c8ea10c1e17dc6df45819042207c4118dc70b02164e1b8837318da017c5a74581892a00dc42087371042207c4118dc70126205434786810f362d3c2e985810d9e31b402e8adf060614345c1879d0ec216e46d985931afe10ec6d281171d322d7c74a4593841218a404080f110da21a4475896b1282221c33c859302c52e0e049850d0606208440f88231b8e174c10489851316261c49f8867111203c40b28081022e35fc21d8da48b03208440f88231b8e1e6c5a785d3092a00dc42082090e6e024c40a868f0d023a6c7b187a1022e26144c58da5130e24fc21d8939111235fc0b185050c5204942c08b6b8b7636ca3cdc495006e210410486b10e6e208440f88231b8e024c40a805b00be2b7c63683030a1a1b3c7b18f5b16be3dc43cd8729130a1d544c3843b10ce35fc04080f096bf208440f868f0d021d842c585b91b652d2e410881f173e1ac439b88231b8e024c40a84230d1e107418d836d17e21d642168b5f169e05d401b8b4b155f142436685cf155d2d7e358882310420c6c5f88759103e371c04981151d361b345a5cd7508762aea591c35913392b6e15780a895873a6c7a585571ec52ac67ad8f631d7616346d94a998e5a4962541c8231042207c34786810b7604fc691878d03a126760e88d2293071ca435589378d7a1a9a370c6e10d4d24c699e8d749237208440f88231b8e1a3c340841d081e16f41ac8db3013e1d9c0968ec091c318ac7a288990fd523562d6815091a3208c410841d082e0044223801d06561d62464c447002122a62148017092a1132420c6b71081039e073823283a3208440f926b03a236ca44fc20b06e6174c0b0937d0f4122664d28883927e227a23cc4290d261a3c23c8473108f1afc25941bf904a208c42340e7837e0b2407348478d7e1bca422c49500cd20fe39486a683a304ac76040e7882e1ac4214882310421a3c340841d1576039c36386a70e5a1ca4195875903a22fc2313c1f105e1039e214882310421a3c340841d082e4d7419580e70eb21d5c5f886a10e5a074621d844708ee004408685bc837f105c2078627074a10a439581bf0fc22094410869b0e1506fe395883108521f8436386bf1e321b2c04988310e56208c358883f0d12105c21181d10852207c210841d081e1b1c9a68e291d0606b40df4843904a2084387483f885220fc418872b1d921b1c3f0483f881e105c1d28626907b1adc35347e18d621a9a313c689082e108c0e8881f0c4e132c3f0869d0d420ab498e883d1da203ae0758b951706061c5af483d88521a4c34486810846103c0ff931301a611e423a84db028a10fc00840eb81d62f5c0be8d468fc3208c41082ab0d621d5c1648d548c4f208440f872b0fad132e34486810c290ece71d8edb035a3a6a1a2c429021e1cb490643259042207c3ec42df9042207c34486810c2a184439987d684e321144544233904a20840f4c6b10e15079e95a8722837f2e743678b688273125403241378126208c40f8d510d9e30e2075c18102f62fe2073c72926c103162fe8d908183030454c808515610306040808316d5024e412881f0d12108c20b80c10126074c5cc40938182207c41286930846108420e8417081e0314092809302164b4456d8b4b01ce08cc0408dd702ba3862073c81f104620946e18421081e105c20e80c5024a024c9688b4b0d26108c060810b15b620846e280e701d61ce439d8da119c24c146b78db10076375c03f935318f103ae073881f104a10842078417083a0314092809325a209c45a540e78d26030434484db0d66207c41188251b8610842078417083a0314092809325a22d2c1b985d30846042c56d88211b8a0ee43158209102a1a3c340873710821fac4ce883d126e260c3ce87610b7a36bc2c785931c6e38040738678812703140928821103e20946e283b90c56030454188231b862054349868f0d121a0420e840f006e04dc6d080eb02722d2c2e98373037e079c39b81e904664c1426d8d6f0ada024c3f58cc1133a311441e89830f3a1d842de835d1b5e0094127858f0b2a11dc7ab42b5827e09620f4c4c71576079e410881f104a371431583b9006e04dc6d080eb02722d2c4118dc30ba60dcc0df811524f233820dfc209037d03ae0628125104a207c347868108461074207817703fe2fec0be80eb1b7104de06281251042207c4128dc5077218ac4118dc3102a1a3c34486810846107420787390b96079c0bb81ff17f605f46dc86150c221ee429187e7134220fc4968561022e04da0f3c81f1046)))) (q (q (ReplayFast.packedGroup 6 0x207c4118dc70e6e039499c8b4f06e6016436585d30f4226144c3850d10ce082c21186930d0210842078037004e0094011802101de080c27d82f11802366c05c8cba83a3108c34984210216008408340e580b21b2c35887371042207c4118dc7104a2054211868f0d121a0420e8417081e074401b8ccb0b0212742f981d3173e08240728b4f06e6174c3d089851316261c49f89671112058c0928367177a1bcc35e85c106ba26721b3c6cb0126208440f881516fe2b7a072c821103e1a24211805903a2160425283670d62208c543868f083a03922f9c05903a2160425283670d62208440f8823150e108c3478689083a17cc5a780e582e2191435080e50ea917ce03c81d1006e016436587371042207c4118dc70126205410583730ba61e844c2898710ce17cc5258ade8be7208440f88231b8e174c1b981d1006e082c39b80590d9620543d0898b127e22240b181250b021274358882508461a3c340840f01e6017410186f318021af409485c11b65160620b841d00b20744412882301920a4435888210de21a8492b436783a2016436587371042207c4118dc70126209440a85811aea03242e78053009e2d3c56f837306cd1606410881f00b21b2c39b88231b8e024c40a805500a22d3c56f83730ba60d9e3d08985130e259c5bf41d180b21b2c35887371042207c4118dc7102a108c349868f083a105c0ba8b4f03a20d9c092889f0b022fc425580e70bde006419545ef903e20845a78a8708461a3c34484171a22073c5cf811701ca36922c0c821103e208c6e38423083a1a3c0ba8b4f0ba60dcc39b80590d9620543d0820b06ce07444c2898712722a1c42085810be610ec6bf80930a0a208440f8a87102a108c3448681082e34440e78b9f0c5219e43088dbf0bde17d476c45f39042207c54381d10b02205439b80590d96108c20e868f02ea2d3c4118dc706ce049444f86b10d12105c6d28451022e2e7c0e7810d11a1160621f84431a3d0d9e0e880590d62160424981bf0d7e0d9c3588bf100b2208440f8a870d1e1a0420e8417081e0cac13f835510ca341c2de436780b2160435f881f1042108c20e868f02ea2d3c41183668b030744410881f084610743478175169e1a4c25588410b01161e411881f0d7a1e222c0c68f0d0216ec411881f15060d9e13b87290f1109de410881f083a103c59141d19042208c20e80590d62209406486f10d421b043ab931926e103862e081d080b3208440f88231b8e2a1c04984230d1e1a2420e841700b2073c0e980e104ee05d45a783671aea1b3474d8e050076057456f8ebb011e34421b3c821103e208c211868f04ee038420b868900b2074c0e786b1150e1a4c25984b1265621040088191033204346008dbf12361ca436187550f1210ec2308d7f096a366a13bc0e1082e1a24211805903a6073c0bb86b10e6e208440f88231b8e2a1c04988150d1e1a0420e8037002600449888111032206640868d53180236fc0b8891b07a6081c3248b4f0ec21ca41b985d30f3a1d544c08573135610b44508aaf03d635d4094849516d503862118821103e208c6e380930d0210742079339169e038401280230042080c60082771aea1b3475d812706aa348a13bc0e10046009c410881f1046371c04986930d1e1a04254804b108231b42dd86cf1561038640f882126722d3c4118dc70126108c349868f084209dc6ba8bc7096231b40168c6f02122b7a02cc821103e208c6e3809308461a4c210805926722d3c1b3827701c235d40858bc715be11fe6378c6c86cf208440f88231b8e016499c8b4f06e6002c5cf8737012620542118681081e00dc01380230042080c600847f1aea1b345578e9b1d7639b421681170252075c1b38da51b663b6c29781a288ff1a4c34785810951038640f882100b24ce45a78005173e108c349868f0842038413b8d7509621e6c0168109014509de40f882126722d3c070842d1046371c1b9873701262054211869308421b345578e9b0076057456f8bed1d750386410881f08461a4c347842109664b7c6ba8adf0fc600b40844059903e20845a58ce71046371c543809308461a4c3478421083a0164070817509662d3c6ba86cd1d360d9c702803f02ba31b475d82a1021e08b400840e180b2207c4108b4b19ce208c6e380930d261a3c07086cd0d9e35d463684a900ae0174073841d082e4d1c05040e19042207c4118dc701c2174c1b9803700b22e7c1048737150e20542118681081e3a6c1b387a1022e262c6d2893f1112058c092827700260044088853703fe3b6c6df817d180109de13b8821103e208c6e380e10ba60dcc01b8b9f04121cdc40a87a1131624fc4448163024a01641b38f4b1d362d2c6738a870d261a3c20e841701ce0ecc71d84a91eb604440db8d7508fa11fc9a4827d065509de410881f1046371c39b80e106e6174c40a87a1131225ac46280371696339c049841d082e31b4180827704360caa200c0130021038601b80591042207c5cf82090e6e208c6e38093102a108c349868f083a2d3c0b880e10952016c02f80e715be31b403c83030a1a1b3c1b880f106ce21ac2d6893f1b66262c5ba40e188461074347881f10422d3c0b880590e6e208c6e38093102a35d428486cd0b9e0d9c08780e118da0c041b887a1130a261c4b3872281c3207c4108b4f150e03821b3c821103e) (q (ReplayFast.packedGroup 6 0x2e7c04980dd0092208c6e38a870d1e10746ba806300ca1b340b882911a220eca070c03701261434181820d0136114c410881f1046371c03c80f110da21a4475896b1282243444380e11aea1b342e7848a81c300dc04d804900b2208440f88231b8e024c40a84230d1e1a24340840f092a12742bd8da50b9603842fa8e711ede3d3c367855d18da19e402f8b4f0bde0dcc2c081628beb208440f88231b8e016434786890af636942c9c41d082e11b2070ce9d1d2219bc2aa86c304ea3a62055c09b00b2208440f88231b8e1a3c344841d082e038403c8019037e35d40558e9d08ca124c2bd847f9b4a11b639e927088cb016474e8821103e208c6e3868f0d12107420b866f0d860cbc673873d1b4a15d413ac731245902ae410881f00f206fc6ba8423083a1a3c0ba8b4f01ba026c02480591046371c049868903ca2e7c08b8da50af6124c055847e837f207c4108423083a1a3c0ba8b4f00b2208c6e38093007617d470486451bbd038640f8821084610743478175169e086c04d805901261a2420b81d304ea2e7c08b81151b4a339c2bd86bb01c201fc0408c7d1afe089c21d8c6d037e24c2070c42d1042207c4118dc7012610742078dd70bea00e46ba8c6d08763c1c421409b80b2208440f84230d261a3c3448421083a105c070810915be026c0ba81d3169e2e7c13a811524e109d670c8ddf01be392204dc821103e026c5cf80790d26108421180e102122b7c4118dc701261a3c20e8175169e11b42c9842d0bea35d4232803918da02ac13a446581c2376c2328dfc8beb174c2868303041a1b3401d80f1091a21b4475890c8b27207c4108423083a1a3c0ba8b4f00b21a4c34484ab0af635d46d2803b022e377a236c0591042207c349868f0036006425585f308da35d204dc0491042207c54385930022026c04c87e318f9164e410881f0b2635d43498421084603840848adf0092001c02c8821103e2a1c211868f0d121a0420e841702ea073c5a78d110222066401d85750b7636fc7008da50a4a36ca2c9c04901c21a3c34984ab0036079413ace4908ca3a520f2c0591042207c54384230d1e1a2420e841702ea073c5a7801102224c2419781b99b4a046467340e18092208440f88231b8e2a1c04984230d261a3c3448681082e103c01b82750d961b343678d7518da1e6c254805f00ba015c5a78adf04160dcc2e9850d01c203c49cc886b10da21a449f88eb12d6239c4a0888702c604941018c01025236cc2dd81b901564c840e740ab80b2208440f841d082e2e7c08b81151b4a339c21d8335044e02aa0dcc821103e1a042078423024a080c60088150d12105c70a81d303c607945cf8405037219e2070c81f1042024c4118dc704ea1b3c636859304fa03822c9c0790126207c41088231b8e09d43668d750d9e31b402f8b4f1d120164410881f08461a2420e841703a60cd41b3cb9f022a339a13ac821103e208c6e385f50b2617d43cd8799094a0d9c40f8821006e21944b788eb118e25a44b589891046371c40a827518da017c1488b4f0ba617cc3d0486581262054391427584ea08fc07047e390422094157870e86cf00dc02c8821103e208c6e3809308461a4c3478689084219d4339850d0a0a2b7c6bf810700ba016c04b809500f231b45a78c7d173e0dc41da82f5022e0d9a3cece9b066a0c84673479b8126208440f8301060631b402e8ade8beb17d43ccce6d1eb61196410881f0d261a04232464580b2208440f868f0d1210b42af83668beb208c41280c90512038634986810842103c07045f380b2208440f88231b8e1a3c344841d082e0cd42bd8ce70e7a36921b3c57b1b490126340840f0092009401386930842038627d82f101c10126410881f009235d421186930d1e1a04210841d081e042456f8367006600c40b98203169e300401d8ddb01620bc465d43678126208440f88231b8e01246ba86cd0d261a041b38e6d1eb6119627a84e51b350d9e3498421009220944118681081e032427d92f301c3208440f8d9b0bea024a024c04901c106de6fe80df1c65038640f882101c2366a072c93f10d5038600580051042207c04988230d1e1a04210840f0e2e32ec178921504a600bc0128033169e348c95f80e080b3208440f88231b8e024c40a873700b21b2c0729339169e082c1b985d30f4226144c38867036e01e41b3804715be0c0c28680f1007600e46ba8c6d0092366c9c585f480931a4c340846509f5011e412882308461a4c21081090092011c0644367836e01e4410881f1046371c39b80e526722d3c1b980590d9620542e987a1130a261c433820b012602b40e8926115bd0746181850d01d906de410881f1046371c39b80e526722d3c1b980590d9620542e987a1130a261c433820b0126108c3478689083a105c0e98b9f03a22b7c181850d06ce06dc056802d005603b4077807f010200ec01c8c7d1afe35d4636931926161d620dbc093103e208407281d115be4ce45a786930d02108420781b70be600c401784fb05e2493a2fac717197517ce2f980df1c92057472645f39c32057470e41b7903e208407281d115be0d9c049850d082e1a2421181d3173e208c6e3873726722d3c1b980590d9620542e987a1131624fc4448985130e24e41058681081e376c6eb8ddf02c606dc09286790b03080c0f28c0086cf024c18188151042) (ReplayFast.packedGroup 6 0x30325a5ccb1181e1b4c648499d83e200a44ce82f6964704340f8815895bf04340f881a8958725242964ab18d46108c34984210052054400880d727022abe026810a949720944118a4b250e33d43678cf6950f3bc400a8df495073cfc19f8eae949720944118c2718521b3461149aba4c609124cec6a300222626211868f083a053c0268174930b342c61286cf1a1926066268c4f0d9a30ea4b3c823103e3114635494d8ffa1c7a2f7c823103e17ba49cc8251046327c64e86cd191d24de6c487151b0517be2f789370eca1d8c6434937903e208c2f7809f0ece329a498c02903e2036a48dc99112b1243694b824692171b3462d49079b521ef46d54905929a1a62468c7690f91231e00a8010918b370463286d31ad9230635186930d1e12a425888a180424a2244fc821013e33ac3dd8cec91131f043df8048910f21a46c8886d8f7a363a435c6a30d36006c22648699042207c6988d370f7634d2433c6930d021b1c27947198e321c5c049486584324aa2431c825103e2fa45f2871517712176535869890871a6c412882109ae1c22417cc8f1aba1c546ab47e3976e2b1a035c1d7017e000c417885c80d301ac00280688f3b00ec17d807f27311e6e1e481d28f33207418086d10e45192618781068c8b1c74260924112c117d632d88128be719842dc45ef9912492c65245cf8e361b3c3b644af8a420c5c08444ad895a1a3425745cb83da22844d58863112e03b41ff81c08b27145c31786968b0f084c09e82028a73147c083448b8ea218dc3fc447f90420e043a687b283a708440e940c381864c42236c3b90fd111963978936889f005c3568ce480b305041bc805887a71acc22643678bae197c288869685ef00a406a41cf84120ed403f81c283230c84867418b80064a740c5409b86e6174c33c936f02c101662ed81708093207c410804906cd012e26d931c80930bdc02480ad1042207c543809308461a2420b804b006e0084079801115be026c10683030a1a03bc5cf8863039e4c440c88199135605dc6a98c011b7e22841e9864903d9012e02c841d082e207c410868f00961a242bd8da51046371c236881f1042108c20e868f02ea2d3c02c804b0d1215ec6d282f700922a1c20b8e091d3a045c0ae8b9f1d7a073c1d9c0291a210bde025801300320bda1b3d33701362e7a13bc72f0fad026e02580591042207c3478689083a105c2bd8da50136046c938409b9042207c02c868f00961a242bd8da51046371c20e841708da3a72025c04b00b2208440f88231b8e108c349868f0d12108420e8417002e006c00e81d302160cd40ba8b9f15be339c5a781151d3a377c39e803b1b4a110c6ba404b9042207c543809b009600420f2c8c10489012e40f88210846107402480290d1e00840b98b4f0056012c2ae8681081e0d546918eaf025636cc2dd85c10d7a4a9204dc1e500960164410881f1046371c211868f083a105c04d8e9d094a05d45a7827708fd0796005804b1042207c211868f083a026c2528175169e09dc6d2811703ca2e7a13bc0590d1e1a242ba85390a66043c2c382768137012c35680591042207c54388251046108c3478689083a113c37885750d7a14cc087827702e22d3a025c049015a0164410881f1046371c04986930d1e107420b809b009636942e583670d9a1b3c6ba8c6d0962017402f80370f362b7c5a7820d0a1a03bc1b9886912d6221c0b2811924e10d9e40f8821009636944118dc700b2164c7b7404b9e6e026c02480ad00b2208440f88231b8e2a1c04986930d1e1a2436686cf1aea31b4258843b0886012c02e80370f3635fc0088adf0a0a0834077886d11d625042ba85330a6e36cc6df861d262d0b7e359844e8137026c0498821103e208c6e3875f1ae906e617582ac813701240168821103e2a1c24a809b003a06e400841bf85be0c920dcc0591042207c211868f0d12107420b81bf021a04440b88465065e15d40dc8b4e837f0164410881f08461a3c344841d082e05d423281cf065e0d9c5a7409b9042207c4118dc70126108420e82a118da1b3c1d940499042207c4118dc70126108420e809b009206fc245855d1cda1b343678d7518da160624a82a08abb209441186bf019f124c06742758d8609d2245c059037e39c402485f2837f012404d81bf0916127424982f780b2208440f84230d1e1a2420e8417066a05d42f9857b19ce2d3c17b8e9c891706fc024809b00b2208440f88231b8e024c34786890842107420b83350766339c3678c6d0542125402f8e890af62d3c17bc1191b4906fe0248821103e208c6e380931aea1b340df82f7076701647b78efb1042207c20e84170f390bde0498821103e35d428488231b8e173c04d84530d9a122c485893f1316012402c8825102a107420b86bf0de21ab419a85f31bf2339a0dfc821103e35d42118693084200dc0848adf01be06fa055c6b524cd012610d809b00b2208440f88231b8e2a1c04984230d26108420e841700922b7c0848107002a02ac6ba86cd05ee17d435d844d012e0386197823c81570164410881f1046371c0498495093a01742fa8c6d0d9e3dba024c09b00b2208440f88231b8e024c211868f0d12105c055801501c2074c5cf8049092a12742bd85f51b4a3dbc74e8e3f02361b3c03f8ce718da089c63e40499042207c20b8689084602ac00a80e103a6))) (q (ReplayFast.packedGroup 6 0x314056840f08420bc4340869309f6208440f868916d63cac6288c29121613ac1708ca319421eec3078c9a96d70314056840f08420bc415683a316d64ccc6044c51815a103c21082f10d021a4c27d868f0b723cac2758936930b20944118984985f2e0c411882118a21ef461786cf1a65242e7b0890b1ef530a66148f1c99231a8c210841d05320a7c00a927298f31a8c349868f095212c462dc01724e530467ad8f710b163d8a5b5c6a11042207c3ea83a30bd24ccc7898b6b1e3930262758f1296972d2c5af8c110d9a3022614cf130b163c52433c82310ce30a25b5d2811e29242e2c58f6a90cf208c5b592851215031672f80c50d8e1a8c175802b0552219c62d8010987f1f5c1d186890c221f52433c0c500560bac61f881f0d4220843eb83a308461a042078c79021e219c0ff80da98f3207c3508821187e1f543eb8c6f874611e261fc0c51cbe0bac61f82a90d4600ac00886c718b531ae0a88aaf01a930fe00580c50d8e1a4c3408417081e0bac15683a5033a13cc06d4c2996d6358c3678c3e981b0894455c699267e22aa062c6a11042207c63580c488f31a243408610818b031436186bf0d461a843448681083a103c63783571cbe00b49a48011185231e42a2854908f22ac459186149563103c20e8357156111e634d868f0d12118c2218479002a303263cc6c3081e10741ab86bf08ce16b4558ca83156126260f8898898531a8c01680110d7e4d24361840f083a0d5c63c8c29164607c423589899312035a63cc6c31e7e105c20783a50d121a043078f430d86103c20e83570d7e324c63c8f371922318a64cc7fd013e259c78c833f1d75324e2fb85fd1db1318e411881f012636f43678c629923209441187690eca369c6da8c5f08ce1b446b34c6f818a31bc647c6890d021854088860e98df1b0c207841d06ae105c6378111021e0e9454182ad05b6227c78f8ee5043201dc914489f913e222463c4c6f8d861afc637810d1853103c20e83571506027c340868f0b7a208c6438f731ef63dac761858f173a34343678c291849321e04f8c7d8ffa3cfa637c417081e0e947a182ab0d86103c20e8357000e1a8c350869b104a208c41086930d1e1a2420b8c6f18f21c2405582cf0656136c3ab857505be119c4838f3f1046207c3fe87671b7931e6410809f113e1ef468b4c6fa4fe3cca636c8251042024c6db87bd1a810316062881f0d422084635c7d7074620c47854c5198a21b446ad4c6788be1c7462688fc98cb007411c4c5b8d36209441084230d261a24340842109e60364048810b002e136c3844c59a52e481a417c825103e20ba627c821103e361c6c487bb1b01241e410881f120e222469f87bb1a7921b6410871f10d2222443644cb899623f2626c97b12b5311e2fc8d809327209440f8f6909c617dc4c94c45924a3dec7b58ee5187717e49404c39813e1c4c6854bb9a41223ba5bac7fd0f9126763698d929327483c64d49079042207c4838d3a827f1f249088992818b397c0628f2b027e230401486a31046207c5dc810d03e200444ce878d02a20cdc5578b7505ed2abe9c084230d261084557499d8d4600a4086801103e21a6c41288210f0e26740a78c3924d2068261cd381266d2ee6411881f17720cdc3c6857d1e16138c616c219242d30a62108c27883a2432609c825104635946da86d318b92ee620b840f074a0ab45bac2db184d2306411881f0d1e1a045dc413f9e561af43518823103e2dd40889349118204fc3c68f431562304c7854b4b904a208c5a54c138afa044446086a326921a6c41288211e6e259c6148c2d24d2259c41288230552304c5a54c2d92ce0aac6098b829853209434986810e32090438a84f318992ac65258f36827f044434986810f0e04fc0f884f315612dd6411881f082e103c1d282ad05b62dd43c68337184f3c2c5fdc21926512dd635e85af1e16103c340842303fe15f420b83a5055620944108f431e6e2fec6098c271a962dd43dd853d1a81309e3518825104222243de8db70a7a4d2446088c498270864157871308be23e4055898f1de222ac134822097f73cdc76882ab0d362094410881f0842107420b870901564b8c14c80eb12ce14f44604b758d46208c9a488c1185a2e0c36886cf1a5124360558298920324cc48085fb89c6117a062ce5f104a1a3c340841d081e0d5c79580c50b7217ec5918a8316ea027c6858f3f14821ff43898715121a3c7a591c029164517ee34786810b723cac79f86810d12184c40f8f431da23ccc3fe858b0bf636aa062c6c9081e10741ab80c50222304c5418bfa98271a8c211868f083a00a40f88011029e304c02981749827209441184230d1e107491580c8818b03147954c0d953215ea062c6810d263cfc27980c49803117c7a188fd0ffa132e4bd895b0e3d031640f8f431da21ff426584e301892fee04f8b999e7e1ff47a14b9596ea2e647af4b75972a2dd25f8cd99193e2fb638a8d92926f209440f893719312f1e67f809e977304fc2dd878c973f33ec3b28d84973b20944118dad0eca342a5cccf570b1e3aca5cac58b0b2a3ada5b5c82516d52a0e5418f0a9707259c4128823118a1ef46168d490da6349a462c825104620844624b759ed216347604b6b98b24a146b049679046207c0498c4512ce1b446b94b5f8d9e1b446494b4f9042207c60a8c130f76) (q (ReplayFast.packedGroup 6 0x4ccc795899305b60bc45918a83172a243661c890c93274ccc1d1868f0d0216e4795869309e63d0c34486810c1e08fc207841d06ae264c2f78719153224da5f2c02326892f6621f84aa9757011c411881f0d1e1a0420e840f06aa16ec3c84ad79046207c47d88b908be31bc9034ad5808e1aa49474ac788be116c9bc848518b6383254cc58b1e6524365418b9518b1218e02392c89087011c947869d1085218690d845a9087011c411881f0f161e24237c3370afa3162220c93310c1095e10b8c0c818b165422f404b8d261a3c22084a8808f011c20e86c704ae108435f890c808f1a4c0238257049a0944360846f0d461a6c3448421083a0aa415680c50222004411482a1002e004c02540c58d021a4c06280ad008e13ec12b824d04a21a8c35088251046208440f8423082e103c9898843074a1f542748863002232444ca8939158e2b5a431c6810d260314056804709f6095c127824d0d8a11bc087853d10c624da023c0c509d20314056840f08420bc415682a90d021a4c27d825708de1a8c350869b08461a3c344841d15aa2eac0888bd9008e080c0cf85490a8e052400882291532326a5ecc6bd1e7d011e062840f083a1af41ab80ad08420bc412b88251046207c2118693185e011c148810917b1011e207841d0d7a0d5c06280ad08420bc46178257104a208c40f8297008e2f665f38ad70eca33fa023c257018a02b43518047009e00425d5c40f083a2b5435e8357018a02b421082f1055a1a0434984fb26663c4c78e8bab193248d256ac421184e095a431c423015a4c4c4318c991dc6075c76048c7804e231a563cbd901622b1c3668ad497b32f943668bd897d30b8478e4be797d202c456c4ad797ce02c456b4c9b852e005c2bd406b80e601aa64cc823103e3264924809e99331d8c3b48d00932b108c34984210212004c0834257932a1b0412b8f3690871b0479b42b58bd2491212bc9950d8e1a0434980c5015a13ec64c8995056a095c3638693018a02b4360846f08461a3c210841d095212c46488017021e05c40308843020d0ad64ca86c70d8211bc349868f193612c46488025021e0ad264dc0c5015a265436386810d2613ec64cc4e91301324636386c10d461a4c34784a9096231e60129288932b03140568421081e0bc44ca4c3f8f2e1dba4c0c825130230fc36986cf1aad30fe41288231b261b446ac4995818a30fc4ca86bf0d863c747b882e11696118c604c4e9105d265661f80c5015a1a4c340899518f23c7435e84fb181220bc78c4c79932a30fc23780c5015a20944118821103e1a4c340929509f613a4651882f194231e435e80c91ebe3dec23d87bb00ea4a6a63cc0c509d211bc94a8823103e1b247ad8f730f7601d42628911132223ec45c845f24a231be2be83370f1930fe2378995187e1afc63c85ef18de119c94a8b4b1e3131e63b0841d081e0d5a637c6bf08de17bc23385ad169632647b94c3f932a1d8406280ad0d261a0420e840f06ae13ec2748c2f9906208c40f8ca30eca327a4cac9951e152eae06286a11042207c20b840f074a3b243ea807316d717a42624a4b821e05624cac2e1018925f622f876f11fe23064af897c844b085c112486792be2652417c8251046302c64f86cf193911be46086c708421afc20e890d018a02b446086c7081e108417882ad0d42208440f8b6b11821b0c20786c7083a0d5c23780c5015a1084178882f0afa1afc23c85ef1e7d11e6411881f0e320b8478c8f1d1e3e1ff40498d990d9e314a237c0c5015a2304363840f08420bc415682a90d7e1a8c3508821103e108c349841d082e118c2378a4b05320a7c16382290022041c0318867074a11e43ea4a4b818a02b446086c7081e1084178882f0afa1b0c35f841d14960b845a58c2f1ee1292e20e840f1e323c744b3876906ae292a4cec4230d02103c100810d040520be41784e9018920be460882f08421b1c35f8c2690cf108c347841d021a05c2417c0c5015a2304363840f08420bc415686c30d7e207c433893708ce20bc78c8f7105c2328c3fe8bab1ee520be4178825104626744b34867818a02b4363840f08420bc436186bf083a118c23588671e323dc41708c2f86ae17ba5c1c41d082e0cac41288231042364c6ca934f19a12306340881f0d42208461f88c0933b260464d893891831a0434980c5015a230427d86c50d822674156824d18de30444858b951922043463c8b8312ce1c4c6174c9191821b14637890b133a1a0434980c5015a13ec410881f0d12184c2748c93110d31be460899d055a095434786810d8a16e4344860f0d021a4c06280ad09f6208c40f890709d23dec5cfcb9f1b112676347868111821b142dc8693018a02b427d86c10d3620944108417081e0e946378c11172a043463c92690d4600bc00886c1104a208c1548c91049e259c5a587190e2a20bc4ce8980992300bc210841d04b20554114805380a60a82637c69b104a2084934868f0d02230436285b90d26031405684fb09d224da460c0c5015a103c21082f10d42208440f82ad11822dae63787d491832dac06280ad081e108417882ad11821af420b83a5021a31e46488ca516963cda652cb6b0d7a23046488c79194a03125a5c8231695329617080ad081e108417886810d2613ec41288231e32302441789671302326e38a899c93032094411898096d7) (ReplayFast.packedGroup 6 0x14a025c42b0d121a0420e840f173e0d6408792ff00963cdc5cf8825104626045638249126e24e43b18bec97cf10ac0238417081e30b45f383a50e6630e43534a99829a012478586930d0213cc410881f0d1e16e42718c4715320e8c3eb87d9055a1a942f48c1118972e7c79f4c118d1e1a042dc8693083a103c1ac8253049204340088c4b1822260425480170961312e41288231b0a360c62586cf248e3d8a54ccf3f00921a4c34084f3029a3c2c2718c47103e208434486110faa1a743ec868f0b722a64412882124d224da629c6810d12184434785b9083a103c1ac8b95173e36047b485f91dc5311e34786810b7220944118f7b1ee6242c5cf8d85126e360c367824918952f1e349868109e6011c410881f08461a24210841d081e0bac015824701b60364616825d06b2050c3088c470faa0aa43528bc6988f1a4c34084f3124a1a0434486110d1e16e47b5890b188e3b9261cc0470842107420782eb0056091c06d80d9055209741ac81430456004402782a0973f3264411881f173d014e008825f029e08bc0294ac79046207c0498d990d9a3572024cac708561ee40a686930d1e1a042798c3900922f9c27188690bd2323c637857d0b82314c7368075246d31be3dc868100921a4c2798ac70856053461c8be709c621a46478c6f18fa3cda5f3c047083a103c175802b048e036c5f3814306b1012656386930d0213cc21587b90d1e105c20783a50222138c02485c118a63cda48bc075243901260a68ac70d261a042798c390f72105c20783a5185a138c088838b085631bc017801118fa3dc473680750ffa01242f484c50f924aec48b4049903e208c6cc80490856107420b85490a861cb492f832d1ede1cec6694c7d8856314e63e8a639046207c349868f0126366436786cd18a6298c6ae4c6f985e1074207835919323cfa617c81f1b121ff47398075185d31ae0e98c45859e0aaa61cc823103e1a4c3478f191e3a1ff427180931b321e5c3668f1b1aba21042544c2f989e117c2f48ad6985b011c20e840f048e2abc1ac4c278542013c06a4be7808e108c349842105d600ac06c82a504ba2f1e0088091009e042a5d9c047083a103c175802b048e09741ac8d7d03e231ac0084ac78d1e1a042dc87b9029a208c40f86930d12108420e8417081e13cc307899311722e546088a69074a04345578ac70ffa024c27189591b3202ac36786cd18a635745f282a0958f1a2434087b90c1e3da473984e30bee01d44ac8ac715af48cc2624aaf85d624c245cc6930d0213cc45c49938d121a043dc860f0d1e16e461488b989c6313a1d6c02f02b10e4e04e8010848f0bac0158260829b208440f82470d3a05341c98bb31ec10e4e1c980470432091c411869d103e1e2c19b87890afa0eb21c9c14d07264a547a143938d1e1a042dc823f081e10741ab814d0d2613cc45c890d07262c8c4c98a6d87460ab24c9c90b18a2397a486c831188922e611f840f083a0d5c4128a83178e2432436c2f105510eb61d6886d08bd0eb610c8bfe827f1ff409f414d9e56091c11f8047075a4a94534869d1046207c02387890f1608fc9528bab029605340a386890d021ee4307869309e61a7c21184172666068c00888b909d2397c99380d69173011c34e8823103e22e2436c71926510eb61d6899304321a644a2899111f608fc207841d06ae1a4c34084f3084229b4436845f08b615f464c847b16463dc41788e5f05c224e2436c6930d0213cc27493751cbe21b4543c2db1261264e4c98a6894db103c20e83571506321a4c9d3330726264a531cbe50961241e014801101ae2abc0a7878102a1189e1d18276848f241c349868109e6091c023823f254a2eac3448a6304ee3dac30786271ee63b942fc892514d9189e210840f021a06a431382ac94db2094411881f1b2236346c586cf0e2a219213bc821103e09da531c90726660e8c7a1490794c6091c023823f254a3d5c2fb8f5b0d121a043dc860f0d2613cc210841d120e21a4636871301560a64631490794c6091c023823f254a1a043dc869309e62eac4128821082e103c1d2890709d2399c9348930920f241c7ad4a63848e011c11f92a514c629a634486810f72183c34984f3110f138c434c8691112221a531c681008e08fc952869309e62eac27187b9082e103c1d282190d3225144c88ad705b60b844988e5e92b3208440f8a6314d21eec5364907821a1a4c34084f3104a208434786890842107438480ab0e160b3c14c84db1302109c21f927491731e242be8c2c910f208440f8886848f091c94a8f430d261a042798247008e10ac3538f2b0e5a3cfc411881f0ffa3cdc79d879726d121b6215823f04321a64432894504d209ac4c888b9240e2a0c0878029150e00421d6c8311e861a2441886810c2a1a4c2798f2b2666086434c8945132225641d682db09c621b21d6d33305590e4e11f840f083a0d5c34786810b72108416d82f116462432123c68f0d0216e411f82191042108420e840f17ce0d5c4838177055a0b6c17880ad16462a0c5ca809f048e33a468788bf07aa1ef41d68933072621fc46c899f114624347af8dcf1d661ffc0f68132921b08fc541840f083a0d5c34786810b722e54412890c920f1a3c34085b910623cac62286810d1220c43098907181b2a6479f4be78d1e1a042dc823f104a108420e840f06ae))))) (q (q (q (ReplayFast.packedGroup 6 0x8540824103842a040a084c21502111136213844c820f085408341cd842207320e5c2110395080e107820283ff083c0ff4727904a1c9a225c4270895114621384508a8b10ac2a245438856150a2a0c42b0a811126213844888ef10a423b4473885211ca23ac42908e9151e21585468a9310ac2a44175842605d20b7c21302dd05c610981708f6f208c3db4813903e204a3dac8230f691ece41187b28f63208c3d841fd841e07f2100c20f0401204640f8810901f207c407480d903e2032405c81f10151fe641087f8895f0854257444f884e113a02cc21300b11e4620288e3130e230a37cc4050cf24bbc474459191be101227ec40511d623a227bc1f101ad108e07980a4856b0864716422f8b1608ba13bc6992416256a0dbc4fd0cfe13da025c4eb00d50126025804904ee1cc42158862809709dc2158049008e012c0b9c7332591012e02488251042207c21186930d0210842c8804b09f605cc7338f611ebe1ff43548ccb056a042438484d709d206dc56c42b5971a011c41288230de6332c6d141738092164420e840f02e60d643548277085600bc08780110092011c41288230de20ad4379417380921aa42c8804702e600bc12f827708561be40088049104a208c37882b593024c720b9c6f9009216445c693630d021a4c02584fb04ee108c347840f0b82080c2718b9f1ef639cc7608c2f00ea0ad421584230d1e10742a487910d3a04ac0968ccb02e62bca37cc6810d26012c27d82770d1e105c207810f0222323c2e083a509c62e7c443404b8b2209dc2158049008e1074207802b048e0d640878011008e091c175804b02961be22c8cf2b0d261a042798277085601240238421081e16441788e5f09d23d0c421885d0afa14ec22f86a711f61abc4c89363254d2176349868109e6103c20e859106ae397c2748c4a9087103c20e83571042207c20b8869074a0444421857d08be23ec4c88911128a21745f48075194632bc3dd8ca090bb207c3fe885c908710ac0238549173e1a7478e8be9251d1e46410809f1a061eec67e45918d261a04279827708561a3c344841d081e0d5c3c88615191e1644207841d06ae210c79f47918d261a042798790910f221c7bd484389c62e7a3c8c40f083a0d5c20b8f431e7e1ff4271809f193221a45418c01150e0e922c8c5c10052262400842779042207c34486810b221e4439782770faa0e8c30847919e5601243c8868f0d0216e42c88047104a208c410881f0d261a2427984e3108618441d187d7055a1a7437982491895241e22d88b9a42622b2421c7910b221ee45e384e30d261a0427980490d1e16e402388251046208440f8423081e1f643ea83a30d3a080462986f3199600bc4218249181a24da421c4230d1e10740ba81568f233cac2c8840f083a0d5c34786810b721ee40248047104a208c410881f08423c2c10c890d07461f5c156869d05e21bc43798b2308f6098c5ca8a8303c916467958047104601244128591103e210c45c83530f161a74378847b171a1e442be936308af138c22b48b98d02164442188b90092011c4128823103e1a3c20e840f0b761e243c6869d0de64bb434786810b761a4c27d84e3126e3ccc2c68eae917301245c68047104a208c40f86930d1e1a0420b840f05d600ac12381b904ba0d4c1d282890b761e2434e86a50de2368c279804700560bac12e805301b206746248bbc8df3011c412882308461a4c21082a905ee0244085804f00a21be2421c591009222e44838f1f1cee138c4214907881e108445c82f10d121a04307869309e616445d58049008e2094411841d082e0ab427183a512b20434483869d0de21bcc5f280ab052d210e170884291731a4c34084f30b222eac0248417081e22e478f892510860b6c1568931074922e62c88bab00521a4c34084f30092011c41288230d1e105c2078a69074a07c406b88b9120e1a7c21386f10de60174255490790c6012245cc1f1021a1a944834591927229cc0248b8d26c6138c2c8890b122e39da2c8c4e30d121a0430780490d2613ec34785b90d96105c20788b910d225645ca83a5005e043400889951e7e207c40a87fd0b1616442c180931b222b646e885ed0a1a19e449d896b12d22dfa539c9390092397c62884eb18520b8456a49938d521bc24c0c6930d1e2f945ec49398d261a0420b840f09e624e40dc8c2d074924e634486810c1e1a4c2798f43081e10741ab899309c61a3c34085b9189e21a45ca8b232665053610b88ab044101260248f2a80a70bac01580da8093014c0248731008e208c40f87890afa138c22f88fb1322251405593630d31014e024814d008e208c40f868f0d02014c397878b0f1216ec1a98f0a80a701240238823103e1a3c340893900a616ec01783530f16098434e89811e85298e275921693032094410926914d1014e0248939103e208c3c6835309c6014a49cc14d1e1508be2fb924680a73d0c410881f1e663abc2c6924708be23ec4c889450d3229cc3dd8a7680970bac1568417081e2ecc1d24049809205340238821103e108c349868f0d02103c2798f0b153210ac5f384e31e861ccc35387d50c1a080479f804b0b8214f40298f37005e011c35386930d1e0044117824913021114254422f805e011c12e80470d4e108420e801114c608bc150805712721f8438a8b8280a700bc0238421083a) (q (ReplayFast.packedGroup 6 0x1d7c64a494990461a2434087bb1292183c65549498f761ce47998f0b0a4e08644a44c85904a208c410868f0d022a0c6448c8b1e7e1ff42f78f550b7a14c44208ddf19093156412882312ce1c546cf8c550da6357a642cd050e2a3212724ce3726963d9271bc5550abe3a62558c04708ee16b45584e358f0238642d68734931301b44c44e339ed21ff47b54e2d885a387634e8821104a1c24349868924a6136a70cc41d081e0d62700c8ad241209126fec2cf09b537e605582a09beb49541104de3a53213026efc7391eed376e42889029baf09f46e74dd18e761d8c7ba4cb18e322094411881f19621c4c65c4dcf804a09726e3cc2b08b5338622d8ce111f1371624093409b87370c70282691bd9370e133826f1e3136fe00980649b73131c2648f4f0d664c726d9c37b0f6936c6342867d0bc2176c9874daf8c5a18526d6c01d089936ae01982609b530fbc1004da780be0e0c0ba4da58bba17542384da39cc2398c34b4da18e6618346cec1110a8d1b5e3cb86d69b3711ec37a4d9981b6035c6cbc30902153656493852c9b2703740454d918cbe170a6c7c4e30981363675d8eb90849362e2ed81749b13152c2f485469b0f0cfc1224d858afa360e2a585449b0318340888ce49aff08d46bec41308320cba6bdc42b264135e61c288ea9ab716546ad4d7587860c142124d6f9c6e38d42124d6d8f2e1b6a6b3c495053d35962aa90c69ac717840b84d61918222f26aac6c11aa935760a785db0b7132462c78c909ab70cfc3b84d598b1611726abc51308e9355613f825c9aa70df414f4d4d89ba15f42394d49862e03626a3c57d0a5134fe2948d3d88f615f423b4d3b8d7e11d269bc57d0bf5313e2528c4e9a6b16b446f84770a2211dc67284990c0d34ce91d8cd3122625aa693c7db0fae0fb42fa4d2386f61eca68fc43512b74d54110435f89ca256a1adc35f08120d6a4adc95b08b5346624084349a2f1d9c36d4d1184d60912687c6ad09261132681c6b70ada11424b5c47b12d5340619f905299fb17a42be8ce492130e143d9448d891a24244734ce799ce151a67cc29900c1181e30086070d2d33de00d844c99eb1adc2264cefa4aa3142676c56d19d31514673c00708a13396399854881eb03d40504ce1a45e10d2668c6c119a1334e414843499a30a1c1a3825e999707140d04cc1898a32ee95e852a996b102c20c8358995f4a8c22e4ca785060972652c1a30422071c34b4ca38ab214a264fc72b0d561a9a4cfc5f9133d326e228854b0a5532660198c2e99230cfc0994c87802e125497d4c7d891e11d2637c6bf092611d2629c51509e53146133822097ff2ffc2fd4c4f802e218a625c50f089930be35f8c2e98930cfc9034c47914e101261cc47b1871172e46085ca9873152c4314c33867a0ce437c4c2f892611da616c4c70a961142614c5d90f65304646c9300981b109c35686a6980348c42604bed84d621925f4c47b0a964bea5f3c26710c92f96240845c97b3121422e4bc784fa08d25dec7970e8525a64b486989767139491a84c097570574098887d25152e7e0f882f687430ddc1ac439b87360e825cec32704f64d5a5cac6bb12bd2e3628d810887430e842124b8389aa11425bfc31b0eb52b668c4893f20cd2b562c5858f221525ae4b58474953309bc1104a8784c60882539c57d09ba4c52534c5f908ea11dc26e857d133f131495e8940932b244c2624991924e22ca3f7c72b0fde1f6a4c7c55712a1262606f923b10aa022a4c3c4c1246210d24c0c427002125ee213872b10791dbe4bc876e92e71aec22849718d7600742284945806210a44a2496b89ba13024b4c9270a51257e00e823c92b7130423d84c708992566415921308b92546294927b0871253e39592aa929712540138062928b006468849418bf214b249fc4e508bd24ee53c88e68b971dc429687fb0bd21f72104c2090b9524e61048e848f3b142c3ce42df884e0b7a04dc20b0135238610488e0926f2064660493584124ae2499cb9d0125211600b88448273005c09c446d903211b2496c823263523761be92c69003208c96947a190361e823cfc81b0f3d070610481c0837708240dd41bd841206f20e1c2090385083640b880081d308340744221842e0882111c2170445087e10b821e81e3083407840ed841a03b2391c81d0e450596105816482c3082c0b041638416058a3f3c8190fcd1fae40c87ea8fcb20643f247e990321fa2453c93f114d000e46e8002912b237444a488191ba220243ac8dd10e9215e46e885690a3237442848939266224a43fc93310fd21ce4998872909f24cc42748cd92d62332492c9871259235e4c388d691b3267c46c491792be25ca448c95f112121c64af887090ab25ec42a490d93222542425c9911095242e4c7897091f7263c4a7469992961a6233cc9410cf1239e49d867891cb24d433c440591ce101241cc8e50809000e41c80028f33109c62441eb840e07aa0f6c20703d903be10680ee848b086412242438432090a0f7c20703dd142628487988b0f198c2c3479b81321e6a2fac81f0be9122e410848a91d7208c96d4649842a192229cc2150a71038e00e80e287a7109c1e941d1841a0742474c81d16fd238e10b931e91bf00c499248c3808e4d6a443c427260521a600c92ac90c7109c96b485d86fa4b32421c7191865042e10a810a820b) (ReplayFast.packedGroup 6 0x1a2434082330d4e0a8c396860f17da22245e84bed9042207c6928d6b0f7a35a25e8cd2d0f7634aa5ccc21711d92d2e0e981a2958f1a3c34480070af61512558d2a308b524ce157822091871084207802d00660bc2421c7fd1c8120c602888251042207c387870905461a743eb432580a22094410881f0faa0c9434e92688fcb219c3e4471985c2090a30fcd3d086d0906013847680a3209441080490852090402386a70d661a4c344847909b61c3c15780ab00a2011c019825d04c64d8c4a18df51de111e616782a880a31f9438c80ab009210a412080470d4e1aa4210841d05321ac4359882510421a4c34786890d02136c38782af00a213e430f884308f2230c17088311cee368c7288e150c2a17f42648d7691873ba478d873b04ad11e620e840f14da11e49b088c306a911e623c8e5e80a31c6402388251046208440f841d082e103c15680510f1224cc196835716462a0c04f87151a16347465e8dd11a3524ce02388c9042e00b423b847b129220c47878f191266250a4a4c417081e0e92417c01f0021014615680510afa00b4210841d053220bc5368ab112923d2c71d8f631d3613244c749498d1e1a242bd896718aa1c544a44ab184ea2ac24a4c6890d02183c7248c131e8e17dc7aa482f8842107414c93330d1e1a242bd8421083a105c2078f0f1e323c6c741855f18a9014601684290d261a3c340840f0966118406d805101b11f9602484290482011c35386b10d661aa405586930d02108420787e5005a0ab415482af059e20bc26e80db01b211d498a810b00a301440088145033a07fa417c421083a0a644a48f4b1e3220bc71d4949969611ec4648217128649544998f0f04d20882499d255245e088421a8269099238a2464c421083a105c2078ef51dd23894417c21900e2132421847e58842107414c80470d261a0427c87e5004e11d423d882f1caa302477d482f9192187c4108217126620bc6508f4b1ede1ce4476c8ed086d24ce499826909d23962499c4e91cd92326412881f182a303c3898c0a8fcb108420e82990d261a3c2598b4b1e3238147368efb04ce13a460547818d6a1a9a3b6c02700211d7e028810a8c8f068404780d48c3f32c44128823103e2fc22f7c5f70a5914c6411881f0f2e1ff43b68a8507bb230492d4241809238742ae869d104220940238241006609746d5870b08521a4c3408421083a0b241508495002e11d423b84f90f0238640a3921e84832094410869d0e161c2434986891bfa012412082751e1617bc10c869d1042209438484d70e32131c210841d082e103c30f86992482130425e80710bee35ba120c0490d3a20844128709098e17bc1ee855d09ae090438c85310ffa3c2c30fc69d1042209438484d70bde1c6426382190d324904260807100ee39145368e208483107420783570e323cdc04f8a8300620904298cf1d1c82086452e4241808e208c40f8797150a1a6492d92a724822304486876b0afa11dc23d86db048238a403884c087bb38b40248f230aba0124298875f26ba1ca4396872b0bde2094410869d0e161c2426b83dd01ce027c0188a8287bb1a24340860f104a208434787151c66187c68e8d1307ba1eec2de8f7b1d86163c499461f8e2a2094210841d1e861ff478e82410bee3174164829887bb1c541ee882510421a4c3408d1d19fe344c27c86470c3e1eec05687e5133617e49b38ee503da07c45e8475f9c5a0124019875f0aba23223afc82510421a7438589490ebd23260238049006609746d58729104a208434e870b0e12208c644840f083a23241ac45318bde1c64716869d1042209438484c70e16012421480471e9e157426b8e3f00e21304488890f122a244c486885324da2b1c38a8b4f1e362fb4019825d173211dc2a5857d0a6214a47b24bed808e38fc2ae8f6f055e131c23d84951c12022c06f8e71005a097413186d8969f08644a34ac78d3a208441287091c5a3d3c2f78719098e135c71f80710982243c429924100921c2c1578047158e1254704808b01be39c40168b4f04ba3c6c10c8698969f3d3c24a855d084210746fc4ac78aba3dbc21480470d261a3c3448681158e259c5cc84f9005a2fb423b45ef8d3a208441287091c3a01242ae80470bde00cc12e8dab0e16208c20e840f169e1ca41ac8c851913125421d92f90eb132162ae88c98852011c23b8b99028e23225a7ce1d0092157402385ef00660974214868f0d122d3c23b8b9917db14c42ba4b9988421074071935105bd2d3e70e80490aba011c2f7803304ba108420e84951bf1252639587291eaa1ff47a9475f859e039a2f7c823103e17bc65c80931c5a0124210841d1e46157479b86cf0d9a30546b38c968bdf17bc7858a6d106117be7168049008e107420785ef26ba38d41ab835504ea00c498a84770ebe3c8c34e8821104a1c2402484290d261a243408417081e10fc27c860f07660e946498c8d0f7a32b23afcf551e3e157424a8f7317da38422f7c75f129201240188e2d0d3a208441287090852011c411881f0d261a243408421083a4c542f7878d08ee3d4c7bd8f1d092a10fc2ae8e0d053e13e47b8826b076618545a74949809216dc5cc475f9c5a1a7441088250092208c40f86890d02321413a87290f1a3cec7a1875f19661eec3078ca88ebf3d0c2be8047104a208c4108713129232dc65084610de2))) (q (ReplayFast.packedGroup 6 0x11c353868f0d021cbc39981bf0b7a10fc1d9409f809202ac34983250d0213e402882eb013e10cc02b8421083a105c2078ef5090e14d2219c0490d260c9434084f900a20bac04f82db042e10cc4828f0f107608ca29ac1370842107414c805708f6014446183250d261a0427c80cb09ba37a40328013119110ce02880490d260c9434084f905d604dc04f8057090e02ac210841d053210cc23d896709ba20944108217128e2414489883b0a6a130426284c709921eec3878831059e391229ac0510092230c34983250d0213e41758137013e02ac210841d0532032c02b847b05b601c41198e291b7e37b2119c2690485027e11981371e323d2c7b78219013e1a6447a84390abe3a6a219c47b1046208446286d10d9a31a2192c05708f6014402388c308e909d613e8238826f015c23d8047104a208c4c94057826e015c2ae804884970c84111405780ae04dc12588411ec61acc02380ab263a25ec77d84c709ae3dcc10b8e3b0bee01c491e424b80ae3dbc02b81370d66209441080ab0e163bec15782171156238c74d4137904a20843498689026e1aa4125870a8467209441086930d121ac4119824b9bfa1c2209bc05701563bec7a5809f086a039e91782171285027e4128821098e132438782cf1c75015e0288047104a208c410881f0d261a243658057009202ac13a809f064a039c62281370496136c384869d0f121e2c2be920300b63dac7aa8e450aaa132421a927b0a51092e0738057013e0c94365819900b63d0a0ccc0ab0092014402386930d02108420e829905420bac1258495033104de0738c4500ae027c1928049085202ac36580470d261a24210841d026e136c35986a70e523ddc29a858100b504de3658051008e20944118821103e1c2455d869d1eee1e2c901805a81cf015c023881f10462094410805105461c2c34e87890afa1c3c35980490466131c13a8f331e463cec71b8950813f012413a86890d02183c313861080af0144410881f00ae10cc02b81370a461b2c02880470d261a243408421083a01240558831064a039c26b86110746230c04f82a105321254175819989f211d204fc0510092230c34485230d02184421480ab0d261a3c210841d03320bac21f809f0766042c0b88844887f012402880470d12105c003843f08ea074c06981a08333014402488c3008e1a4c34786810842103c27c82f1262a11d412f85bd087e051c337409f883a103c1ab86cb08420a6420b832d0a4610a43478681002204e4086819902ea16f454189851e7e027c41187630b1e2df45908cbf022a39ea310c269044214c694f824280af015c7a1413780ae3d0c09b8f3288671cac11982a30fad04de40f88210e661f54306842b103e20843ea85e9008e1e0441886a7098e4d8c359813726823b5209bd36300ee48f2073c6930d121a04418832509b61844049c3a31889016e5f8813680af10cc3dc86cb00a2011c41288210d261a3c3448681083a103c02480ab00b61884622866f000a10fc25984db00ae1c2434e809315762fc42f4860f26c6251c56389130b5a0d64421825f00e22a0c26184c91b7214c47a940938f72011c34786890d02107420780930c1e039c2bd85450b5a205221fc6b3087e4c72337c42911860042049c0930d96108420e8bd10d9e19bc24a82a1026f04dc4448c628cdf10a440f86930d1e1a2420e84170966136c0138abb0022015c19a857b03a619bc5b48c210236315a310c0490852014441288210d261a3c34482a30e1e1c2c21e84b309b60da6013840080b702ac21987b90d960144023882510421a4c3478689083a103c003800b191e20dc151870f04661c2c21e86fb0966136c1b480a101e601744ce805b0c42043440ac359013e097c54146218f7225221b4c00b000e01242148689082e4c44495405b80f200dc412882310422054050805d00b6227c3dd862118d2338c63d8dc117362ff45a68301075e0da40be83df022a24e2310c821160a2d0c5b38b07183e18841da89349687209441086cf06e2337c5a48b97075e174c08a862105e92c164128821180e1b3c63b489f904a227c5a18b0518e61b3c6024b43904a20846db86cf18c12c161db8b4316ca3074582862b126b0db449a4b438d9e0dc45c78b4319b618ac49ac5d3022a0bd244fc825104620846da8dbb18be2fd45c88c75168a337418083df076a0dac08a8934906f1ee4647800b00921b2c0288c45266e227c0d28bed106d2fc6412882310422fc444487bb1a96353c3678c3697e320846368bf10d9e31843de8c3097e3208c4108dbb0f7a350a5f6cc4501561ff44218f031dc601c410b85fd18da1c4c922483781ce20dc5e8489f80160124023841d081e267417580d306ae4c5444f8145150520de40f81a501d620dc76f4bd19046207c6de88891aa110ce5e88bf11046207c2198f530f2e1ff46b9443397e21cdc02888251046208440f841d082e02ac5f6879714ae35c46b986990f7a23d469482a30e1e0cb42638cc90e7e10ca5f6c0ab104a208478182170d3223d421a84c709921c3c1678e4097a3012429ac6b300a2209441085350e160a8c5e845358d6610a43dc8051008e209441086890d021a9c38582a317da183c29a853b25f6001423b4bf197e23cea604c9330e1d2fc6024842917e12f464448821103e2f425f8c6b10f7201440238821103e) (q (ReplayFast.packedGroup 6 0xd8612a82ac8683141412a8217132e419c2748509149a298451f82ad079e085c4d7821922fa265c83384e904aa075400082db05c60ba46d480bf040605dc220812512c21c7c3fd87c123260e543ec88db05560f2c46b833306c20d02284c217043245f44cb90670a0a13a412a81d5000206dc27c80330d8e36ac287851105b60ba423b80bf040615f42db85ad10be11048c88813231649b44b0894d0a52464c2a587dd0d3a1cac224918f0aaa461a12ac21707ca265c12a850504020e8c8c9819f043245f483381d5000213a4284918b0bee13145308911036e4a4c3638dab05b602fa284c217135e08648be899720ce13a412a850507ca08041d1881123260e5c0ce819f040614242d785ad232206dc324c7fd14d5142601781550a921a84130825f05c60e0c1994505842e08648be899720ce199c331865d0cd213a45358a6114be28fc3b491910d8a1e4c3978731232617dc8c54255842e26bc10c917d132e419c0ea8eef1dd6000432482db04a6092412a8c550c82199c331865d262a462427480bf1432298452f85892526110447e891112c2116c998871d0b8a141430e893b0a11315617183e51b52080c1cb8347066519261f28217135e08648be899720ce0aa41de8c550cfe199c33484e914d628bc38a8a650622256c19986c108f20a1c1bc86491b9e28644ee89c300723f0262ac3bd07ca085c4d7821922fa265c62b8202972f0b2c1554997842e08648be81b9042e08648be8b9704c60bac015838b18c20a1c142838506fa0ddc8c68fc104c21a6c35086c70d8a46248c8848518c6254c4cb8c5498c74a8c427845b0086137406e80d898c30f9410b89af043245f45cb82eb18bf0aa462ec30d077a0cca5cbc217043245f4175802b135e097412c8c1f0d8e1b1419b81b9055246248c883bd172e315e1a382c306652e5e0ea8217221216542718b9698ab1b6c3cb918f0eae1f7c3f691930ffa1f1261bc55f086d309636086f6984314ac43a8928983f096460ec3e105592fc615f82a8935f0864108820f042a3c245f88869139e38ac6f889af01be39744e6c02b181d26be4e682191e122fc44e78df11d0e1a4410a820f04221a2c10989b7136a26bc08b815d138a3ab4017810d002205440d1801d01a1273610c8f0917e2273c6f88211042a21a47158e871d9a27340d68c15136e037c72e4c1382ba26d24e7c2150426009400a8c1c939b0854108802b005e00944e68e4b1cf23a8c70d8de1035a037c4db49cd842a084c4e68e7d1bca393c70f815d01be26d24e6c2110426273c7098dd91c8e06b40ae89cc939f083c10881d713ce273c6ea81ad1bb9273e107821303ae273c609815d1c2d307613e8060982b08541078c0e9827085410781d701be26e2603cc070871303e17580d4958f1b0c5634c07a4f614aa602c267048633bc45b4bfd80e20b3c7154bf1842e3bb2599c215041e084c5998a8f01662bda245c01d078e1bfc245897297db18ec3fc4bd78a260c2c3934bd1a546254a5d8c6c708e92eb634d87110e162e6e28c8726972f04cc22f88819102240a5c9c3e50cba067c0ff4b878bfa13125bed209242611743b3824496d303cc009842301460f244954b6782160c24154477d86f6348c3db87750efa4b225b0c5d90f692d6e2ea852f0b792d3608785af0e621512400c38510012d2697282b8968b19841f68785101d2d0e2f3838702e92c1e18b810a960b175c2f281548dcf179c0b846e18dce1b82563c0310b6e4c52553caa702c12b0e2f387b695772bf460d811716c1055e357823682a7054c005815695071a8c34f86f294bb135c67b49ab85520f8c155499d8c5e18d42a34993a52621e405f8a7302652616143834904bd011e0238d7492eb011c69a4967808e3292303c0470c0d0e6e023839a8b27011c2c94367808e0d9a46ec04725e91a5e02388dc884b011c34b4333808e1092198c33308220cc24adc7270616254616182a892930b6c151871d0e421c2a49cc0470552097413082c306ee1092414c829086d1a263448bf6926b01b441a48c98e8a14ac4938974918b264429548c3886e22ae9aa8222913f0abc15440e781ce10e2446cb5b024e2ba2444cb8717be05ec6974843822218340d1484196a22ec40c08bac906f14bc308483181e6018a412c4b9244d208e1d182aa90434db444e481f843226aa40ac26b0485014626284dd00a24c5237dc0131af5079610c8595067e0792368cba1184a04a457f469388f6116a347c5b706ad1a266a2817b17251a062d685488cdf4a4c05e44238026108a313c2171156088a2c0c5f90a55157603b84c48a6b48e425e427784ee253221fc47b086d10ce2aa8436884300cc12f43dd87ba012220ec95b086d105e16d82a8881f075416d80da864b163c5614275804235ea0dfc02500210666039888c82731eec5eb4137806611da055c2c7003208e204fc025002a09f4033405b802a09d202bc7330d4d01462be852c80931ff43b54047813e1acc024804700ae11ec02888c308ee1a4c192868109f213742148137104a208434480ab03324c74353870b098e135c15181bf081e04e477d805b0a76183a09cc0490d260c9434084f900a2230c04f882510421acc38582af026e0bac06581990272370c0a6440f8842107420b840f1e0a391410b8a5c837f014441288210d661c2c151931d09ae) (ReplayFast.packedGroup 6 0xc0489f837107160e641e083bd232628440cc87bb14260e3e33288108333105c0cc437184a6085c15582cb0792406c4f381ad21750c06129811104e70e5c1b881a0820304940a08217028e462483382530002075c89f82730202101c208839706b20c0426285e9034a0dc61e482aa8603085c8c4906703ae44fc1cb82531222243c909886f15b21634094918b02221cc42a281a10a9606ac08f90ba84e7085c50c4101842e419c0eb913f024a05040a39189066e08648be89af000209cc180858d0b2a462c8c881110e6215141a786c50692152431683330bd218243069193098a2454433810105c627542f092c10502373a080c9af05b602c4156838b0f921fec3c485df084a06dc4ee89c302024b02180c45f110204c2139c21720ce078c0a0814723120cdc10c917d135e04a452f845f11fe230413982db0162271c28a839114de1c5453b877107da46441a48333061e0aa2139c217028e462422f88fd0b1205048338eef1dd608648be89af000228c405e82e305d209241998a1d06ea319c1808273146e0ebc1d48a290546293a0a0c217028e46248338337043245f44d780010afa298422f88fd11fe1624626887d118229ec2e382db05c60ba412480bf017a319c38f83030caa0f7c1b8913f02820494098838f072e0e8c1999193069219021c7c217227e15f4129821922fa26bc1c78333069246443fe91930eea1f64367863f03490e3e10b8eef1dd60e9c20883590efe09cc50b8a23071e0dcc6084273842e086401c836f0f2209ca0a0c217227e3bbc775821922fa26bc88481eb068e050445188a7066623641d38397071e101450b836f13ad0dc6000821720ce051c8c4857d14c2117c47e85890b8e0b6c05f837103ae44225a2c15d2175171e19b8217028e46242be8a6108be23fc4608a7b036e085c8338253043245f45028a2f14d602c44e185c70e2a464453286c50a4212bc18b872714fb0a246e74a7b8afa0cdc10b87fb0f0a1dc48c84a61842e051c8c48a1989d6419a1b8c57d042e051c19b821922fa0d4c8c88371036e2862526c25504b9286610b91890b8f085c833825309d6117c5178a0511fe02c446089c30ee21c54532852107230c5c23c810686e3085c10c917d06a646441a3834d0afa051c8c49067066e3bbc77589af00020b6c171824906660e9c275845f18ce25f447e8589189a02fc05e894d03ba0c0c8c98399036e293450c839106e230420a3c21720ce051c2e3487b8f0a17d20a3c4e9042e051c89f857d043245f43638033066e00044cf918b0b5a16ac884919103ae04cc43d887f0b12244c4bf80bf0aba2e1c3b882db0bd2464c3fd825d0e660ddc3ee8a0987c20d620a3c57d042e0cdc00081470bd21dd48c98a090a5a462c2d5919109d213144888979144b1ff43b84a099246244c0a385e91411164e2eb8592941300044cac4e909891dd62f48217000218348c5852d124613a44ca4147842e16cc129821922fa26bc3ba919314da0e8c17182e9055606940d483c9028e04441998349102616f434286ce932f1cb43f047758f722d1410b857d043245f43638033066e094c3ba85f7231604442d685ab035246441f0835906ee097416d84e90ffa25343b888c112b91dd62be8217000229f427484c5122a49b4296918b0b5619063fe91908b67094c10b867b0cae16c42d285b30cc246448c591090c8244fc36791930bee1ff453e46cf87461f6415581a5079631aa320c5f903ae282230ec4db0e19171e10b9067132e08648be80330d8e4c5432c86650cfa137423b851108f610a44d7834105c60ba412485c7231a1aa424e8c990d4e04248c3861d0e421bcc1bd8775260e1ecc16687f70e15187616d821700021c743228961098e132422088f52482406c05f8437098a0b3c052861d0a96001c53b85430a4a462a2e3c9af042e08648be80330d8e4c5432c8665068219f426e84770a2211ec21486cb12b629843208253042e08648be82490b8e289430e89ff0d9e283a512ca250d9e2a12530c37b1b661edc3ba87e08c3b085c10c917d05d20b8c33d8253135e18748c887fd2326288419983472212075c89f83a3188a074c0d24a21859a28361cc82aa8c3b085c10c917d05d20b8c1a48353260e442416681d705560e5c89f45c7842e08648be824905d20b8c16d82531dde3bac4d78001141a29ec38e8a2114de2a04322896112ae0f7c30e844111f602f436a82ff0a0e0dc42e387630df246441d383490665017e131847b042e056c02f80451f81265e10b821922fa00cc363931508ee144427c493b859e3114053819b877e066c49543418d8e00cc1a048db85520f841bb8c5c868309741bb82ad07c2095662f82ac84a7085c10c917d132e0d04129850911b609548c486c72629236e1a08217043245f44cb885a8a130fac0a583618cc6080a12ac50904aa29341b085e906820fac10b821922fa265c46d8201040604341a9814b2322204c52f858b14d6462c3e08ce52325236e2848255149a0d842f482170cc619a452f8a6b0f82464c3ee87330e5e462c2c5919084a70d0412a8217043245f412982ac90b706dc019885a86c3075410b899706c2419a42fc7fd2325216e1f58667036e13e410186c70a22052c23b4509842e265c282c4e920cd0d0610b899720ce07541a085e906c30d8416d8001072b13a4262885b017d)))) (q (q (ReplayFast.packedGroup 6 0x17e10b821922fa00cc8c4802f2212002c02486c50202000416d850500be15f42c6918b0e621e4c2a487fb0bd21c7c921896080bf085c10c917d0a0a0b6c0128fc10066462401791090016001408080490d8a091c83382530002117c47e8589122602f405f80dd01be075c80d913f00be06a415180a5098e4cc202fc45f11fa244c0008b6a8093094c10b821922fa46440a382db05d6419c28287150092002c01780332212462406281d70c8223f489f8c4d129a464c1d18775035101260a38217043245f4175906705d20b8c8c88101135e16cc02485c700be09443fe86c12326097c14482871f820ccc1cc82ab0596406c08180df137e1da44e345c78cca204a128c049042e4644080805f0b8e09443b287631481171e10b80492322040410c917d0b8e290432091890d8e11dc6bc825e8b8f085c8c8821922fa051c3fe91930a0a1c5417482e30202094c4d7876914420ccc1c3815313c2049c884405f8092051c2828715042e08648be82db232204041298a490e3e29dc4b08641025a213c8c491090d8e11dc0a9805f04bd09465238a710ed22a12024c5b3028e085c10c917d05d60ba41719191020226bc32f88130b8e10a4363846104be01248c982510f2246345eb87b114420ccc1c182851f821eec52b89e30076272428a81088f771b3452c876514751ec65228a810eca29fa3c8c2870ed728841994049842e08648be81010b66171c363825f08c2051c174865f102615f428282eb20ce0b6c8c880010ffa253452c896112ba110446080bd00921dac14482871f8200ec6c589e48ed7085c8c68bd70d9a2a022e3c147042e08648be82eb036d16ce0a38505042e08648be82e905b646440808a3f1366171c2d991890c82117c52f88fd189a1c7c3fd876514ce1764128869b0d421b043d887ed12921f5a128c5d904a116ce0a38505020228fc10b821922fa0bac83382e923221b1c5d8825f262a16cc4098a6b0eca299c377838516c1141610b821922fa0bac282471584a6040450089b1042e08648be814705d6419c16d91910002281405f844112c21c7c4a687650ed2464c5078a070bb206dc01986c704a3097c1c28b61193e1eca0a3c101042e08648be825104b6051c8c88253135e0ab412a876b07ce0e7c42f8a1284a3085c10c917d2322051c38a80251f8200bc884802b20ce040432491890c82093c22f88ff10fa23f42c48253000209443b580bb025e00e44ff476b842e066415482ad043245f48c881470e2a00bc884802b20ce040432491890c82093c22f88fd189a26bc0eb913f14da0e748c9880d06661ff44a6830f0162272a38ac217043245f4080864923121904127845f11fa244c4d7800104b20ab412a839d073e44fc5c39192828f085c8c8821922fa040432491890c82093c0a346418202094c10b821922fa15f42ca858b2212462c0178a4a849f085c10c917d020219248c4825309ba014c50c4147842e08648be81010c92462422f88ff24da051c8c5824f0a51051e0808253042e08648be8147005e043c12c84fb8706053a0a3c217043245f408086492312464422f86410d8246343b58fc1090a1a8447c922f0e2a051c005802b0a8a151c32b85c10d1a175c27d8a528ed7009414282588e2b152c10b9109231a464401b8485086e461c2b68565231e1ec485d816f0f2e05744f1464191f2212410b821922fa0404324918904c2096c017802504c60a1c88486411f811b565a280448c931b1c6d5424f842e4644080821922fa152c0a3802f0066009488491891f82031447c8849049e096c13182870c83463485d848506e30574022424f842e08648be91910a96051c0199189005e442406288ff118223e447d80251f821b048c68485049e1e541c383810ed61b5438a90bb145a04644ea424f842e08648be86c1231a1a8434d91092322093c3cb918f0eb60dfc85d815d13c236444ee424f94ce364453841478202085c10c917d04b209841318287070a0df4142869b0d421b1c8c6875b1f8246248c7848508be1e5c5e886da8203094c10b821922fa26bc19b810100560bac06d8c0f09ba051c8c583710d361a8436086c70d8a093c8c6918923220dd41bd858b08be25f447f879724da463c294854b0eb50dc61b88217020208648be802b05d626bc12e837704a90dc610b821922fa0dc40804147842e26bc10c917d02020bac1a08146872317946d34147935e085c10c917d02020bac0158147069e1b141a48a4c828f085c8c489af043245f4080825305d600ac6079191028e093c12e825506e30f840dc424f849e0aa40cc8c1f061e0cca0a3c253042e08648be810105d600ac06d84dd066e0ddc1ba834706f60974884869b0d421b040628595231a23e44be8797245e463c3ad856d0a96461c0a0c481086d040610b81472312419c275821922fa0404884835323220d1c1a6814104a626bc1b88a5f0b16462c2e387330722349c15682ab05c60f2c19945c7842e46448c9880d0c910e4601789b3021e00440a88a05135e33941cc83a3066636c41718175145e013405889c286e3051c0db4199855a0ef415441018282085c0a3918920ce094c10c917d135e0404503859523220d3c362834903320ccc17182a904aa0c3c1608dcf1372406c06f8fc086030b8c18882a88333085c8c4906709d6094c50282172312281c2c6918b20ce) (q (ReplayFast.packedGroup 6 0x3f142d68599222a05bc0ae89da914f08648d488a70091225610c854b10be46a40248895114f1ae48d8855f217d22560248019058e26bc05582b7047a0aac15489ab109b0eec42648818002261a42fc2190092000421386bb003a038c4b9847b098e130448892131096116c8d584950926010c16380ab056e0a7c18382a88087124c24a847b0092007435d8427059208648108fc5009208e43dd8263053e010c2058313060e037c838802d01aa217c008814306a91d2600084c9180210e21d3c0010982243c91782190092152c21c91a9003a1eec3a483a7065d1d262a5891524da243c437831b043215b43a48751217e46b492e852b229e17a42fb91b507461f6a0c9c21909d2138c0c9907090bf02f411689af05560aa442cc3e3109b0c1c19944418c7a074a116c0bd0092086420c82b70f621eec8108fc5000a001c00e90bf23522164131822d051e0e0c8d7848710be213422080df02ba41c443e91148883274c0228083088121f610c91a91f8a46bc24390bf204202f40a781f1229e072c0d689e913da020c58289ef0a2e12ca42fc10b0d0e147c0e98a3313b204544f64859843201243dd801d235242fc00380050f623f1415b90210832102411b831b06fe0c9c8d8855f10da217c42c810b0d0e1a3428f857b1436277c01f8a5490bf217c4e989d10242020c01e887111e610d242fc0390076285421b807f11ee21d40914859843226ec4da815d007e445421b814f11ee07c443a925d229d21361168383137a26d408a8119136e271431c81d28f7708f41be82388f63005414682388f23121c21a47758092131c164870c856f0b1c00c80ab06fa08f2129c00b00523394126c5470baa170205ec0bd00920b1438a8001043209341c5839707760e648a7823d236a17f400c801d204242fc8d484c9031a130c44a8918849b0bf40244193805a46aa05ec049058a1c5415b80490e2a094c0c98247058a16cc1d38049058a1b5405e801d0032137420982ab077e0e5c1e0824d0ed21dd43d88791138213ac8e68fd1090e476a3d8d07f20ba3e3c821907b090a06b44f6479181be13ac7e84775a06213ac7f5424d8eca1c2a0c9c24d0325094e1628253046d1da60198bb08ecb147439346d5802a09f436a4763a3b6120c8e847158d6a0122372c63508491b5611c83c3047519062db81548b6709fc36082390a0b001412f43cd80664c521d3c04900020b1435a82fd07821c4438584c70e42066416d864485fb0b1415542b7847a094e1dd82aa83270b14154414780b609f4080c69b04bd02f620981030212006428d823d078a02a2044c015178d017e10c91b50ffa46ca024c0bd042e08648be810100921b1402f826105c626bc174825f01123f041428333074e0a2428282531dde3bac51082cd05560eec1e081470e161a743588193071e1e2c3c985d90f6d064e10b8a3f140a289c5328a3507b20bf415b83630325051e5eb895b0a32296a05ec217017a406c10c917d00921b14080805f04be02247e0828904c20b8c4d782e9050a0ccc28284c7059a0aac1df83c10e1e2f5c513808513e502f610b821922fa0124362810100be097c0448fc10512098417189af05d20a141998013059602f426380a5015203fc1e687270e1d02f610b821922fa040402486c500be098417189af05d2097c0448fc1050a0ccc16580130a0a0b6c1239067000231141df80a101ba02f494989112661022e1df80a08113085c10c917d02020124362805f04c2141412390670116051c2638089230e10d44788913266102260448146888310d41a1c85111ed051e10b821922fa040402486c5048e419c02f826105b6141412f82630116051c06f901b01ba110447c895708b61c7c16791890ff60294053801b068606ac8c390bb008a2134438811f0aae462c39885ab0f25110610b821922fa040402486c5048e419c02f826105b6141412f82630116051c06f901b01ba21240228343059e02921a1c15b042e040402f8253000e053c85d815d2211051e00080bd0086212442c408b806e085c10c917d00921b14080805f04be098c130850505c60b6c123906704a6000423d8147230e022c1e980070036406c08180df137226fc05e8859109201040ad8127029e4422045c217028e461c044c4c709ae00dc10b821922fa040402486c500be098412f82630a0a0b8c16d824720ce1d841298eef1dd6000480d810301be26e44df80bd07b22164220884910a62584020808b01121c74093836505fa0ed41a188d70575051e23d8217043245f408080490d8a017c123848323122ec423b865f028e093e28784f8828f085c0248483231211ec10c917d0d8a017c23b85b72212121c8c68985006e167c96085ab2316040413082e3135e0ba4199857d0a0a0b6c123906704a600040a3842f0a52248494980bd017e03740eb913f049e037c80d424f859607140534147940628f409389da80bf085c10c917d006600948c48fc100be120c2d9918680bf085c10c917d0202012436281470066462402f824f08be23e4424825b04c600947e0802f0daa44222d9c217043245f408080490d8a091c8338147006646240008bb3098e00947e0800508f6121422686ad231909461c286e50541051e02f8101042e08648be80490d8a096c0199189005e44244d7857d0b1a462c39887930f1e0e1415683e704a9) (ReplayFast.packedGroup 6 0x19163b28d570e4d18fe36380330ed24c542eb84b28b8f0c2c5eb87650ed116ce36292ce8a7f00bc1a682608a731634294425b90ea23da11ac51f0211051e31f892a8093097c1f48375008d010e02480430325040635d823a813f009400a809f06fe0de4080823a82070b1c155409f80c214e404f40bd896611da044c4e90a7d010e0218049135e213417182e905d60a8c0448333017a0eec12486b5046d0226021804904f608d4044850502050226012808906ea051a11ac049008608d413d825b004a0054030425b8092010c13d825b0a0b1ad4055428b8906338212dc04904b626bc14583018d6a1ec2145c04905161c543dd428b8092010c11a827b003a1c5411b837507020c9c12f86c70d8a12b41808fd5206a0a2c83f43018a0a16cc7e88fcf1fb23f5c24083008b670a2c2d945059f0640c481c8505206d08d613d837f06f208d411b8005020116ce83d90832102141624283018f2e295a145c0df136a270401f89ba84b7010c02489af0d5e09fc36083010de614142c9828b05520afc12d428b85c60a8c145459385560ab416282bf05d20cca29fc4e320f50c060248043135e0c04164828a8a0b1b0413f86af07020dec282823a84b70b14360827f0d5e0a8c6aa825b000a0f8411d837506650a2e13f86af05520aac2d9815705d20dd4145428d858e0a3229ec2c90d6a1c32148c6af002a0a4493b43a78d5e1192153c6b9107d0a3615482ab13560a9a116c555180d064e16482aa8297196c3e9880e8287178c2ef80e2827b0fa460e413587e2171a02fd115021a453a02ec6570b25010e10c805d09ba1dd4426864509c6064c8d58043026a15f409e805f217e1b0c2db859f0b5611d488a91ad131e46a424a848f1f8a05bc0858c12827b050c10c877520420124264813d2351017e0a1804900be04f635d82c90279017e10c90bf026a15f4021805d109a138c8d58429032619143ba80492352052c88a898f235a166402f8011002a3f140b788d702ba26d428d810a80bf086442683a705da017427191ab026a46a42be90bf131e46b42d288130296050c20881930eea408426e81110a7e14f48a781cb03fe06b44fe80d713de017c28d84db0fe21f520a5c1350afa086402e84e3235616b48d6898f217d050e09a821900ba21341d384e323560bb432289af066602f43478354826b086402e884d074e138c8d5819305da191426e89af262a1a6c3618135027a0ccc1ab80bc827b0124116837506ee08da09ac2c90091010e10c805d109a0e9c27191ab03260bb432284dd009226bc09e80bd0666010c0a593148087213432289af04320e9c176813d017a0ccc09a911500ba13740c980dd01ae075427191ab009215f433181ff217e050c097804308ea052e34d82c90459010e43b922f043201740c98049217e1dd4810847b008646b46bd801d2352051626484348287012410c815b02ba3f1400a828d00c1010e10c805d09c646ac3ba887710f221244908042827b086409a9115074e017426e819301ba035c0ea84e323561dd419b835b0d8611d498a857d0b5604cc8d6887710f2212449090bf008714a42ab8043235104d61d3821900ba1374426819301ba035c27191ab05da19143ba902103e207ec8a7813502964c5423986bf0d861d9485f881306ae06b420881cb13fa1c4c4fc413584320e9c02e84dd109a064c06e80d703e2453c27191ab05da19143ba9021135e02f41998135070e04f40a14135909a19144d78219074e0bb405e833300ba13740c980dd01ae138c8d58429009204d443e8011028a220498a83810d3608ea43ec21900ba138c8d581930eea40840248007003a055485f91a90afa16b4264898f235904d64268645135e08641d382ed017a0ccc02e819309c646ac21480dd09ba035c09a877500920e14147888100220074114887c910302f410c83a703e2453c02e84e32356064c3ba902109ba05140a1d0bf03964c540d686c313d627d44fd8767236504d602489af002a487c0a1813511010e9e10c83a700b9220605e8061051a0cca42fc2c90d6a1c4242cc6631b51213602482c905511dd602482c70552012410c8715058e01744d784e920e20bb415382aa8e9326ac178464580ba086417283a789d241c202ec049135e017416389ab05520aac35a82a780320b1c05582b7109a08f2145c3bb0665017610c828b20421d248d4885f0092007435d82c9047208f43dd82a7144e01741d3448b8bee14aa02ec0490d76131c3ba80831b5a1bb418a89c300ba0a7a153c04904320a2c3a491a90d76007416487bb047a08e44d78645098e36b438687110dda0c5424583c717ae0ccc1cf82a68c8b086402482c905161d248d486bb003a08f41d3885e8517086402480010a96217c8d488952042132445382c905161914386428b8432152c42f91a9112a4084264888105163f1424191ab090e46bc35f847b135e012445382c90f6211d4000850f09b618ec38586458e42105c32247b1800a1b3615582a9047208f43dd83bb10b10a2e10c80490592152c42f8895235240842648881114e11ec00a87b104720a2c14891af090246ac013890f11b211cc23a86c3175a2d8437f8a670d9a299246cc8950432152c42f91a92042132445380490592005411c8291121e143c26d863b11b21c2a487c0490592296c38688d997ae0aa246bc219217e))) (q (ReplayFast.packedGroup 6 0x83c109810f11a9052e39886a681a303440388e2a81a3001405bc211042a0b3c0504001800214d2057c41b083e0a840128298813b1a4410a820f04221a2c1098005000e257471580190026027454b8a8b153e02bc08b811515922ae42bd874f0ea21d4c39b8acf15a20dcc2e983b90c5602dc06881a3159a05f40e08ed31bca3b1444d897d25d609bc3d040b7842a083c54f82131516084454b841b082a107c2068151159604a47528de11d6225f4131826f04ce36346128ea8815f0854107809d153e084c5458211152e38ac009801912ba001c002841b082a107c2068ddd1b963a3474080af02be034405b8ac91cf218942e6814f037a078c0f681eb1cfa19540d0814b15a507b610a820f153e084c5458211152e08140bc867513820dbc13683b102c2194c15d41e39146229495b865303860ff40b0414b8f0a052a0dec3f707f22a9c0e1415f842a083c54f8211152e068c566817d1cf902de002841b1c561054206841f00323a040098ddd013a257474680b704ce3a0c1368215041e2a7c1098a8b02be001c0578dcb04222a5c10280d1159218940de89c10762070c441840503c623320dec211042a027454b895d000a001c05780d115921894206820f153e084c5458127157a05e40de889726ce01d443d8ad3037719541ef81ec816f08541078a9f04262a2c0938abd082a106c20f840d1d022aac33a82970492035455a80b71c8d02be10a820f153e084c5458151159604a473c409d9c56004c00c895d000e001420d8415083e103404e8ddd1d1a3a041fd80390ac21cfc3398625118610741d882fb11de19d4057817901da20840dd48ef9bba00e420a841b083e10347408e8d041e23ba39fc005000e38ac00c8013013a0fec39f85619bba00e420d820f0422107c1098b5716c60a5c2b08249029e2de40938e788ac308441078b57042a03542b08b6c8e7f38ac009809d1bba0fec01c84150836006420f840d1d0225747468007000a083c39f88ef97460a5c33a8215041e01d4466cc0f1c8d1cfe74684150836107c2068e81042a083c1088675015e05e47238e7d037a03540d0889d119a1cfc68f83b505f60ae239fc2150422131c15180a68ceb26bc10a8211104e334c92a84c7137e08821fdce2b013a2574746821304222b941078af107f605e40bd8b25000a19d44d782150546029c2638cd28ceb084c1078af1042a035458685618162391a1fdc21304222b9420a8e2b0836006420f840d013a3a040098ddd12ba00142b0862507f51586109820f15e23a344d7841b082a107c206843711de48bc4258827008a02bc1338e47182a3a0a1fdc20f0422001c715809d1cfa068c4ab860d0032106c20a868b04260fec39b83350ff22c4439f8b3087f70274109821115ca06f444e936d1136249444b936712ae148c73e820f15e2001c2b0866d0cea26c40f683fb01d926c61078211034617a41098af1135e02bc059924492af001c108820f013a39f40d081a304262b944ae8e8d0d221a0c3458e970ae62cac3128555037a220c4d2860f0f721f44598811b87721f9a04ece2b0026257400286910d06085410786950d16084c4d88af1023602bc04e8957181e368a04ec213041e26c4578821115ca2574715811b02f202bc00c8007000a106c20a809d1d8a394c0d189bb13723a9410782110346084c578841b081a0344596812d163230541aa409d9c56004c6f88213041e26c4578821115ca2574715811b02f202bc00c841b082a26dc21b88ef11ee212c43a804502420bfc1d8821d1612027459486290a0e070441080ec82370064790821304222b944d789b5023620a24dac41b082a084c4da49c3937a097a4e0c9af104e495410a821119a6089426389bf855e029a4dec6910d061b1436385c09377084c1088ae50836083c20a815101a226e659589b7823626d61958b10936326c44ae8f2093671aac3d186f6936300140038e2b0032004c4d880391be126c64d889af0836083c108841f042625f44c78b5716c60a5c15086c1136609240a78b79024e209c05782471c9526ce108820f16ae085406a8b6d016239724d8c41b042a083c108841f0426379c0ae80391d4a053c4d88b5716c60a5c12480d513662db24d8c213041e379c0ae8ea5029e00e420d8215083e04544d88c1717820a5c12480d518fe26ce0588e529363106c20a832a931f48bc92a84370232088a4c3c2150426098c01c80691ba925f608b8115118525ce10782131746049c58040d18d221a2c0684961842a084c6118b1900722af24aec01b1c55255e20d8211082a107c206821312ae007400d8e25052e385c6ea8e2704ce2d8c58081150656305a4abc007000a1a4420d820f04221054345841f081a084c7188f0d1bee006477982971d1a099c5b18ba3160205e40ae81171da63ac461e81a301a205424a4c487090237ea487c37d06ea097a46cc4870f2e10dc38986da91af006416b823c906f18b432b8836914f07c456f810d112b068431981d291031274013847490fb2a8c0938a8e90ef0c1c1858a828b8710a428984f2878f1a9434f87550eb60f1c1be833281df0dcc2e98163272e03ba2dfc5c30cfa16fa426c42b0852175c2dc483f86ee0c1c124829e8fe319a410147b1804605623bac5dd0baa11da16ac67b0d0e13e2168c2d505a20cca38ac52924f610da389c8f512a5) (q (ReplayFast.packedGroup 6 0x2c9c1078bd513ae0814108840306ca0dcc1b589ed13aa330c4f180eb0caa06cc3a6874f0d1234e431585cd022e1fac47089a500fe020449e8c71111214343818d408367084c593837313aa0d944f68a510d221df20b0c213164e2944348873702c20d941b989ed0efa27520b0c4150e6e084c593841b02c204541978cc282c3085456281b318e20bec0d78213164e275c10281610cee19c42e981cf13aa220c4f3840482c310543458737038635143fc8215158a06cc638807f05f6084c5938a5113ae1a4410782110d2a1e7469281610ce618a43129399111234e401b8039087630c425985710e661b820b0c215158a084c59381b318e21e74692807f05f61cdc0d7820f17aa275c3488205039e0bd444d88830072194c6188161100207644ea881b0809070e0e889d50e7234e439d8cc304262c9c1b981c3042a2b140d98c7100fe0bec39b81af13ae1a4420d84150d160cd42bd821b08760af469289dd119d074639b8215158a06cc63882fb03a2350440c81af04262c9c4eb8691083608143db89e7125a1ba46188d2506de277420241c38e6e085456281b318e20bec0e88d4100fe084c59386910836084469780a7038627543db892d0dd2261c61841c3842a2b1428381b318e201fc17d87370d22106c20a868b0e761ce46618d39066a15ec10d842d123906ce39b8215158a1a4420d841503861a240d982ff060630c46a0892d13aa1cec9a98cc28367070c3448215158a083c5ea86830d2a07446a087031a5e141c040822726da03b405680b30365089e10a8ac503861a240e88d410e0634bc0408213164e106c20a889d110a27a466141d18c5620640d78215158a084c593820f17aa275c348841b040a084404d850d13aa1edc4f386cb11d225b44b78a7901ca13f44fe8365186227b440089e31a4a03ac2e8865511cd070e0d78215158a084c59387010e0e350469780810c52074444e81c3044e04546614227883610544f441d1842a2b14341869526da074405684e9036713e469841af93ae083c5ea8179042a2b141098b2707fa0ffc1da81b3076206bc1dc8c71198635143808d41137e00e41138c310e6e21724dfc215158a14341098b270d2203c49cc80e50b9a174c4b68d3913aa1c8c36589be844f31c46618215158a084c5938a51135e106c20f8037007200ec6188d25106a089c45982a1043e1b843a38efc83cf0c0c28681e693f3083c1088b8f02f62fca407c20f0422275c341840d101e03ac348841b0f6a274410a82130dd61ba403489fb13f200e401f8acc93f7083c1088b6502f62ea24fac9f513f527f601c836f01e206cc27e49fb8d22106c3da8215158a084c59386eb0dd230c4034803913f3383c3fe8e0a93eb1a5420f87a30e4d27564eb89d51a851a264eb820f04221a224f9d25d10de209a4f7c17b16e52756107821113a927b64eb820f042233ac5e4817d16ed27ae254806293d30b2419a49db89ba49124ebc20f04220694766488b8e6216ac2a447bf895602723dec683081a2042379c6ab0f461bca0f0c811027304e43df87bd17f104e609c8bd483bf222c64089da83b7076c28683030df210140d881b501ca4dec0e881d702c1076e18181da81370c0c2e983730772026c0edc1e103be076c20280e526f6275a04dc3b90c56143418185d306e61be433c81dd03b232040e881ad0135279e1078bd504220f7c1ec80eb13c633aa4eed37b01ca17444ee49df8d22083c1b7836b17522f143a78800935b1a4420d820f135a269c10687610f661cdc3a589de93cb1a0c206877710251ffe1078211079e0f545e789e301d51f9e107821102f6278c0758215154a14341d58691040a11fc69189d317ee1f6439b8f790fce26943ff893c93c71a0c20689e18ef2204a4ecc81313b220424efc7e717ed277601d850b13b705940d680f093b31cbc3ed49d783a206b40b049d5972205ec5fa49d382f618ac5fb49d1841e08441098af902f62baa0f7c12706ca311c0f747c1841e08443e087bd0d11272e2c58ca2939326e4481845a938f18bc3f74715801611d498a847b0afa1c52419c8330a552716259851d0a2e1c3a05ec9b70179081e32b85ba825f082c103858d025d115e240845693830bac12e49bf87021d3c3db430f861e042a4ddc073000526e610c8002933f01dc4cf48ef80ea23ba4dbc4770a224c524dac3c3065526c639487e092fb1cbc3ee495d8e561fb43ed495788561cb43c04925892a0902477c4e924892356003932c919b0bb41728332914b006c5c148a38eaa0e043ae4197800e065c05448478cfa19fc98a884708e5030e1678479188a109c26b801b014a030c05448978aae14aa071c42701c521ee43888b0905b004c90f48218bee14ac95987c68f0b1af460647538e561fb43ed87d707e217d23a8c6bf09261ab437a473f800e028a349c07500e2384a347c693089919d641689208ac3106c107840d042600c40a7868f02a1107620e806d00e6387a20ece1300de393a1fdc06900c6005414c43f78d161a5434186911b4601e400984b31bb2121c04e42bb841e084c579812b17c109b601480d68493162c2c68ebe83db085410792a083d71cc496441e38d22085434a821300c201a400b84a8800300040dec0751cb9000600080711c560854345893a81a3120c04e400181a2085410780d709ba131c2f4800082bf) (ReplayFast.packedGroup 6 0x120483645a1806212642d084768e0b22cc1114701a4b61a64482891711ea22d421b87010e86088c36986a921211c0619090488483419483a870120e6085c35490770d3225a447a857d04811c0610b869911ea1aa421b848120ed1bf63548217067e1bf448246d7867e1aa437e88f712aa25dc21c84c720fe09a43cb82450dae1d0445b87210fbe495460446fd842e20ec37c824504ce09a47c9905f0026009c6bd46f980ee000a379c5f9112d1b9e19f82451ac230fa370ce6f0abe391a344cdc7086d1a06087869f0cef004c939467384ce31441218671855e105a336c62d084919ae10b80e7104a49ba120c69b03ba10dc1208f8c8ca73064294424188f60902326c027093a11da323c439097214aa314c5b70af300c423b45778af21a142bb462585b611e230cc07712b1185e111873d0db5184e03b905c8ba726e448245d185b608ca2e6c5f724dd172613484811185170e840855f208514361658a0c8a0f184c04d45018abe0c8492d890501ce21c445a84c706bf048c47181ab15b5082e03a835e83df082c0f744fd80ee29a2129c02d04a513b6002864688ff1afc4ba409f84fa027a1fbc01b07ed11b610b88348367143c0d941af8e5a06ba202c2e9183d100e1878b6686830d0432443ff85c62fc21fec01310610fe635b8cec87b71af4379411b8c56046a14ec02b13810a6e14e841905350c06164830087ab043c34043d18cae2d6a1e7c6bd13090f3603b8b868763009c42243ab8c5611b20b2c02f02c903c61f380f082bf00c40af438d8d8e0f321c1c6650b850dce35f888086df1ad446b436b87e61fc209bc6c7026d0d961c38ac28287109c0a142ff8a422c1a17dc6b314b90bd61c386e6857b1aec6d6420d805e33420f3c6390f3507862408b7d0db5077e2f4857d0a910776243843683b70044031810d03b30e0c0b841cf88521b1c35341c38d720ca411b41b5a09641b4125909483671a1c34685110363113422586b70ae906be2b68545000e4bea0c4c4eb05c231620c1c6190cf6185a0bfc55924dd05ee2ca845c82cb1b141a9826082c718c43fc416187821f3c3fc413989c6422a08bc41908260caa078c7d301df196c40840e58d7a4b2204dc9d7013603bc0c480e481df026c4eb80ef02fe0392077c09b13ae083c1088b55030a0392075c695083e1c9a074c6830d2a13e2072c9af244d026e108809b1702275c1078b5d135e060c41a89af0d31026e4eb89af042a083c04d89d102f62a9408b813901de0fe41c683d10ffe27542e980e50d12274c23689a11346269c329936d01d605940ef8163035a140403580e881d7275c04d817b041e085455289d1022e04e407783f9071a03944e9868908da26944ee8bdd134629e41e88bbb079e2f3c01b8039175220fc36586ed11d227e2072c9d7013627440bd8117027203bc107821107aa03ac1e88bbb079e2f3c10a8aa5075605844fc80e510821c141078a0b0d06103440888130f064b3a072c50d00fe0ae446792e501ca25940788723006e00e4365883f175105861078a0b0d061a5420f840d0dfa1c9c4088465102504e610a820f13ae026c0bd8aa50422207440c89f917ee1bfc3808bdf014e02046e44117842a083c4eb809b02f62a943418211081a0bec181884113f21c044ec8215041e275c04d817b154a0c0c4fc821105f621043818bdf01021c0434487d90272311472140ef841e275c04d817b075627441028211082a1a2c077866d0ce217242e685d30ba22fbc5f589d517ba27944ef80eb09fa26b43dc87c10e961fe2077c20f13ae026c0bd89d1042203bc1b2837306d62f3c4ea8bc513c603ac08b868913a61f643e0846d134a266c4d481610c9a2fbc3bf880f0fce27e20b0c215041e275c04d817b154a081449e850d041a27e43b0880e822f1a4420a868b08fe1d344be87f881df085410789d7013605ec55283ab13a21a4410282110d2a4c04202937b13ba2f7408b80ef02c21be44e9862903621894444816517d61bfc01b843b13f212cc36581e682c302b410789d7013605ec341869509da13e45f140ef840a026c1d59301022e13f44d3883926da085410789d702f62a943418211081a03bc076866b00fe020442088890e0e1a243f487b903c1045e10a820f13ae026c0bd8aa507560844283850d111227e4381884100fe2d2204dc9d7042a083c10282110d2a107c1098bd5164e2b140d78161022e06cc4ea881b0ba6026c4ae87bd01d60f7c0ed81c31a8103be41c86f926da06d4076409b84262c9c0d989d50ba6206c08b81af042a2b141078bd514a2275c1028211082a1a2c0e78d4101360c0c28681db1a8a0f7c0ee81d907b60f643fc80eb01de32344f687cb006e00e401d8c311a4a1b8441f41cf841e2f5452889d70d06084434a841f081a073c1ef80eb0e4e204440982278d7a074639792c8839f084c59381b313aa174c08b8161035e085456282050d2a107c0e1c1c30d961c9a0e1c81b126e1e846a2898d0e0213f417d8c708367045c0b081af042a2b141098b2713ae1a4420d820513ce06cc6e987b70d96079c6a0892d0dd230c403480391c0d06ce4eb89e7022e05840d78215158a084c593820f17aa0814108895d0f7a03ac40b81b31a820c0c0ed84fd0ce217344d38d390fd61d2c6a241b3841e08444eb895d0f7a27d4075411782c206bc10a8ac50426)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x289e8b0811123c5288e8b1811123c92876890810d22b5280e5018111021e440250dd0d1021e428250cd127021a458250bc4e515ae24fa508c58d1421285686881112155284e1cf82ac94231a649518927104a14b425d9226934b01dc4d2496582ee2592507c55512d1022e04587d8941b16342fd4a0b8b1a25a2503c5550b01281648c8d8e84b7096c92e4a03a24a04348af4a01a066043c80249ff8d6627f635891d293f7199c0ff49f9a01627d6088903293e71ac435491ea93df1ad48c349ed8aae155486a49e9a102269c8d849e780de085c19089f293cb44a4086916293c7453c4d3905c93bf410c4d390be93bb01bc00149d9a042269c7f547ff89021ffa4ebc5590a7105062aa814081774a4c05d49d585c201aa0a3c2cf188a11e45eb814693a7131c1af49d19a2a4a2c45984c710e20d7a4e0c267137f380411149ad80e6489a4d4c7950db5269e00588da934b20d44d049a384d2088a4d0c269116622fc338c2210ce208ca4cdc2db14d90ed61da81c0931b09841bb825c930f03cc030498581e602824bec125022525d6850810d215525be1a4826092db0c6c1114965824a4b524aac955227d2566275845a91b7305434d82eb048e0a7446d81b892ab0434884493785d60592496c25d04c20ddc150492ba31a09ac8be491d84d2092a30bc26f0c2d23b68c7855f217523a617582a891cf0d4c12f489d8642156444e487b90f60482470c139210d233e137870588da1c12461c99104952276090887b0495226e2418c36911322d412547ff8aaa1ffa40ed2130bf510f640e867b0cfe19f45b48881087a1aa4254488181e6002c0038880910b120c22d48338bf201dc41948838bf201dc2ac883291030ff40ecc1d900c9217633d868709e52116190855f0242096e12d843882db05b40304501842e001c28048418abe039a41fd0eb1fbe155c1a1c26f02ba121c0ee834300892076005881c906312141378370904b163422f435f800e0c841af46758b1a19d429c481d81e6493406b83ef03fd108e167842290331634407c5f91003138c92347ff886e30ac0b8c58d08b905b60b681710bca01923f8c5d50ae51fae33d86850b751f6605080a50c7a24aa26cc4d908491f2e32c8dae8f8315f41c6479b8b5a11da3b5c26904ce3e4a340c0a1171a02a2335c8b511c518fe243826f11850f161088215014106d61e283c3036a104c1e283c302120282297c5d50af512be391894282730cc42e1813887ef240c22e42d387e21e2a0dac0a90a3602820c3c3e1066504e60da813905a619aa0c0c69d0d360fda0bec17d030e2d4c0c08bc4830f061c4f7417d96de330c0be8bbe869b0efc49542d38d5210b41678c4508f2171c16984af20cd0b4e35484790b8e311416780330d3e0044009834d05a61a3433e84f90c7d0d3634382d50c7d0b4e34e874b0b4a1aa41a6857b09a2151c38787d105a512be0038111028e131c07341478e1e02a41e08146869b1a7c34e869b00220d3421283f78b321dd42a2434d87ee39aa169c3c10ff104e633581b5085a1a7435487c1095e00bc08781390a9215143a587e90bc205440aa834d0402067c6224139821e1bf4354842d0d3a167416981b7199a04e434087d889f700bc1a384fb04bd12be0da866b0d521f04216869d0a5e12bc2a48541000e0b3c3b5857b09b218e4054476b885a1fa437e86a90d2217742ef879b0d3a1a6c3c7834f08f20b8c3b5479b836e1e6a3b5c69d0d361e3c3c483490ed62042257c6fd0d5210b434e87cb0a661754169c7e70af6267431c863705a61c9c56e42d385a6029c38780fd095d1fa633d867d0af51f9e343868d0af51ef6012825e8a6f0a1412f452f8cd61aa43e086fd085a1a743f381b70a5e1fa429b874b0bba177c3cdc79b20f61ef482947e98dfa1f2a3f3c66b0d521f0437e842d0d3a1a6c3f387cb0a6e1d2c2ef878901e231123f3c66b0d521f04297c6fd0a5e1f2a3ecc42d095a331424084871f211bee01286fa8f9706dc0448ccc8f83010c834873b20d91ef62ca90970f3b120427186888f37331c66c8ccf027212048468797211d1e0e1bc81708eff2c4c0948bc28e9715143a585488efb05bc589476187de080a3a7c2230dfb1bf4840474b8c5a15ea09bc599093204da380c3f110210b6616c82c1066519ae0da90670cd61d2c84982170e011d3648b87428e97419c10b869912d223d42be84370e8311ec09b466ba0ce085c33590890d52424439dc48111d919ae33590668e474954917890b044610dc36987428dfb0c8482146d78bf2130a0dac5c30369174603b92268483085c48288b50e8106d612087230e7641c410b869b0d3223d421b847b0d5206d484a81dd1f2a009c23b85ab0b5a426437e9056836b09043919071042e241441d81b50ba211e20dac2410e461cec83882170d3223d4354843708f6241445a869b0dae11dc0138f9304ce06d236bc5ab0b5a425c36b90548e83099c628867110c91cee1208723042e1a6407388f5098e1cec354908b03ba0b3c23c8f9113560bc4009830901491cee35482170d3223d421b848120fd1c8e83282190d32241447a872320d21aa483681dd1f16004c0138d7b20b2086437c472384321c8a39cc483086d090612082190e7219ac38090928e73086483584b98d32241447a926f087212e400147238d324a8c271845b0d52) (q (ReplayFast.packedGroup 6 0x13746604a5d8d86003c967487b90f6088a52dc83b116a19c252cc6611021295e49982a4945f1e8c51787570c6e15ca0dac1b50655261e0058007130d29562f48d9494a7043485b4a5189321eb437846539892163c3294a4fa2ca04348954a4d8f2a2dfa525d25b14932304512428d9cae0a347f44a47936e02f433e84f8948b01c480449e7939e279a520c729145d187e021861e947f44b40869166945f1e8c3ad48298aae20a2511c2190c3d28563d187888c3f155c005861f0d3128061cb82cb054927e60078c9e93cf1b546eb827d00b6097c11d830507d2243c19940499aaa09fc11d804904711bce3c787890de64c524efc7d511c30f9c4094723851a0b1c1e2453780160e4660a82eb06810d7e3ae875507022d8212dc39102ca0d7c56386671b510486025825b219e096c29b804b024204348ae41218096096c09091228a6f096c02585370d52476a29bc04b04b60484891810f23b2155c34e869b001e28043c0918906421c8c48f8a0684b7048412d89750242096c50d86b113da14dc10b883290eb0abc411425b8242096c5018537042e21d212dc07711c2096a4bfc32117790d7e563839101a6059212dc537024225fc08786b1145e096c1af903291c3155c470853693a3085c1348a3e86bf157c10b835e92ff14dc0bb81130a4604843588a2f0642157c3548a2d042e01dc51145378a6e1ad485d4537824214dc35a89548a6f048429b88f38aae23b602188328a6f1ad421e4501868e14da1c8c3530b6e18a412f839102a504e610c8d1482431ad409c8121009646220a3c077132504e635a813900860444090869b0016001c89f86f90d521ac447b88ed087210dc26384c908f6051c80d44d987760cba09cc12102721ad48c54147828e11d2268c48719a512d626884d884b70c842af825a86bf20d44e84121896a14041af807702410d7e1af850100ee085c41a8a1486bf140425a807702420d7a12dc4c904b50d7e47989de8243157c4f3855f0642085c0058007106a000c4138d15116623dc43784c7049610dc090835f04c611ec0ad815d12fd23ce28084b5042e26ec03988f7106a23cc4fc8a158d52268486949f9842e209c43788351166002c00383210abe279c1258d15086e04841318267098e11ec0ad835f12ff019c7c148f3842e14040398835116620ac0eb89f90d36285485f897f04c623cc1104a15842e1404039882710de20d4459882b137623dc0eb89f9096a1a6c00580070642157c12584370242098c23d815b02ba25fc0338fc493f3140425a804b219e01dc2af82170096279c68a8835104e40c426388b310de0d7a280c4b50272285452080710a0227e2257c55f0642085c2574a418abe0c8410b8835104e488c68a88b310de131c091835f010a27e2519c55f03b926960ae8120896b28cc10b84b5134a27ca4f4c48706e112d625a86b113d112d65208a33042e1a6c03981d7106a20ac45984b5055e0884131897f0d6246c2520c04b140123ce15784b5842e01cc945889103ae0aac154838b05b6063c03584b511e525fe005825f04ba0cdc4bf4a3fa4321c62278c4f109de109251ac5b109e24c524b5c8f5248225ac21a4a339466044409c86b123c904e602181390aaa12e2323c6470d3104e635886b5231e28dc09c85550c8e085c34c413982721ac451b91b1146a191c51f4a358aae28d251fc9a113e528f6622901a934f132421c48e1842e238209cc6b10d6a264c03a8071134e04e2323c8f5124e191a0edc1db00c928ee95e8896946f085c913461f92d223d430f467184d219c2519c6b122c5288e391882694031ac48ee49ff855e0b6c31049e3800e38ac5fe83c490eb21d434c49d987961f5a4c9c043244d238600188e0827304e47f5497f85b6264a479c69b001601d469948f1924e25fa470c69b001620a2441c59f093611da295d2d90a5520a649488f7105121d62ab869b001620c647a8927105334fc21b47ff8b1e25a2379c3ed071d1b5e24c85c98b3e11da025c6b500950d0e242815d04d601120a0c0770dad012e0258343028210f68c5810f221105061a1804b12aa42ec35886b30d52463c8c3918d087a05021a1c3430096010c8c586b10d661aa4088918f230e463489f90bb0abe120403b88288687012c35886b30d52463c8c387ff2319012e02583430d621aa45178a2d0b921acc2e8d121021e473a2e4ca1b0642280c03b855f090210dc47888f7122621d445a925d14020d7c2e1c4c71b1d0d0e0258342887b23cc93686f28687085c1a189ff146e1acc4418a1c8687085c1a185570e761aa41a18a19110627ca1a1c6b10d524354869814111e649b45038974809728cc1a182170d36002c4ff8a370d661aa48e791d1022228ec03b882724aa092c13182692352097416d804b134e41e21a1c42d1466085c00385d1147a1204358843d0abe0c841a184370d12172447b84e510ea22d437c80030246238c03881ab055e278c4ec80a1022223840798fd2887b1204092821708a64794511811100ee1be44138cd3120623dc42484c908b610dc418903709ba13942e1843d1fad28f610b89f30abe1aa4513807713ce4a2c4138d15206a21c492a89d28ba3085c2e88a1494771acc8ad4a378d66433251ac6b121a928ce10b8a10946315642954a2fa252043c8f24a2da24e043c8f1497d82ee25f2514c37b0f6d) (ReplayFast.packedGroup 6 0xedc15c92e107552c9635f86a68a63099c298822296272c4c2fc85fd23f12c4e8b785f722d12c46588914d0bee4512588c5fd23412b5656a858d23392c363fc870a96130b8c4a84101803a0402583cb07238e17f48aa4b078bee17e48ac4af38c5e1852572c013037d2b763f687d695b72b6c8dc91bb0ab2430256dcadb1aca431256dc55f0aae47124fdc5bf0b7a175c23a40d981aa27ec06c4ad98056096256bc5210e4d2b4e18b8106931f2124133898f00892b46396800b0a8a001435b8ab8959f1cb42a34acd87d20c2c199473b842e1cea565c72d0ada1512430c48510c12b2631685d50cae109255ccab925f52b1603884c909851ebe3d785e702aa05441f583568f8717dc3e14ac386ea0dec3ab4abd87760caa55cc45100ba151a558c65908492a9e32f84f88dcb4bec22685d50dc922ae4558434954b125c6ab86f09547068432e81a6952f15f43c94a81860a2a024b6c26712d90f6618d9356854f1b0c15341ef87b207ba15fc025057d285e03a8a1684a71ccc12944ed800e13b223fc03108fd279e01289e694a31afc528409f8832027a12ac6af04a914060118500935b1aac4d64a6f8d6229ba366c6b50d99015e2158056946b00b451a48838d86220a36bc6bf0dad06be35b81ae87fb00841fe494b802e252a1fcc72d07f1168635f85a08c9b1afc32646298d8618a2542c01301e600840324a8183520fbc1784a7f83aa06a253cc5e9035129de01580110d460e82538c429247d0e86123829d037208641f083a094a7013c4964a118e56282e35881ce935f10a44bac6c3136125be3f687d491b71ac498647bd90e2047a10cc6c500560bac60a896f04311c8e00c87228def127437b479d8056236a024c6af00910e4601983908a9b1b0414487bc88fb00ac360847c84ab0024006804884330a74175854d04a904be214898281d7051c10c89750aae03ac2e6812f0f3a2862097c12f135e051c10c89750aae03ac2e68a4f13cb162c40ec529103a248234cc69909022ac236aca710da927763f68710935f0484007846481c303844c5c2c90fda1c2a36ad2132412116c53f824288fb305417581b9053a0aa41cf828718b90cee3ef82af0e210afe36a89cf04fa016c15f833a843308644c5855708f9262e10c81211422085c4d786cd2175086607590cf0aae08648ef89698b1e1e8249ec0430d31086607590cf0aae04bc090800f043216cc8d54219843212e243fc2c91045206e14a83888fff010c4ee4647917e3442097c993028e04bc3ff8a530aae010c32347ff825e43642ab80eb08fa47823d0c04312d117c63ca86f68b9b457408691228aa3010c2e6454d869e0bbc130447d8086282a097c12f08af010c2ab85cc86771014199412f93ca051c021897514ee435c2c68a4b0ffe0f7434c8457064a0cec2aa85510a9a206c3d092a310fe17c44c5845d025e11f449e4a7793ca051c4ba858d0086003c4b484570aaa434c4c190d4944711ec0b849ed808628424f2c0eb219d01263608048935b1ca43d1875491e3091c14e813d074120a644b926d1003010c92d45378b1a17dc40044af89c608ba075c52301d5065e3f6870881d714dc35f84af0d8e1b0c478855711da14dc36386c30d7e12bc47880eb0aae010c0cb81250b9a28fa0cbc557022620a40218557120a039c93788b5098e13242fb89ad2076065c15548f181d623c403b8a37217526b615782cf04424084134903491e3436486b90bf12ea20ce2c788f0895f12bc47980430a6e1afc36384af01d642ec85f90d3106609a448289ad13da22d482189d38fda08841578a808e2b010c03b85f9247912be29b86bf0d861b1c021871501d612bc0899161229e44fc092890504d222d441d824b0e3208844f2905d055e187e3f68a80895f155c08683a314f2311441484af0aae010c30f9226895f279425791269053010c88487ff23211c5602190bf21a6241407588b5107619c485d461f808601c43ff90388a6f187c29b804314ed14de29b8a8512e90b361668397055514de090800f13622a5c02192cf0a6e1c542fb8a67144646c238aca23236914de090800f13622a5c0708557259e14dc41485f7112e247c43792550e2a01d4038908120ce3fac4e9822c9053010c842807510512a5e090800f008626c496790d921aa155432387148abb17e42ae4a8b8cc2202a379c7290f461bca478c33f11e12a16021812121ae0c943ff85f70aaa436453790d4950717dc44b4a8185520b945d64a7f84c6366a53dc3f3102529e63a982ac94ef002c4ed47598fee1d62538c7210e3929be007930c94a7294c85249df8fda277c4ae4a6b8fda1d72436c2c9081a107c4364a258aaa2362478c5f7144a23c4296413182ba04c230ec7cf0e2103ae09086cd01d618723a3c121085a003c00386cd05920384353868b0d2a08f41e284db0e8e1c424edc699124e276a30ec121085a001c36682c90c3929a649385ee94bf09fc11c49db928217e403b89da8c3b1a2c34a83c50c3928be3948a2e81c3001c070477d824a00dc0ae877c9053002c41440e18d9a0b2420a841b01c120a60018828828317e465d81408e2b297c38a49a9863626a43ad46f38d861bca4edc57d13b64c52366c00705921b32533c55524dd141e206868b082a0e94283425b8d86002c086825a94cb0cbc164823c94c31f7c3854a5f8bee))) (q (ReplayFast.packedGroup 6 0xd5420d841f053e08541088bf712e62adc43484ab04d63cd2255cec71c4e01bc1fb426d80721cbc03d824915e200e401f86830d2216ec21582268493085410789cd007e106c206835480f71a4434a84b10f0a12aa01ec48509063cd43c28f20807337c47938215041e273401f86910d06170401e88bf04a600e45e38f088073094c10a820f139a106c206803f06ba3cf410a82130b2a2afc58e8f090072091201ec215041e27346f892a3049209b422f845d09ba035c0058253083608541078211083e084c43e888d007600f457b8b03052e20d4434800100f605e45fa8e1e84db094c2ca8f3c84a700fc7564249a546085410789cd0836103401f835d049208541098abf163a00ec22e4249a546085410789cd0836103401f835d0d060844124884309ea09b422d84dd01ae2fcc1294249807e09245e88eb489eb00fc75185951dc109b61078211042609b45718aef02f220d2136c215041e084401d8835152a05e454e415f8d060854107869516dd054e03c86910d2a006c3df40d184ce088a05bc2150422004c051403f807e38ac0a98f27016e38ac009801b1be20344790415382a6397403a820f0426057c0188f2f04da05445df857d16e63b32136c03f1c56001c05b4153807e38ac3418215041e1a2c4e682f704da057c2b08007021a0f143088bda807f1a0c3458071007e04340878e871d9a3cbc30885f901360e2c0c6403f842a083c01f8e5d139a1584136403f974a17a40388683042a083c34a8213015a2f547668bbf02be3c9c27a84e517f213140a9815112220cdc0178023242648247848df1048a037c01f845a97ab2e942f480710d06083c345821302ee18440af8f2709ca2fe4262815302a2244419b802f241249447844ba5842a083c1098bf51d9a2e94784802f139a054472e857d17aa057c7978beb9282248c48984e90ab92f56109820f174a3c2401781510afa08544e68e5d00e22f54793426d8d061a54279826c974b08fc2b08f2717ea3b34206841501360e941c580710836083c1098e871372063448185f91e5e33942d7857d06ae24fc0a780291cb92dce2fc888e956f30245b98f16955b3c445f58dea816308541078ab7155a02c45d24c0984ce09ac77c4c01906a22fa559c215041e2aca546c88f1cd100fe01f8a8c97ff484c5c04bfd88ba3c425fcc57d02be285c79340d18d221a5422980d0911f2cb4296418d831a223c5c340d1895603425fbc69108361a5420f84b1053e258252fc6af14bd2fd610782110345111e223854697e7000441a4bf18d8230325f5c4851e2d2f8e20f840d05e21a0c34a84f50e7a2d7c1708ab694cb106c20a801d0d76038c2b68a6497c3099c3824bdf89c6378a5eec267048520762a5881c96bf106c20f829f1c0637ac1708c0b16be32725edc2a30135218e2498862979700740084b2d800624a2283c6830a0d0fde00183f6963313245d94af1841e084c5e58b1915e204b45964bcb97b633c40948bca97b704ac0938bda97ab13945bf4bd18b1a16547b34bcf8d061a5427a820f0e7a2ccc67d812717c12f364778e64979316545bf41e59e4e079479e4bc7867e3cf25e2c45b1783000c4814bb592262e1a587c44d08f62722559cc83156602cc5da4ab7842a084c5878ab70072302a55dc1d70577083c15d8bcc8e7f0854108873e8e7b138c2748e648da7106c20a83350422084c2438de71c0e377439e832119aa1b4c55d473d8abe37741378487182e1cf46214bbf8d06083c108868b034606841d1860e9777106c20a841f081a35bc4c48e68976f20d4459441d80ee39f20c5c41d0836105420f840d1ca63b147528e7f1c4a075c0d6818a9767157c4a44a8791c6157c9aa8438926b08541098a9f104e11ec92a8a8700d1010e021893490c3010c4304bb180862ffa507c043141d12e602184b89497010c52545d38086174a4edc04313b5134602184d094cf010c533432580860c925d6c0431b8926ee02189ba8df3010c37c4619808618620bfc04302fd298e0218a6291df010c4774bab808649ba5d4c043248909de021827687bb010c1ee4b91808648f209fc043027d2e3e0218d328863010c2184b8d80862eaa415c0431055209e0218826970f010c91d4b8380864a2a482c0431209250e0218942928f010c4a34b8180864a9a001c043000501ae021806a96ff010c90e418b8086062a0c4c33f0b2a06225bece2b1d0e4884766426d842a083c1364b79885a2dde34a868b1bf9275602189d496e709bc1358ee69313010c4c44ab5882a10341d240b9842a083c05c4a9f8086334a41ac043106925260218d148fc7252470184831eb102e65db87e3156a02e454f47e3842a083c3f14b6f89e6035a028c9272482002c0284535808614d2320c0310c812db6186829e96d717840b74b698c6a15d25b3c65f0b79050e0a187b48db7121436d8bd108b92d9631c834c96c30a041738dce96bb176c2f0854496b70c4c0854b578d5e34825aac5d50c6e10920fec3eb02aa07f21b1c36306452d4e011814e969315cc67a8574968b199c1014b318d6a08e2384c69b0e112cae28c84da9653146c26d4b278d7608e2569c35506b21b1412e45218a422b4a34cc6c713cd15ae2b58ace842f085c34c418786ea061a1dbc559184249721d5c7ed12ba1f5c32d862d0c210be62ac824b11c64974091874505f2) (q (ReplayFast.packedGroup 6 0x20c263843082f3020c26386e11c5e23bc7308b770dce13740bc80010ac105e612986e11c5e23bc730808316ee0f140098df71d1a057400386e709ba131c3488683041e084434a821312ce2be45758ed302f21be448c84be8dc31a2c34a808300f2136a2b0cbb5097d020e0418f2086bb085410880a2810b16345bf4083842a084404180850ac20214436841b041e084420a841f081a075c421873f13d5075e107821110862efa042c071099221b401c886d01063b3403c820f0422208c1d18843055e068407582c913b9020e4368253007e106c1078211081a084c4b9806f0072132404280831c8e06b45d989f116b22b9c7378129024e253c5c28b7b137a0d72041c25303ae020c1648960810b01bc41388530ffe23dc0428e47087206b4370808d126b0abc3c3408580de094c107821103ae020c5ac8989035a377449a8e7e81070854107821101062d6403f8aa0810708541078211010a020c54949dd9dee2eec49a8dfe8f0f1ac44ee45618ac2387a1aec78706b92a6e15180d4952b163c4474961842a083c1088baf16a2020454d486d9e4221b420d820f0422105420f840d12c2000403881a30e7e04444f5c0eb1add25864b08973842a08442b08e2a92c321b479084c9170e244c446cf410986083c10885e90bee068c0888f2e90fb13745d4486d8d061054345840d08d30e9430a809a816f004c23480b68f7f00241e246e7842a083c06b80050789078613481e08ae322d44824561859e029a234cb7907890fee107821103410cb6108821510d108ae2f488ee83db11ec07141d18d22106c3db81d1045607b4129422b807e106c2068355016a03a421480390d22085434a841f04264b3c0f786bb05e211a425982a9002a08ac03041ed9e12074405a80e908521a4410a8695042607b42be81e308d21aec259801500c2004413181211e923d343738f5083db3c245e3803f083610341aa86910f6e083c1098f351e723cf43cb8bd3164204a468641d19e1200fc756841b083e0a6401f840d06aa0fec19681d1085202d40f183fb0b561acc0f643fb8072107c20682f114d9074620d841f053200fc20683550d221edc05a81ef178e074416d9207117e0cb41d18bf301350cb65e3869108361edc10783fb0ac23cd41968ecc8ac3083c7808ec51df21e5c0eb8bd287f7083c7b68efd1dba0cb613481d71741074601f841b081a0d5405a869108361edc0f780390d061a5427c81d083df1cbc3c740b581d200e401f841b083e103436386c308c6119c1aa82f114da39747568f09016a3b320e8cbc705c22aca05ac215041e2f1c55d81d7156602d454e40e983de074435f80e908e107be0e884290d7e1aa40f141ed8d221a2c2b8841b082a0cb41078ecd1e723c847768f2f1d0e075c2aa8321178507460e8876901d300e407441e3807e1a4434192cf0ac1074610a821303a201a46f8803f083610340f18415083e07bc0f68ea91b1a3a944d08835000201cc04d83a31d4507b60e88ab7085200fc20d840d06aa07b44b98f351e12121c5e38f210e5e1b0c113c6b30d4d07b610a821303d907be01c8e5c83db2584554803b15fd07961648b3083c700e443641d18836085420f8213053e0a64013801500c500e620d8215041e107c10989cd007200840f681d103c607bc23183fa83c7074401c8021042a083c4e6841b083e07942158733044e078c3c08298844f079402b8733041e10ac0e8803903da08544e686910836107c109894b044e001c00a829900d21184358874a8e8f018438bc26310c907be01c802102bd07960e880390042085410789cd007e106c20f821303de1c5c0f1826305320054031847b1d5a0794784471783a200e40108215041e273420d841f042610a44a5871700c2487c14c87471e411c5e01c8021000e2efc76689db1e5d07be0e88039042a083c4e6821303de10a44a592cf044e001c00a8bbf1e6a3c247668eed09eb01dc32742278072487c0908f2083df074401c8021042a083c4e6869108361a5420f821303c613d414c92cf002a1aec4f541d1807200840af84290d7e074421486bf0d2200e4326803f0d0605cc2de4039842a083c4e68df1007200b406a82db03de094c1138f088c431afc214803f0d221a0c3568c2f08ca158602b85bc844f10a41138bc717f50e9e9048b80844f0e9c5f38eec83df085410789cd03de264c000807701360e8c76341ef842a083c4e68df1007200b406a81ef05b6158410a82111e6a3bb431082af078a029c113801b098e01dc2688f208c9f20d44d04561956e38ac16d82430a6322fc136c0711069089e4118ecc83df1a5420f872708360a7c01ec215042221a434a868b05921ad43868239003a136a01ccdf1042a083c4e6803f0836084420a841f081a3c9c01c872f00f600f47548227053e3634242826b15562d8c0f78ea510d20b2470d807f180507be6f88f27083e103420d803f082a00f41138d8d090a085401c872f00f6083c4e6829f1d5209ac55586950e4e3104181821316022e8c6e680ad13424a8c1aa845d08b62fdc327871703de14c41d78620844f13d41138038807b00e47938df1007a09b227ac00d02bd00f6397803c8957007435d927684db00e4397807b1e4e37c410a820f139a00fc20d840d04da12ac1aa8af089571cbc03d803f0d221a0c20d820f042210342be85bb1086) (ReplayFast.packedGroup 6 0xcac04d8461036102ce01a8111000e020c348868b09262d2443140b180ea01c401a8215041e08441d18e431cea2a6c050403980723c9c1098083042a252c2be86830d2a02cc05a8c2f031602c205ac03f083610341aa8083082a107c14f809b09560caa059c38d042a1a0c1078695139a13e2058c6bf255d02b634d84630899026e041841b083e0a7c095810106b901fe35d8c6480f7223c7974039806a00e41d1809b00023a1c0eb800b04a6020c20d8215082a084c4158f271096252c31080b501d237c44bd847b171a0cbc1b8833704c604042108ab6807301ec5e68039072600d40888bf500022e1c4898213010608544a58001098a130c26e84c71be20004129815d171a0cdc03f8e5d1e122ccc2d58bc680ff084c0418215129600fc20d841f02a600cc1c689c318de0f444b882a080f700d401c8111042a083c5fa800100f601fc016887d01ad01fe041842704a63a4c0ae88a11bf501ee7938035007204441fd8bf5015a020c0bb8691083608541078205042210543458213005a035c06a80f100f62b2c5748af7151e30bc5a087f90f6e35ec5eb881707be06ec59f8b3d003a2cec9b383b9066a0c0c58a836d0b2101ee01a8215041e00b406b8461010616ac01f811117ea0f44071846b0a760354109894b07f6109c20d8211083e273415180b1052e0aec353835d00f62b84544807f15f500e601a8177010600fc3488683083608541078211082a1a2c20f840d0426183c04d838b007216ec08a8af915d62a4405980ad005a2fd406b80d5000e11841518811165e02845858b470a160b7c03f83df0caa08242a58e431ade18ac41040b3822a1a0c345860f006a083c10880b3151a01c44f181a2816708541098a91041e2be43418695016613e459a41158426020c10a803f0d061a4401c85bb1296094c743815d1be100e6341868b0c1e094c01f841b041e084420a840d04262ce45f78b8b024e34241aa8e8702ba045466b8df1139e0caa01ac683082a1a2c2068469006a1a4401f8683025a170420d840d00720d640c2412d825a103401f803508360d6434184150d1611a4041801d000a084c10a894b084e106c20f80b501d2188422282a103c610841ae812a825b020c20a840d078a026c1d2812d092603a2096c415081a0f1404d83a50426020c10a894b007e00d420d8359084e107c09686bb03ca0a7c36380330c92073c0f1931505462f5c3e7933a825b103420a809b074a02d41098083042a252c20d841f05421054206809b074a00e401f803506b225ec21081d11cb904ae095812c878b1a0c34586150c221ccc05a8083044f109c113439391de391a095c12b04a50d7655b8e031bce09a46f5412d84a6083c10986d082570d74096812b15d90d76129820f04262c0c0938ba685771afc606418b805a13e20bcc4270d6616ca094cbff1049038627183cc817317dc26140b18106109c00d83c507260d7203dc0830d5a106c35d841f05321adc20a833504a6084c70b8e391c4e388c71e8dd5064209a40ae8afc806b020c359803f083610340bc83550106109c3488683006a141c01c92cf0d8616ec0c2403581061cc40bc86830d1600d42f480010c2a00e402b86c30006246405c80b1002e01ec22484c70e7a12fa05cc03f083610341aa8837030902c60bc80350d061a2c30a80b1083e103401c82f10002020c22884c7170e215415482af16f902c620f840d0d061a2c30a8039015f0bc423c403581061cc40bc841b042a084420a841f081a084c04d83a50072015c3c286c30162006c43483c5053200d497d854700f6002c03040358106006c1ae803f083610341aa8427087602bc72e8035025214cc1c940b1881a105404d83a500ae1b0c04187310d2a107c3c2872702f200e4178868309f20e2c01f869108360aec19680e1087615b453280af0f6e0a640c58e5d0e7a02e45af8aad04ce02c2070c0830e621a5420f87850e4e015c361841b042a084c97d854700f6002c0708cf8865b001c22342bb881a105404d83a500721a4c0bc80570d86020c3988695083e1e1439382f10d0613e4348841b19ce15b43db82bb003a005c22182991cba02e45f18aac8577026c0bc8731081a10541d280830072015c3618ce70006240c129844d08f60aec00585490afa39745fe845d0e7a275476b42bb807e106c20683550106109c0088533030b04a472e41798106109c34184150d1610342d9846882a716ac1c641298e7a1a0c34a84f904a6084c15d8bcf025a04a458d40af842a084c03480af00c504760ae8b8310e2047205bc01516ad02762408a9e8107054c00086e1083a02dc0a980010dc215840bc868b0d2a020c26d832d0d22027439b857b098e094c10782130abe05744228b3715ea0614762456180ee37920a9c09d02f2020c2638bb31d0d0276041809d0dc200042f484c71721027605b808302f22de4345869509b61efc03c869108360854108841f10d20f142b086e702a64b2446d84b305421edc7b6857b0da602720a9c03908f2107c20680b502a61f8c36082f08dcf1a2c34a808309b62ad462245618d2a1a2c04184db188a105420683a50e563ce205bc6950d16020c26d80b702f315840bc85e90dc201dc76946e181061a443418215041e084434a868b09b62ddc4b38007014115862b084dd01061a5434584db16ee1b9c2748e608ac3)))) (q (q (ReplayFast.packedGroup 6 0x215419d88c511c5259e263871492c3120c2718bc492bf1ad4391494b804203cc06c41e583ca111429e480580e2132421847a780661b1c12e41ef8f461af437381ef100a0d52378cac70b6e1b0c0f7838f0f1911fe35f84930d5a1bc452887a70bbe11fa181c493060507a63f681e885b31adc16c40cd885619b41d18a6d002206a4066836187de0d8249cc26f072524be33e86850c1d24ae0078aa2902f200c3da84190e4d19e618a82988ca3205c32886788383434486a85552199046e08d81c0920f007402448eb8cfe1a342dd48e580e22e42444c321177a09a4444897691bb01c44c948d589de00b42478472919b1cac3588a6a9193001432c865d01b522ae5a1815491331cac4b7488d8ada2b3a43ec48102f503c634e80f090db1e3c3c583e714b121a62d28569024d15862b08bbc90ab156419088c8831b01bc0c64117822e061a28fc01d10c51446288851f01ad211e090869d09021a0c5f243038d5a11dc23a83030d5a1bb23b0c47716ce11d2142c10f0509131633380d30ec10cb635b856d0e5a112419692fa88b3120c22c84c50afa17a421b854b0a85211620e8adf077e074a421c0290f31208627282d0902311ec6a385788fff15542a842ef85de14fa3f2c6570c290f1624083c48fc715f45d84133867e04ca3e7c07510691f2e03a8994817701b406f80bb10551efe08a815f19951e6e00380050ecb1b0c2d585490a8a1d8e98a89b70cb218b43ba81268e7f1cc42d5874a830f0eec0c3459791ca24bc2cb473d8cb2143c09346ed8cbe094a2eac6ad002e193462788a906e6175431a865f0606049a096c4930d7e1ab42d5873108ee11c4002800b10c604b42a446e988522c92373c6bd14291b9659685288dc3135c22741ed803a1aec4af82390636098c4d283710a9607b2220c1a903460efc22046d389d2132499846d18bfa2e42366c6c708411a5634f86948d2f0b240f2869585560aa411e87bb060e1052349c485120e2a62348c82313fe29b205ecb0501791a3e6ed80448d17019c030851f0951080e0d18203034d1a0e2be8d83086d05260a481a88cdb368430688230746079c0d3465585560aa41ce83970b2519262418267115518ae01884748c43138c1e24607890e09bc455453b8b5a14ea2c9c2e3022916463a185619216250a078c0f10a9114ee34e8549006203c211ac3090469107e1f9841e87730c541bb8114838318ac1dc81c08a17196427c4507874a0f8c15444f18d6e1cb467344b580ee12ae2fe8ba888ff1ab443192650ea200141c28c29185d11ae2eb812687830f0408a44698856196c3074461801a003c333865f02a1111e1cf8114888b0c54376876488771ba4475420387ca080a212c13b083f19a40ff441d91aa0eca20dc5a5021e0d1432e8150882b0eec1f18114881f17dc5c8440d97fe3562109c56d04250fee28a8b5a87bf07e40f880d3055a06641d243d18fca20021d4c92b04ce09bc8d7436387520d8a1e6c763090a121c8e643c784d23f521e2cbff08b50e6e26b845083fb07f41004393a1a60c848f5411b9132046a1b6c659108d0d9e363838d136e1964093412d8cb218b42b281e3024e04b4625403d82a205642f0803c86bb00a40f88150810700a4041434180621e6a142c6bf0062237c1ea85ad0302168432c82df136e180c0934133a40e30d4099428185020a1408a43339fae0c847ce43038a1e127c22643018cbe1134287825285bf15143e5854885b31cb42b6800082e710ac0b942d18bee2ea2000c0010a890a7e94b8242852f0024353425587760452000c0011571094e00086e4849300045aa421580022b32109c00115a108460008ac8830f00040c3420f80020952104c001096901260008048840b000436641e3800213c20ebc00105b1074600083c6839f00042c941bd80020b420d8c0010601069600088cc80bb000402e418b80020d020c2c0011271011e00080468303000423f41758002181a0afc0010735054e0008366825b000446e412b80021a5a093c001084904560008332820301d400140f180021a6c98a8659136e15140c0866c81d31c441888764816b32442078c48816707dc6cc40b1887202b69178942810707c4591807b82a200f61bc8174806b00040878017092a16b423984770d361a8405692fb07aa267428785651561000601e8035098e000401cc003140900d601c803d000200d410782110bd2000c48c81a5098e0e8c01a8001111900fe2729330807b00d410a820f0422020c4e68249007a00e42f481a517ea00fc00580d701aa0a8c059403d810600f4229803f0bd201ea01fc035007e2fd2041ce5d006a00f41078211010600e42f481a5074602c42fb8f40816300f47974083806a00040018903177e001c041804b09ca1a3a03dc00104a63cbc2c6807a8137000c48c84e5098900f6000803502222fd42f48b871226131401a8bf50bd2138c01c4001837a00f41078211006a00040d1803f8016057a01ec035041e084400081a30222002c00381a50106109c01f86910d06085434581bd01ae035405887b905d60924151803d185e218c35f85bd136215d201ec0830d66084c10a894b006a0444213803f0d221a0c20d84150d2a1a2c20f8727053e1c2c01e87f90656026c23589b10b7902ce1098083042a252c01a8111000e1a4420d84150d16107c059829f164e) (q (ReplayFast.packedGroup 6 0x328a2e4c4910b911b7644085db8bb60ff22f1c5f90bfa47a2080c10112091746130898d125a102c1ac44d589aa112a025c6b30095105620a82aa8a0f099c60d418b8ae2092a090c8c3146101ae48d871c809704842f1850720f21c9c8e7811122b601cc02591a90c9e1b72025c1210bc617442839079239e04448ad804b239a062c16d84e900d5178e09089fd0242141c83c85e322b601cc59686e70242178c376915a8bc71d2439b85230e4e086c283804b0242473434d800b02ee043450e86e70aee0b0c19883210e7a14a42be858f08ee47543bb85e305ea1b8c3db877f08122d123bbc57d0d3a1a6c3c4878f06d61dfc2f287828e7b0484283873d20f11d2629182c30242141c83c804b239a002c34d93150afa14a439ed26d00ea2e0a393c12113dd1bd652d89048a0f1aa428381210f3a46a435a918704d21ac48e98905116a092c373405180a224f2376c5f9146104261a6868702111b9e09090cc8117001c04546dd8d52141a34cc00b01e6252c1f280d48d2f01dc41a4507824247421f6c507055503be3d186070f1e0fb4077468f8d8e00cc5c746798eae1d742ef8db281db4db4076419b8c66066a336c2ad0a1a06921d6c35307590d9e316877506cd108613f84208cc700cc3638017124a12540d986ed08e906ce0d98c7c89a301c426484d08cc3361422e465b84de088a1d5c3ab00cd19263558a2e85871cdc16140cd8c1a03321cac0750729020e0868082816719fc059436780660d9a20dc03108350f9e35d83e6869f096c1a74611800e19b2303c7290dcd13c62b684f08be71ad434b442587d610922f3c0150d310d76086835c806b009c01a45c7802a279a29dc6ab1481060608781808a431cc43cd45198c5e1cf2288c10f0a75136e3608a7c888b19a453d443b8d8628d220fc02711050fce3c786610f150f9e17d84d705ae1414222870c8787171c3d343b9836208140084383890a09ac3478bd883cb00740f282bc8657002c00383038d7e0c0a0cac00b000e036c06b832b032a365a108c8eb04210e063c9878b0fd623ac33185d9024d0cae00585111b310c5e184874886230cac3ad405d80ba147438642c3838215642af91ce8507155c4f24255a3ba06448c442398fe61f5a10ac31715ad06d68ef858d23cd065628d844c830f198447040c7a06606b48684067919a019c39586b10fda1d541c080c682371a1434684da81eb0c4439340c787860b0c08a839f0fae0ab41f8804680cf1cac35887ed0eaa1e1c38585190dba10ac03380f50cd20fcc06387db138e049c3d285f4818f019c3c386dd085603d41f986690d621fb438580c70e561d5428c8429036a00340078427001223341c083bb022a1c9418a83170a4229ec0328779115503d63f6872b0fae2264317865d033e1842063c0670fda1cac06387d717262262063c0670dba003435887ed0e161cac3aa88cd07020e0c20f836b018e057c1858d48818f019c20f81770e561ac43f687550f0e1c2c28c86dd085210ac0da84270e6e1ee43ed89c7032a136c03c80c714ea046c4fb40c7919a019c1f9872b0d621fb43aa838106d61e1c38585190dba109c4e384db0012107c3ed819501ea045419486a3001a061c05080c704c219a409380f30f4a1eb421484c70636181c324418787021fb439582150fb61f5c32d877914f5019e39586b10fda1d543c3870b0a321b74214842b036a003400786a3119a0e040c38067042a1f6c3eb865b07da278210ac3bb07c208541dc8ad2830f14643f6872b02b208e43eb86f5030d08e61c083ed0ef210ec1418812836b176404a88990eee17ca04ac62f0cae049a033c8cd0e561ac43f6875507021e1c38586dd012a06d40334095885214643f6872b047202543eb82550cb213ca12ac00d01b6035c1848414812b1464213862f09b610ac006800f0706196c3e980d70c2202540d04239801a22644ae838307760f9c06d80d7061204520dac42b085216fc2ec82070eee2262033c7870d621fb438585190e561d5412a8067135a1eb44ef862f024d019e3c386b10fda1c2c28c8067062a1c9a033c72b0d621fb43aa87870e16146436e8429084e148400680090472019c0da45218bc612a2033c06500ce14842f38208836b1b7421380090f0e1ac43f6870b0a321cac3aa88cd070219e431781b509b519e635887ed0e561d544668381157a257212ac6dd0d461e1c35887ed0e1614643958755119a0e0412a867d0cf21e4c3da42558dba002435887ed0e161cac3aa88cd07021bac392823904aa196c55e87d684ab22644ae880704a91ebe071832a8c0f181c2c6858f15aa47d441f91fa8c0f181c2c591228c0f3ecc88891370c0e44c236ec6b10e561b7435346798cfa205a324c57d0e5629bc2a286b1052e1e1c3f6870b0a32131c3aa88cd07020c6c32d81270f5a179c2f187a50cf2019c97d84770f5e19248ec85951fc2467c8fe860723ed1926886911b226644bc3248fb08dbb1e1c39586b10fda1d5438586dd100714644ad42838d621fb4395867f0506196c3eb818705861c2c37ac72512b50a0e1c086b10cfa22644ae83ed1006061c6d983570e4a0a0c37a445f97fe117a4b7ccaf1279239e27192368de300c44db46ef8bf223ba1a7c6290b6e1afc018835302ca239c0ac86ef07de1bc21a4c34f06920452462c01314e1215639885488677) (ReplayFast.packedGroup 6 0x29041208f9881a3099c45880d118a2219419c833d075e0c8c1798ecf1d964b72520c64d145f15f42f749bf8d061164420c523162220049368897214d11668b2914f08b2457c89f884103c210ac517833711620d6c46f803109ba252c5208805137d2106341913f14ca2e049048337116228bc21592c90e5a457490382db08f22104264900a908324f4920803f108129965c0891b066e22c48b3835b11be16b426e864d100a3dfc312894c946b450c4dec4810c411166341845922be44fc4de81e183c22e024dec9bd146929065c09209127a01d44b5881f240e132413482db08f2404a51aca29129645824dec8df137a28d426e86671b52290440284791296404a22cc68308b2457a52dc4c901cd215e26e880488b344fc42b845894a32e049098a4c88b32e04909842b0d521a9c3968459149b4574393910088b324f49208943245e2e04909842b021e293422c810f085645747db84e500462014200900a88b301d48ae84e508b1293648288b5170248243398841a2c641747db882d201642ac264884094932e0490484171891215e49e87cf10ad290651488df137a137433388051b5211e4805485794824174482885717024824016920705b611e40cc82ad05520e9415783e52016035426480711b252906514905d146b237c1ef89bc83c324348b081e122b928c62648d18945f043c1ad4a29867e440250ac4c911ca3624073409d899201c404e49538aaa12e2405c02d101611da341c68322c91e6e25c855721691a0e3cd914f0d0645743f5c58b17611a0e8ad87eb227e28548af805722ba458413484810d06254c6b69162942b236c215915e94173edc82e882d20151fae0b9915e8f371fac3cd9165229e456c89f91610852236c8b18555111242aa3cdd1650fd61e6a4dfd05f202620b47dd49a9867e207a4a5c269103d1e6e8a7842911b644fc8b1916122be015c28891010f360c8485547eb929626a43f5914b22da45dc2aa842901ce131c26490170d52187496447eb9352252c8ad842925921aa43f591630aaa039c26384c920161876167861d18891fae8a48555127a25a43f590fc935312848af494b8852327a458c267103d21662a58066829f053c42c8154881b121420647c18b16252a3d3ca4911fd1d9e4828943173222d447d854b1352088a2e7c4dd0f810e0e13187a70d9a0b6c19b85ce8367005c3618495004e06ca129c58d070506ce23b81b30b62094a3a6c42713051c4e01883028dc71564190824b0dc626fc45887670e9904c62c7833f026230d46c3443388661c4c6b6489b8dae19223e9c0ad11351b6e36d8a4d0fa50e0e0ae838291731cc43c24519802a0ee2248c8b904490fe6109898107f2124428c9314891f16ac2d285990d6e15b41af848f024d27fe3968a0a9017202c23a49fd83c611ca4fbc6b90e450d9e398836693e31aac37449ef8a9617a44f344cb8bf6138c26549eb86a615322f0c6010ad508ae02580f1111600b411590588bbb29cc44740638bc2177403149e78b5a043c2a141d983b2018a4f2c5f711c911ae32b846a93c7138c4024895912a06a2405c59903c51996332880a93c317dc2fe915e83fb07f40a849df890a4a3440a4837906e18b4961815893bb13e428588a493ab06fc2e349cf96ba05ba3c4c78914521e4a4e3c5ad021e00c403d40e981d21c220a9c6b70ada0fe40a984489387006c05445a9821e16a401481fb007911c633f8470937b043c94845758cf619f42ba444d800e012c226407b80f605624d2c10f005200f227bc02909ed09d600b8274930315b43968540914b15242a1872d0fd11f6e0028c2e89e3009c00b898089b32e543dd84d88953145c254435f8d6e1cb41af863b0c6213c23b4c24f0ed1135609387d509aa1ab425844d5803615a426a47d58ad22292287c7db030e1f52247c48f25f61124002850f18f92656003804b25f5264608785c093131afc64f475f8ffa475a250c6bf02e50f4e26684a1002e0f4a184c3b31262035c184875e92ef00c463785a103c525ce00e85f292971e845f4840c927f109c62d493985922e52496c56d00cd23ae359873309a615a43008ce682eb1ccc09381750b521522470c0170001236600e83b8919b363c91985fa8b2729b4139859291870dac1c044998d7e26dc24c847686cf1b1444585ab06ce1512259c6350ae511c633e8657096611c2455cbb90f211dc619f8c491ac21dc2441c55f01610cce49c83328933126409345e584f209ec08a4539a5f62da4226417182e22fa429c44158b1624fa02ac0550bca12ca023c2e505da011c20a483f80ee01d47f24817804e03c207cc115034a008407c80d89027197c06b436780660d9a408c1990229201e05681dc8fd723d44938811086d185e47d9255090e09bc30b88d88fa7196c45c8bd88d07012c34e92a311ea1a0c22e46db84de1b6a3dac07509ca2f120dfc04b0d3e00540df40f1809603c23cdc269067e26fa3c1c42b13051dfe2be8b228dcb162c2ac86e4845f139411740f18b5603c23bcc4830865149603a84e509062f1225fc525097d1dde45988bf0ce5192e5db8c508b8b155c2fc8c0687830f8c1e0459786fe011a22ac64b08aa17142cb41058a3604123a4c5d70b751cf63f9870a8e4f138c0624087855e0374043471d8ace166c2a044918922166423b46e780ee416a371c24b1322))) (q (ReplayFast.packedGroup 6 0x49549048d8708e215844b7810f0d05158639d913f00762e0490482690a46232c6c3847114061cec89f817b00762e0490482691b0e1a8434d876708f6440401885ad05be11ca0bdc03b12ea268401d913f0e7625d40bd897f0d421a6c2b04485890a18822b0d16522b6241449e88b5254642ac36c810f125a458c19085610cb6152c4708fb682f705ec4d0c6c5229d05ee4bf817a931f2b947dc417b8a4645948ae893d09021984951817b140525fe363914e92eb1cec37a913e83c307848b24471847e1b2434d915b120a22d441d847112d61d0a4b7c2690d42241450a88b51076402c2388719118a417239dc8cb22c11b8e263847b08991b66526916482eb043c0ba420b8ece45ca000c6a10d361a8c37180170002082c2a586d90e7620b47f6897f20291cee81f897f20c11b8e350869b1f7a3efc7cc8f7f0642006c37185608cc31204350893d0e764a8c330496b8ada321a465c03b11961af48b286bf22ba24f495185fb0b16457a44fc89f11c524960878a50923b0b844a648fb8e0e0fb2465c03b0d82453c01d88cb0d7a4592410cacb10422232469c483110a263c47c48cb807644fc35f915d0a461a8c4a1893d1702495495192090e4e28dc03a80710ce6280c50548b980e2403243ec4c900e210d243bcbff1109216e27183a0908f263460e835890834a8c920820a907b0ba414048318066033c64c8c6f0a262a9a410c57d0bd2239a40bc10f08ed1f0e01587988e27163c2f7403b807606143898992813701d404d42e780560b9c653476f899223922e7cba90b9e223a3b6c2630ec704fc4a1838b24aa295a192c5f706491cd62648b8e8e3b17dc477471380ea41721d0cb7f19fa2ea20c2c18507411bde4e682eb053a0c4c5298010830b00bc175853f0332061236cd017105a418a36ad15d10fa4402312c2890ded123e39689f088ff216c4e344758ede2e02206cbff0e4d0f462158974807700ec8a7433d90ee2542168c4e305a10ae62d58731081a002c3794233815a10da082c831127900ee1e882330f360ae41e8803b0a464524588847e807700ec19e810488e319cc7db43d1820a109c01d872910790ebe00b804b084e1db21b1c07513a10ae615c915e867b1cbc11342b9820a0ae401d42f38e621a1433e86150e3908ce1798105007608cc3a6852322ce27848b1817f21550c06016830285e7041401d88b922bd0ae6398822684671ab421392ce820b0414180823308e2456a119d15b00760c04082833d1082459c2fb894310024954936889722c209a44d182210bde15f41d78269127a49045628b8124121ca439b8233103e0bcc19b82b90f26232c3fd88d306c60f4219ec1050602148c01d833d1626123c23a916a891f123c8b7447582fe42b219ec105060200ec19e847188e217dc49e8927112e11d219ec33d091f24f44a38927256215442f7854b0afa26b430387df0ff61f0a23aca67216511c64a9917888b301d441043018602456a21ac9b914090c0601d830122be041401d842b0e621a9c025843522ba2e044a19213245e211c8b0430188b20c040f5c42b03d5116635486e90e62457a21ac5ab0e62222c16f85450ec636bc0138470881b16ac077888a820b04148ad422b81a22e02082c105064642aa082d15f22b600ec082822b081a45848ae821789c6085a206c03b020a08ac02b915b0e5e16ac02585450a96222c2f480f1005a205c8b089a111ea49040ee87cb1f1108ae8a0914708561cbc353822b1469041601d817322d20414180d1710d52138c5c0880501a2189480841058e5e10a496440d192361b5201dd14f22ca1164068913f08ea00ec2918735044d00ee29181830d6e00ec082830122ce20049368435002e1f048ae4301a2c210348ae41058d6e0c047db826722ce45844a18801116223ec9368a29006210cc2f7847b1a2d00ee01d91670bee45742c5810500362004936848e820b17dc082403b8baa459c7db85f70076006c36c8862807700ec0028c2f0afa04164478071201500ee24985d510c60c0c3898d0f16d600b4514835b020a2b0458f803b19e524262078c2d0aa110d621a8fb88fcb1b64627448f8b1625bc61c852688eb44fc0688475091e1e6e48288b50e8745848b1891d21551a0e8819105123a4272247d15f091e034223ac4750e86129434147439002245c48288b50d5a1a0c627854b22c642ac190824b0e8617c613185f088eb11d48af47518ada0cb40d784490cae2bca371c54b000111fe0bf90a6819f1d44067847f1211123e21386b71a0d11de2b68acb111a0d7c3f244758e5a303222cd16501a244fc22c848f12f64584134847722c50c0600b8027124a12541808474891f0344113873322bd11668b280d1227e11642138c9f0d061b84247915d22c6402c03886e521551a0e1208fb6891f17548b18fb704ce11de37190aa88b311648af43f9891e0fe222cc6ad00ad03468ad84590f361a0c22c852301a22c1c400926d112e42a2068c68308b2034423b833c8db3152c2a844778bee20049368897095e42ba21ac58b0bdd0cf685b83238aae12e2068c9bf0d06116419191670bee20049368897128623ec917925501a23e64013843308f610d426390b104d2088436c82af0e420cf4358870c81a34954068861722c110ce5178476867b10cc8594339899201c44b54323a2ce17dc400926d112e) (q (ReplayFast.packedGroup 6 0x2d62c78941133e248426e8879241202d2344c58f05b605ea335c0710e6913f601686bf0926252406787610e061dd43ed422b89c608aa0f7c767026607bc27e855310460abc53682db0b97172c12089050cd63f5a2e5cbe71f3913f6356842708ca1842237cc050fd6172a0f7c76710460abc53682db019a07bc2378823055e29b416d8c051f9d11be6028fd306463e720f7c1ef0ece208c15781330746033423784fd219a474c336c57111c513f624b84fd09c61a2423d853b0646479481984c9150d14ee3368295150913f625c90d0892f0704161855723c911be099876703de208c1578a6d05b603343958497239e138c29d854b09fa44842c68653099647543fd846e8a77138c35587eb23aa1af429d80d1063622b4112449782661d9c0f7885909c61a2423d849689fb033453683a315be282c30287f0892f29b417686830c220a5445e41ef8ece208c1578a6d05b604cc1d181ef09fa10a40168011003e026443d81a70342181406984991a76125c23544fd980a3f420f7c76710460abc09983a3019a29b444a91d9239a13f44bf806703de1fc430287ee83df03348ec89e10d461aac3958a6d05b608fc50591230ca6477c0f787a30f1e1fb45614a0b83e20d741398167034927864168a5b206125fe12a8256912b0dcc46280d3112925de03886ec92bb107431c8844929300b43cc8493084e07c44bb86050882107431c87c0861307c4184487b8c1607dc0d1415b87fa2a140ad826310f522864bf847083d71af40f5477180ee09c23b3c14708e11bb6001891909922b146c489488ca300b461744df8d7e137a2a9c4271141153e07982cf0fb113f6291855703821d0c86744df892613f20ddc5f900ee105421386ad08ca137c0dd90a1152a435a26fd123152a477a20ad0cd03764732138c8350eed056639580290a46019c3f683ab0a960e2c1cf8527031e1a0c2be81d5158605620ddc7b9085226240dd86ed0642247c437925512160be20ddc0770ece474a0a4c267024104ce0a38471082a257420a814708e20524088907d029210540a3847101d60434025800f0016001c82990431cb641e41818a6d20f6119416d858d210604cc3b8833f0ca606ec62c854f0aa609c426f8650882b051c238809308291506536846505b6150220ac415028e11c40a48111142605240a38471082a01d441a88bf0006240c086864f14da449c16d8c4923da268c8ed8089104910564f0814708e2052420a800b000e0c0c08880750096003c50191d909ca2dfc5e48465036910560a384710292278403a800b000e0c0c41a88bf0006240c08681110096003c536846505b6282c20a8a63036a293a505d1231892477a4f0c14708e205244f08a0b028e11c40a4811114271a448f14a0b81d61a448e849e1828e11c40a489e108e204444fa91cf140b01d44f8c00312321b4a4f0c10d0096003c0759121205e01b4536846505b622648ea49d19f0e175482349bf8bd21d4a4dec1d514f112fe27280750972000c3da8a63123210bc25f49b390460abc32549339266208a44ac27311292576348907e9133300462446d5884e1b520a4c147029211c23a9c3a314da2a04411418792ba061c44c461187461d4c5364149847e0e8c536882301260b3418282f107de2252066c42b0c1a360430883a3019a0524008446f8d7a11ba4d6c4e31751268e0258a5c934301dc00189190abb138c2ae473989d24cc21fbc48300060fdc47b857d1b061ce24c7c56502e925fe03b885a92df449c6c391ec911700f42a2473f8b56222c39f85450d1a142c6d246078bd21f2a237c7a30c0e11bc3c549519f9e0da48174925a0621b847e848e1898e326a420c841127922f635e89b290c701dc2e94235846a029240bc2c102291f6e35984488f831ab4224479b89d60b84068436988520da23b3cb2d11da25042a5857d0fb6218a113c72f0d86089a3a1c42913110ede19083b68db301dc51b46d5821a316a341ca21022a06944a8466181e6018a04bc097062d196e2b090348b973f644c18fd68ac340e44c190368a8331248f34317862e0aa2245c58f02f503e607c81a5142512162d387e90a8111de23888cb00761a6c2e5847709c625d432d85f7095e158449e92a32482249c22d84bd09160f1423d84c70a961124242465ba2b21b143f5917a8c4301c45d4461fa2861b1c89e45cb8002457a2b0d1570d8a45d2238c471000e000401d897508ee457c075915b090e453c3629164890f1a6c3e04477a2ba00ec4ba897e88e3000401d847108ee45748af914f0d8a1fac8b24485a2a21b148b6447788ee1bd439d447780761a8c465914708e2450c4de91410002138c8a2893d13da1f3c87e905900521e640089007002e01c44308fb488e300ec363914f227e00ec465873b120a22d441d82690e3209a482e8221055e187c3a1420b8aae078626480b082f70cfc62488bd0d4249b42e54001807600043628975229d00068b2803b03c225fc492803b119605ec39d913f03c2082c4bf8b812426251c48989431216456c23b847122ba23740004471890a4572105c97f1702484c105810f0da9082e4a186a10d3619848a98471090e09bc30b820a88e31a8450a900f0d46263a0f0d165119605ec39d913f08e207841348b810f36482440b8d87220107860f0915a88e31cec89f803b22ca09a446589431702) (ReplayFast.packedGroup 6 0x18244524177824e05dc00f426b8e72490449e42538b5a1afc101c6f111be00c4617810f13b9054e01986c702a507be3d98d23050e1b320ddc1110c0615aa0bdc85706e5054e64c8c6f0b4a0b5412784f90a26054c0674177822219ec0e3860304050566264871481f31be423840d389de31f2066c00b000e06ea05ac0cd010e02d407c80eb230e2554025813301a64622099c9a112a903e605a80eb010e461c05a80cd0096021c4be847101f246240d98c872322152c4cd865281f3021c07c80710126406a07cc4e30109034e4b388a8819b033404390ba819b03340438fc0819b021c06680d3087a03ac8c340d384d6021c8c580eb0262094c8cb89a32329033604380cd12aa04e421e40cd84d6021c05a81312322094c1139188816b021c8c5408d82220332045c0f30115021e046804b001607bc09280d3016a04cc0ac8a2721a6478c0bb80770df220d44138903123222cc45f8853082a40d40d68a2105ea099c7ea80f9081205ec62482db0552021c06c417ba3da268c8ed843502f60a7a17ac05713a60bd220aca2700ee20d445f8177000e143420a82670a9e3f5220ac12504860b6c15682a90d320abc20a443982ba01021d5d02f105a3f3a17ac3930e0902360ac808d05ea10ac05a8133031e03341d544158c963f52046c2f5011a01c442d408d82b202d486980b523b607bc099802d016a034c8f1842b019a0044238852100ee47b44138835067e214c45f82451892099c16d818f1faa0aa40d68553055e023414fc4c923a107be06980b5053e0bd40f780cd11410bd606980b502b2478a0f7c0d3016a07bc14fca0300ee193c51641ef83de11c4066813303de11c406991d9085200b400891250746208c0f88273034202644534271a06220b47e842118e660f5430085ad11aa263a0f7c4f501a602d4099807723c6449c8ed842b0e6600a42d683d5002215142f4854b104e2ea491784dd08e611ec221843723a1034e0f780d3016a04cc138841508e20e8c536882302b20abc17682db0b1a114c092804b0a46434c27185fb0996021414f8c5911f21fec038826304ce0cdc19f9255206a3f548f688e3130e1cbc8f582f50b2e1f743c682110eb510560f7881904e305640f780d30096003c05a896508e2434c1d18a6d23b60b6c4d191ed0ca6122c2ac930d23d504e62fc8077027107be06980b502b228642fc807701d6474409cc04b000e2eac6168b9081a704cc09c855301a604940f78159026602d40698139084e063c81a801b14e2476c2c689010eed07be05a8071106a2e1c32788bf12263f544d9826708e225bc113855d23b504e60ac80b523a204e481a8863012611c209cc071099204e42a5855500ce47aa0c7d035105a3f52069c0d302b31a443b340d38266034c05a912710c611c41d18a6d104607c40d082db05da0b9415783c9022a30143f58fd523da059c1a58b5281a702d409980d30aa6063c016879902b240d421c8f8282b304cc069855302b209a421c8faf1f3a11bc4a184c724aa092c11089351fad056609980d30aa601c405a91271faa434c13389b91706209c494889124aa26cc125847123d627cc2fc8158831f02d48ed84391fa1034e09980b5094a034c0c79127200a10e420a418f826600b42148011016a063c36185b70c5226dc02a864106960d44341418f8266063c21c895104e207ba21cc69107571dc423841ef9f063e742ab8bab012607ba138c02d0852148c01b840112a240e47f8855711120eac81b418f816a04cc81a88c504823f52069c0b501a6448489384c904d242842ab8c07087217e447b8471116a24ca069c133005a10a400880b50a7609a403882710d8616dc3148ac7136e01541ae815108e2075406985f905520ab4157838b0442063c44988b284e304cc05a853b04e215042438fce8a8304cc05a802d0a7609a409985230a82433448288b50756092c8e94541890e04ca138c69108e201bc13843ab8e561ac403387ed0c220eac1cf868302ce2b0c0aa88370a1d14ee24391d0894b04cc8e69123090e40c405a91db04d204cc48288b5107619cc1108fd1055e004c0798823014a259c2384487899211be38a88e508e217a41d18ade882b23147d741ef8bf211c20ddc661110102d60f7804b001e02d423281bb028e11c450181110a82479c45f859512010ede0018903123205ea0ddc0b503de012c00786d908e2280c08888230a82476486882af116e262492a88e323c905ee2718d8f0dc6116a05ac1ef0096003c0758465016a05ec0dd858d103211c4536882305b60abc16185cb103a313a0ddc17b016a07bc025800f08ca03ac0dd847114da0b6c161832b219e477c8ee85590ca50b0e29191d3058625a48ea41bb824a03ac0dd417b816a07bc025800f08ca03ac003817b076e11c450e8a4f14da0b6c243822a876f26840bdc0eb02f617341958a1c82f717e403b817b065647748678321076e2f84492417b81d6105205ac1ef0096003c23280eb02661cdc4fc8761016a163440c8471074629b441182db055e05ec23791d5094a14ec271903900e2021205ac76103de003c4c489f90096119409980b508e2477c1d1868914d902d6075804b0016001c35580b523e91d860f7800f131227e40258465000e1d843ba89a1090e293a3bac0eb134228723b0c0eb0096001c2e691cd0d5723b42a5896708a1))))) (q (q (q (ReplayFast.packedGroup 6 0x250c09b861700ee46bc46585a1010508460e480f10116012410886bf0b42237c1ef89c6842310a4024802d0116043c2ff80cf03920604216803d127a04dc47a807120523e048158a331fdd078e038813683930124045810f08524cd4024808b0b5a00b40878415019e060409b8077027a0002067c049005a022c0878429019e2f2c0e4403d81e2022c08785ad009200b439683450a8a0db46d781f10079033e024808b021e16b40c081c9159619444a19255019e0ea48d8917d049642fa09ec35d16460de409e8356839346a40c0c391009103c6214808b021e012401685ad0e661514108818101e207242ff874b0fce046c4ad853c8393022c2d68d8102eb051c00040f18116043c024802d0b5a1ccc2a28ce50c0214442b3817503c611cc28e8517032d022e024802d0852022c36180f0825b01dc45c40ad8392069a034c33f1495016614484db00b201a2045c429011602b409688d923a904b621490d706823f644af903909a2122c8f691f10d7e265a056c08b08522364024808b07220ad413f829108521afc1af91210772265c89480ad02590d7e1648a48852301240458391056a09fc1a0829105920aa416d835f224e3ebc8028815099222aa1afc3a718910a46890902f1f9e474419f829084ff46a4810807106823f1426891af0d7e09fa1a0c4290a310ad62148049005a05be2ff804b0e45022e0b7808b051b237481c408b82de464414691b3011609047ec428d84ba01220b7c16f06820e0c14691091f82406c19f807106be0ad48c688350c8d0d7e0388049005a461c264835f231a1afc2509193149629cc218435f91563442146c38302de0a3415a835e851b05bc1c18341009200b414686bf127a250c4829255107619cc7e783391f050a361a0816f051a1bd4893438382de11e462282db07160e0c8848c49117e22ec41a8c4d256201dc89f808d23261ff44a684bb0f910e0e0b7847905b60d044a1890524aa20ec3398c491f5d0d06045834106d3237480d43418682022c0b7835f0d7e1aa43268373093a15f426e8367224220148024367920a20ec19f8d870be211d21afc8dd0dea40d2045cc45059e022a148c5311a210a3619f881f11620f1a0b7c04902de097488a416f80920e440b7819591ba40820b7c049072245f462282cf217e022c7e2815d02de0ea41af818b235246c4496819482df01241c890bf22fa00b435f82910942123c0b7828d236a46c419887fd06422c5a1afd1af075227a44258b8081170124462811101150d661758847048d097636388f0832b0654088825c868301242a9804b009200b424a8553190e15a42b2853313f90ad6024802d0d7e032c2498c2f087a1f04269880a851b2a2c3329314832b01241b386b707f20974242800708c6119c6818981110e185432e84d70329034e5f6870a819700b40694069819601a2142c0330d8e291c1c6425d8d6e0fe42b68acb06be16642d28467051a049a11ec57d0a85041e08384190626358c1d841ef802a17ca024c1010092264c03881ee840708ec5b6823c826f00c408785ad026e1a842a4825d0a8904b600c90a1200a157c4d34049809204b40468161828e25d2096c12d07a204b40809083210a419c024872d127a241447a92411076080c82985ad021e0a141ea8acb0a8a41fc2f490790a962b140ee816084070cfc52588b1056a15f47c7864d20fd04b6024812d0d7e080a096c049025a080e080907f20ce09a40f3c905116a1d3a096c203025a1cc439f812d0e6216ac00581e72629080e1a085ad04050d06024834100920404841908520ce0cfc52588b10afa19347c74341a0a644b489584e905730b8413b42918d0a19f42cc8498851b1334224425d8a9617a45d4894309ba48bc21f847284a70c8431f415789921a3a024c1770092055c36384290e661e020abc04901f3241404680f8809305dc01986c708520124078c73101e21a9a024c177020201244ff815683df257c7f541619f1e0da47f54157a10642148408b81121a25e44a38c4d0f2e1ff41ee83830afa1d046b6404982ee01240f786c712ae0ffc01986c708521ad416486a70c8a1c2c386863b02c20bf43fc4153803635ea09bc93d11ea0d0446f847b09ba10dc4f78ba8819f46a401a8fc48093054c067829100660ae4024852102ae1afc09b825c819f094c1468153052241c47e291a900ea04b424982bd09b2084c5c18827019e21c442490bf0e0607b2129c25322290a360a986af0d7e0a3413fc95f03621cd4810425d88fe237a0abc03305721afc13f825d07d20d641ba82c902ad136600e8302894b01d4373428d80e201d414641538d96054a24bc6bb09b10c26014830888ab13fc22a40ef8d7a03ba245c0711631121e2168496890b1adc3a8435f8ada0d7a0cac04b032911be34e861c819f1afc06744438d7e2a9221ec56510d10db632b836c88431ac44c542bf837e0afa20ac7310ec90d9e35b896a867701c441f42f58d86172215cc6c108410a7e0048694810f086c04342878ab20cea0f7c153020241fa0a9c15302ef0404838415382ee04b40a9417782ee051c39d41e7936e1afc15c850b090a13e20bbc6bf0856079c964811106ce04dc01986bf02ed079e019842b0222004435f85ad26461bc410684f90a1619540f981a303ce279a0bbc69d0e5a07bc55286250856044400881770b4a) (q (ReplayFast.packedGroup 6 0x61412e87c30d82060415981650b2a2dfc184c071203505967e1901f02ca468a159d10f1f5640040b2c07110c105168be919323220e0c884413382660514075918a828b462c0a28353026612fc27181650cea155c820416586be1cbc271905102ca051c1e2847720da29b441187530d7a0c141a84165a0a2138c0b282e30612143402c82b286bf1fac8374353828a419c22c9192861341447f384c900e22eb44b0906d13d63e2a13fc67d0cbe199c03d4145a31604cc271814504fe44242c68825141e203c47e918f08ee313439583a314da0b6c38f87fb15b909fe18484e308a646442c58c3b08ee0e8c53681b915be0b6c8be860b04fe31620a2c4e306a60dcc8c991090bee299c8c78147078a1ca423b918d0d7a1e8c0a2833d13610c26271830885db28841d18093114d076616082a8828b0b340a282ad10da0e741a58114828b0bb40d2834b164629643c54133828a461c02580072316138c099858d06e6209447e88ff122649b42ae90bb08ee275c1d18a6d231e0b6c39584cb0ff61f742f48527185a12f20a2d187231607641af836920ce0e548be83a723221cbc3c2918d028a24fc7e043a789c6162c61d8a17137e11da1cac7eb02f246421b4c1d910860da21afc35f23150e0e2ca833f0f4e0312034c59500d10d7e1af83738a6e464a1afc35f06a6464c884917d0bee138c49f8fc106e6419c0a287cb231a244435686bd0f350dce421862120350d7e1a99193221224dc0b285f720ce0b6c50b83950afa07541d64353a32612bc8c84059841a1b0402c434589c60d121a8c2f10bd20fc41a88a97248d0c2618483a314da07c456f82730bd20694923834b0efd08d600d84d705f60b3c11a8478868b17dc29a8c2d175506ce20184f680db01b40d9434183720e7c175819905022b641a386828613268423b41818f3a0bac0c08aaf03e20bdc4648c5284ff0cdc13f42df89c612d2119c48104650b0e2648038856b120c119cb81242611746c2823285670f1483641738d8205ca0c3c73319ca151c0c3850f0c6e14ba158c42b12ba151a05fca7f017d0a462a585e9159d01360118b530f6205a402688130b710a26271887684ff00a40f88d5d164509760158d7a84b716bc42a421189c62ea442d85fd2325078e8c881e18e62076e5d481df16fd07664f69108839301dc1db41b381be19bc4154181821a109c4ae81f108822114224868710ba0c220bdc7a310d9056e275891c82af13ac15c414589d60b844ef412d8bee033205ec6c304b618a42db83530179041e2be84dd0f4210c42a584c70f81033e2aa81e0819b17745d440bb8aae041204bc3971695022e35686bf085211f42d987431061014603880bb137a2ea2024c14708ed00f60288205006a051c01e80490baa014402581b3020e12544ca854b089a131c23b8027012e022c2a88071019d025e24a8995021a033404b4107a316280c8f191e704d226a2067d01b010e40ea028c4f1009307bc01e814708ee0124086805101d6461c04391d70bee033c075864d093a0dcc2be84dd111e188403a902f0dba41e2067d1870dea4742028c049006a473c8c58035007a051c50190d10096009c37a8a270d7e193424e83730dd215f432f836723ce26bc3b991e5090e110c190848b09f2056c8194049807a2374024802708521004817901b010e40ec2fb88291fe1012601a91cf006a009c214840120664344024817b23c5012601a9033099201c45c78035231609a404391e9206613247988f2d0d86479c402890511ca24f407384e709c222d441d861b11ea156c1108d87028a0acc15884551866292a01ec03d002e17cc01e8495028e00d423b80490096265408681b30cc6152c88a91b312d246b2024c4f1007b041c0248051009603ac01e40518852231c024c107028e11dc02480eb235203ac0a38a1d025a40bc03880eb0d8e012c21480cf00a2475a096c0eb0d8e04340258429019e475c2fb88ef20f22d84175824704ba28041a440cf8b664c341614049828e11dc08380cf0852009c2008049025a1b0c0c24049804e10a4200812d0d8e012437b81f104b904de03a80711fd5033e01384290802041c096810120f2033c7f5412da352408410590be820f00d48d6803502020e4483e4097847e005c24a8027006a10a449e8927075e4bec454854b0a5215f4239824f0cfa15d40ed8097020d022e0458430820f005c24a80270ade076428d810680a317dc02840f18992103a067c07102ad022e6a687a080b30454174853e80ab081499a40498c9a12741b980590a9900f62f391a8806b00f411f8049005a022c0878429006a033c0788055000217fc0f1900a819f0124016808b021e10542d6803d085208fc0678055266a000202ac077011604dc01ac03d047e00d402a80f1809200b4045810f082a16b421481f107660d74591837906ae102c1f483e101b60bdc27684ef02150156024802d0116043c214817517960124016808b021e10a42ff812d132500d6045810f0092231401a84290b5a00b420a803d047e033c09680f122b6475c2fe8ba909ba487c46f847300aa1a8424d874a819f07c41d9835d1646059c026835707d20bda02ac08b0b5a193401a80f1021e0124016872d068a151416f8daf08e619fc02a841a807b033c0c08049005a022c0878415085a072401e85ad042246cc7e291b122fa) (ReplayFast.packedGroup 6 0xbac15482af009a0234000807708fa24b4048cbb70449015e026842b0aa620b417582ad073e1e7402b847d011a00ac1a0818701b218043e8821516521c22029c4e307ee1a4c8e8404f809a24f402781110d2e0002027c04d006a02448f091df231210ac015937301ce013c02980370aa609c41ac91cd0d422852073c2eb009a000412d85fd0eda0a72048c04d012202b6088817481230134215803505d60244416855309b6039c49e804f254623d407d8727106a01c481c409181ce014e026842b26e60bac01a802b009e02b42e886a103720aa408b89cd0122014a08bc03503ee067c1268548815b1b0405640fba242449c518900481cf0134215825d26e5031e271894c815b00ac175898d048e00d40278a09037101be0d5841c809b0e44026406d8c0a057c056404d85d611e406380e70266013415482af14da0864036847723ce476481991e500de138c12b8bc90642286a063c0e70266013417582a9055e06e41cf8a6d0332086423e84790d06045c0ff80fb23ce478c8f28797239e457c0e584870aee031c5c440fb8aa607e2073c0e705d60134536821908e226848ef406d85d60134536806d01f5039e02687eb0272039c07591cc81cf0bac536847108f2086408b815901ce47720acd19502b2407208bc11701f504e602681d505d629b409c847083ab013423e87eb05d60aa4157855301f607540fcc5710449045e17581850d4206e41cf819904321e7423e87ed022d03ee17581b9073e1a0c0ff81850d4206643ce847d0fda2b0c3ab80fb15b107560ea804c822f00ac1408259022e19e2095c58d127a1e8495182e681cf47342aa802b23be25a449e80e71732448c49384c9140e40c423b83091fa20f340fc92f102561b040f8820d05de057c08a81a1038a007a0fcc12b0d82083417781f902be04542fa8238861320b43518b6103e2140417787be83f307c40fc8ade814f0854053422584420ccc11242b18a96019c24341f989f6057a026c39103f201348f491d90432479c5c0893d2426490439380e1140507e61c881f884eb1d7c8ea41f9809a03ac0fc91cd056224dc13a41f9861247842fb821903f10c264d0804d06120bac0268a3f09c60214038847920750c26025800706890b9e2a58a2313290aee27184aa826704cc8cc42b3a30e3f0480d84d1231904b6038812c8563475c29b912084eb475c25791d482171a8c0c2405385d6014c4e685150215066e42e819a8167196405941ff870a0dec56c41e383fe014a026c39103c6013453b825d830a096e175802b0d8206e40cc825c809b078c026818483c708640f1825b23b2479c206912484b7096c02441f983720e2c09f91de809b24dc175802b0d4606e40cc9373074a102420583e1080a07e402692fc84bb0e94204840b080a0f94613425b8432096c2fb81e303720e2c49e813f2546477c506912a84b7078c8f089ed2259078e175802b155e07c442e80d50a2a13cc33e86590cbe025c079808283bf134c3ed41db81e6004c030406b80d62e02095c6c105cd042e01580d507f6042c65a8ad880f719ec34285b900f503ee1be82a102560cd418a81e8816b043c12d405180a200d40ed405183c60142036c3410225014607d80b523163f04833806d230e03ac37784e9227e0e8c0288a3c80db02d48338fc1231603ec37784e9227e29b416d806d046a406a0c6c0330d8e0f0c18a8644816b076c8c590bb1f8202d48c385570972461a05ac0fb072245f485d918b005a077c8c680b50f32406c0388835117e205416d82ad14da0e2c23b85f90319077e01686bf0e860aec26f832b0e5e00ec27e882283ab08fc175818514da187c1759199217a17e40bf919b08f201dc2fc81b90716077c0ea88590a55084600b82d881f7028c07d8035231103ee02480fb03c700f40ed40fb83b610a48c590bb23263f0407d85f703c6461c0758557112e29c4491891f003e4ac49178c4503ba0e2c8c68b750d7e299c8c889b1231d078e016918b0bee0e448be80c3203601c4066888f0d8615f48c8813d106644220edc0a32311066e32c860e812f025c0d440fba316464c38e9066811f18cc307404f84ba023c0f889cd03be013c07d86a10539028e09980f9014604cc0ed8111021e11dc03b84e317522f142fe8481222646945e4819a83b7028c099842b03b6138c8c9906700ea281480d85251f821004572802322fa44241c181e283b7028c099842b09c6464c0ed917d0422406c41684791f820b6c44289df11fa463462681eb129a4642108c87d22f9076e175818508f21b0480d809d2319072624184c900e22f7a07dcaaf03e20ac432c89cd01f613ca0cdc1eb234d05163ea84d7059e31141a689c28147461c09980a3011a000403b84e303920e82051c145230e04cc051800100ee138c0e481e0814704cc05181110e62076c0c040a38266138c08884530aa61cc4108801b05b224f495185fb08b615f423d88550a8a18242b284d501ee133c3c2801b10d6028c3c4819b0e020ab2108c4e302220c240f04145828a461a0efc053139a1454201408f83e210ac1d98053139a145404784f30c1210720a2c1451326076e03a90668303138c0ed416580ea298c0ef8ba8828b138c0998145000201dc0b28bc1175217f48d380c52225059603b810f042105162718165028a04f42be845e82cb04cc13a811108a6))) (q (ReplayFast.packedGroup 6 0x3ba004c09900fe25cc060887d059201fc39b903b09c60f1481a80b71f06221447e8c4d0be60aa400482db018e1582060c2c900ce058c0cf409992e640bc0388099239e2684168915b10fe475a04cc973205e01c403f84e30592058c8eb81f70be60b340dd82ab055200540e9839d05b63f3c04c89df098e474429e81eb05fe09d440680c082c7081416484210bc22cac3c3413587462b7c3a9407f92be058c03f8135036e23744a98ffa836f058c46e8ff2826b04d40b1803511ba3fda03fc135047e0b2435a803d006a00740db893903b601fa09ac95f03de058c09a820d11ba3fd2106c1631fe23e740e490cc82c7257c46e813502c6080e8178323206507fe4c9807700e204dc8059033076627b480241f98d76235c15b80bd065d058e4af816283d301d43094163806a04d40b1903723ba21f48e9416382c623740f441f78576456a0f4c1472015058e09a803502c640c424591cc82c70b2415482db0be6005404682cd040a04d40f481f7098e217c29e81630ff21c842718637047a319a0fbc0710916026601a91d71f9e138c6c78bdf12220f3448d81eb013107a681787d31f0504d600e86bb059224e409a87bb05fa0cba0edc1db1aa5077601485fe83b710646be820283ab0c1c17841cd908a1a1404141cb980220520dbc6bf0d76007418084930a3e343c29c8575049e36920d6c54b0b01067e08d8786832f01c40c64191830a12c20c6c4e3086a131c58741858cfa175c30a898081eb1cac3f6806702361e1c0cb823126be177c2b9868701e905e600e82d88237046c2594105805a0412077c5af0e5a03bc2a4408f87ea06a40d08809011d05d626489e482e3063c83f41658ffa356a076c0ed1071057e038846c819710ec01686c305ea032c093415997022004936921302e102fe37080be828b1acc0a24139884e211209ac01d092d03be39480ee804300840ed4033830a00ca04fc09f006503e60269180804b086c012405780ae00ca027c04f006501360268032819b0c8417c40058bee000c06689291232001447084c2817b0e5c5cb40498d66006c26b8c45059e11444e187110c720efc3fc403380660094051402f8d3a012c0734025809204048428033005e009405e9079127a490407084770df6278c7f5404981f20096080907d009200bc01980250fd6420a012c2cd004901ae390806a804b2c243628349004a097c41e8260817b0404017813520fa02f44824135806600bc080814708ee27b436a9052817b1be423b8427017902fe1e984d7059e256c386402f806604047c78453011204d4024802f022204040198453011204e48408b8112861acc909925508b611ec17d813720861bf447182af017d04e64108073026d00be080803308a602247c7802f026b21dc83c402f820241f401984530112012409a90850bee14dc829802f021a1e6409b8ba8826b040401987eb02f2420a099c6e52199039e2728164817f251c489894312162ec44d68d8f0afa17a426385430a961d143ef871080db0edc4104033806601b205ec11118f100ce01a80330202421483e80bd20f2115c82140bd807a08d40808033210a00d483e85f7026e173a04cc94d23a9024600d86b30735022e1df868080e7006c16c4033806601b6080907a806700cc01a808b020241f4075907880b33f4c0758fce806700cc83d806d239a01648ec842b015a01cc7e88ae501ce40c2039c7331376246447b817323b607742a586070a8d01b6019806d23b224b4056808d084e01cc7e88ae5012101ce3998bf123b624b48ee907b015a01cc8c48191119d0246818907b11d6095419890cf039a13a40db81ad16e101b60198059a0f601648ae8a6d07460b6c05f40598dde41ea019c08b00b241e401986c7006a41f44ed893d08ee0ce40498fea80b3024402c8035239e1b1c21484e900ea10c440292c9098e11bc8194059812200f401980590e5e02f41e786ef08ee29b441183a305d20b8c2c9811506d6276202cc0910e8600f401986ef08ee29b441183a305d20b8c04c820d0b4201642c987b300da0f2c22281f3024e1f5c34e844281330e8c53680330d8e04e41c689b705aa131409a850b0d9d024601e80350122473c8c591e31fa6434450882b104a64792048ca11007a0244142857d17d611dc0498b0900ea0acc5db82850b62167c0c684290b661cbc51083490d9a098c1288221240a0abc15587cd0e1e27143b44091807a00cc363809108ee29b41d18285026604e41a386cd04c602648c691871f82463c5129190827300d41b081a906da27ec2de868d0a1504ce53682e305d2164c15085090d99026601e82850afa00cc41183a3085202640198429105d02661578011013208940d38a5511650246039803d050a15f45b9408b80a2022c363897b012241fc01e8f8f04de079a048c03d01221b1c4bd803523ca022c01a91e31fa609bc0c590d0812300f404586c712f604cc23b8823055e01d4048413380661b1c4ed40bf80ea2e1c2c488ef09d217a405f4117973607a207dc42b132d039e03b89f0817b0d3c05e40ad811a11c202bc219009f0134056804e80a7044436c8000809f013c026803508fa0bac15482af00ae014c8c491db1fa215c454c40538146013c02b82eb05520abc026808d000201dc23e873301ce11e449e924100a6363c7c184c91f9d039e051804f00ae) (q (ReplayFast.packedGroup 6 0x27b48ef41a38856479a047c08f016611e20ccc42b084e44ec898913508ae428a0b6c4af2259058e2158429067e068c521408f8856023c06581df06b610a42df816d1486058c0cc81a38b2a163c8ec4199885610a40cc905282db10ac214816d067e34040ccd125224608bc896416d885610a48f391df23e611648414163885610a40da912a811f01440b681630856077c00686a508521a8c043808f01e6493406a81f506aa0e3c1c0408f82c60664043816d02c610ac35284290d46004c461808f0346076408a41a588561a9435181a4834710ac00786a50d4607140d081a3077a02a431781a58c1e11a432b8792811f10ac35284290d46230c043816d02c6003c1ce808e82db1a8c431803a82c710ac0ef800d002602cc0d480bd02c60aac18b81ad02d9058e215800f0d4a10a43518305054604541f483ef07e2058a059c013034a0b2c05982aa83531a8c01d8077146e01420b1c1630f2606a42ec820683330ab40cc82a907c2205a106ca39143e0874515420386f20ddc01041f7801a0fa41f580d483bf1a7c35185c70099076e2148009118e3f1a0dec27b0d6a17940de873c83ab09ec487823683a725cc02841cb80e201b20d6c3e303a9061e2a5806715b505ee1648050829f1fcc197410985921952081c60d030d027e00c82c702061a0408487d8802b09f40df82bf002a08ec04f837505d62b620a5c025230905161ff81cf027f0e64223413580460d2c0a7412d8e6604b43f38546825b1ccc2a38ce50fd2092208fc0870049041e21586bd0295037e04380090145032e0438050810302043a685d51fb647cc24980db04ce1afc86c82fb006a47a481d813100e2041c8964081a1b2124c06d8035025a099c17d813523fe40f4038800310562e0c48c884b10e204fc89c815d026210e490080df213600b40658c6f03be13742a584c10102047a09fc49305f640f4038803523fe1afc083c579020e18aa09ac12d01b6099c0c5412d8baa3f6a082c26904ce3f72060c02500a1021604289730182447c0429117223200d488d85f712be400c5628a3b213d03060429117223200d488d895f0592400c41184c921fe17e411680c122390216012910680df104c18687d8804b01bc0428219004902160378085006a46b408291a9135e089c35991b1236a1c742fb90710196134c14390be820b01bc0428035235a041481089af019e46c2082c06f010a00d48d689af23620414838871d0dde05ec8da4105806a46b42aa86c30209021603791ab09c604b409f8145235a26848a781ad204201c431083b705a202142f491b5026a44520d6c145235a26840e1914e828b138c0a281ad204105160a281c3818608d209fc12d2356138c03786b3017e4084038813f235a021488a86d51342453a09fc4e3027d04b68d584e3235204b443b8fc4825b46a48d5806f039646b40e191af025a254c8d8412da35204b44f19020825b260c3d1833d0d621ca435e8297188a0b3c23c89ab05e226141df8115052a22f401084a70259072e8d5806f03d646bc0e1cbad0902131c26487b52042108c83841b7878a12dc5d641ad80e204fe1db81e080d70b6c03540ad8e623672037c21b009e46cc0568035235a01bc88a8325236a24144c986f900e2453c066c093204101be10d804f236602b401e8035235a3f1409f91b5085224f4482880110e6249c3e788b5122e41c485f81ad23620c840bf8559019a17a4091806f229d06b63088067035a11da0bdc093229d04fe018817b235200d48d685f7127a250c09f892724aa0e2c2f782ab0afa0abc6178a99235d064e16d876282f700d48d68457217d02b610d804f235602b488a821b009e10348d940ad8436013c8d584e30436013c8d990bf02f602b48d6858b1876298c8a782ed20e105ee10d804f236646d425791ad0856043c0c9817b2351067e04a87e082f712bc8d684e3120a24f413b88b502f60b6c44f91b08327138c4f18877204219dc7e240ad89c6086c08780ad00ee0e8204ac72d0ada043c2a2888d0b3a064c266809483271f6c24f86df08d61fd4384407b821a01ea0bdd2a31a6e2b2a0bad03720661de47c1412d86fe192208dc6bd02f502ce1df898480f700a40f8807b108a02cc30740f58fee1bfc3d7837d019103c604380db8012014205acb4d0b5e02d42d489a503e236ba05dd07d20f60a0c83c407f834a036a004c95f0176002401a807f12e603047f890d1219a05d486c40478592031c35c819305520b940d280470782070c42f870b02361bac3ac40ef805a10ca05dc0ef017603c2063c6b9064e0a3c11b40bb885201fc35f88db006a06c426c895f018e02ec817812d23ad031e03f80c70592257c35c903323d2479c03887fd05560aa41c582db0006258c4cc871b0f8a1c8453040f192be03c403880ef006a17cc00e820281e3257c07880ef006a17cc00e903523c6082c8e840f181de00f403f823f036e03c400c836f0a0a0b5c4a2819e81e303bc01e803500fe1ae416485f3003a0aa407a82db03963e0c7e98fcf01e23f6a0dbc0ef00fe0b244d782a905b603bc01e81cb1f5e22647ec419f8652354c18987d882c70fa416940ef801227dc03f40c78d721ca435e82970be502de5c88291016100264b9800900fe40c48e680b70182478205bc4c900e2103c8ec807f0e5a132403886d10dda04448ae4099821e) (ReplayFast.packedGroup 6 0xcc03991ad235246bc7e288070a96155403391b0813b00cc04e80f10119027606f803300e646a48d7809d019902b68d680eb235100ce056869b0d6a00ca056c87f00b5025635a82d7003214141b7809514be1eec13c80ad065e101c5cd81bc815b141413c801905ae297c08b40a78222041c081405b809a10ac02d40958f0e01cc04a804d009e04446d0860d1b0205cc2cd812d0af61c3c31c80a6812b1e1c35a801906de1c443dd814e811b025404691be812b01cc8db8093204a082c861407383a6109c359897300b6025403991ab007a3f1405691af09260bec810815f127902b648288b510ea2a6204ac973019501ce4b9811f0145016e2d9804e8003000402d805d1595016e000872d0ada016c04a86570a8e0176012820500a1016e02e805b0f7215b42eb859d01c612140278072812b1cb402e8095015a133409340ad806a1a144c8899c812b000402e856d006a25c4027803a800308fc000805d006a03ec04a86c8800308fc02e856d006a02b462780bb047e01cc004805b05be000205dc00900a2448c7e891df067e22c2056c05d0e5a00d421386c90fc101ce02e872d0ada00d4088888d0a8a195c2e080d70d9203ea02ec05b0e5a1adc2b6803500e6044405681bb0c1208442a281790bd215f42cd8051024e07ac07d84cd0ef600943ed80e90eb611ec02e87df06360abc248845d020a087c45688af24124ac412182db055a0e2c3e3407383d61adc02d87b90e5a15b407d8073159633a410288030176228c3ae89b50e1502ee3fb88fa80e7016c3dc82f30e5a1adc2b685a70ef61d543fa8615024e1334673406d96ea432202dc06d00b605e402b405b80da1cb42b68213006a001c4ca8d0300e6015c28b86b7120e2e7425889d500b61b1438381430ea901ce2b68995022224b4342818480db01cc496803523821cb42b6806d000e006c4468545205a17a42be807111cd01b6039892d006a470416c811122b201dc03640738012032c01a91e10ada02f427180bb08f60cb44ca85e9042201cc3108f8481770024109845b1392240c03b80bb02a6000205ec0090d6e15b410980bd01a6006c6bd8d0325f6232c263847b0c3215f44c085e900ee2e4206bc6b709461eb43e0875501ea1d6a069c0bb120902f601b80090e5a1adc2b680bd0afa034a05ec72d0d6e15b401a81af1596260467481110c5e145c0c840bb8176036c05e81cb1f0902f606b80bd1076099c122872d084e47cc19f819f2259035e45a883b001247bc338919281a73f6c8f786db232502f63a680bb10a243642b68b4d1fb644b41a191ee8177084408889b900ee459a059c4e3178a2e1c23d89130b860af2058c4c912be409a057c15d0f7a2e0a050d121239e14dc8eb408f8aaa02c2037c07714890186030867680cb019446e902a80cb257c012918280c70184416401380260044030c69f0e46003421581df085200ee0128021814645fa006c03b011e003407880f30d4a1a8c009802101660d2c0b3819900c61c043c5402181e649341ef82f6801b00ec079808f0856077c010816702d2019400681f103510036215800d001e10a406b87b10cbe16e2010c0f30856077c006800f00420ff4031884d02aa0184032c1f706ad018e00681fb08c2035a01dc03b127a1f3c841842b084e10a405d904280c30034007816706ee055201dc03b059e26aa01dc08f00260284030803b00ca018c408406581420aa4157831b04ae0142031c34b02ce066440d403b81420aa4030808f0026018c032803b0b6a168c100806f02ce0b2c08a406f8856077c006800f084e10a43458b5306960a6201dc00d001e1a94351803b03fa054433e86690f1100ee078842b03061a8c01d80510d4a059c0b48365022a4b2c3c4878f07920ef42128337034605f2032c063055e0184078808f0856077c006800f084e1a9421486a30026019408a829907920ef40d0892b034e183c34287b70d1604ec2c3878e80cb109c047800d0d4a10a435180130696059c0cc878f0b461a2c131814d00a1018e030808f001a109c35284290d46004c16581150696059c0cc878f0b4604d434540618832075c03080fd0832104c050800d0026018c0378293015e0192031c00d0d4a1a7c00980630f4a0c42037c01301fa0294047800d001e109c21484a900ca098c037820903e616d43d88337103d018607e841301e21a7c0098061061a0c5406980a480c3004c05080fd001a0194047806102d20b04057c42708520c64052872509510286078808f001a109c214869f002602bc20980fd060a0c1c185806100ca02940508169095218f41ed8b0c815f02bc16d80f100a210ac3518115017a0b2c5cb803b03060eec0b187170419058e078842b0bc504d620c842b084e1a9434f837d03a21d5c31b87f0815f023c35186a5002606641a5878f0b4603c40078167026a0fcc16d869f02c60694318862d015d058e047816705b600340098747011e059c16d800f0d4a1a7c00980ff024e071c0d382a3015218d431d80af91460cc438b8388811f10ac0ef808f081210640b1816d015d068e4a58392833300342138429070a0e1c3d587a90d1505b621586a508521a8c0b682030f1e0fcc2dd87490bb505b61c283870041058e21581df085216fc1ad819902c6066421591250852448c0b68087221106660d19111010e06620d1c4290346)))) (q (q (ReplayFast.packedGroup 6 0x8c00783ff0676042c03080bc8047005400780030812104415b83a503720cea00ac00f00060514204827b003a02ac00a833b005623a41758ad9068e0364187867f0a2a078a00ec0030822003c1ff879d037e027c19d400f8362000c16488e9001e1a6c3918136801f000c16488e9001e075434f816f026d003e0848003810a264c038807520e225cc0078003007617cc00c9023036e011c814400f8076003c036800f000600ec00e809d237100860388038803b00ec007800309c602c414581ef1f8d003e0018453004a0084032800f02ee008c001895f0062402400e82c322a100760018427003a27b406790fe806317e44d680028047000c03b806f094a254c8a880a713da43fa007c8dd004a003c01183230062408a011c065001e15640128051058e208c2a88022801f0094032800f21823fbc0fc90b8806325cc01980492031003e02588230ffe008a001c0c12356000c01d821b001e00c48624003800646aa018c21b0062003c001c01d009a41c403a8002806300ec018902700e2016c00e804d20e2000e00189190e72131c0f2405b807600c48138071235202c402d80d500062ecc47b80650f22011c8e1405ba35200ec018902700e227c48384031807610a4163801901aa01340089071006201d4413911b109221bc0f6826b098e016a01dc03b006a46aa025c2cf0592406201dc0350076012c4b991a880ab01c4062404b8856012c398893d04da01543e79070809710ac05d804b00aa030c838405589c6015443b8fcb1f0203345d885951f5902ee21584e30176030c1e2907100aa03947e44007800e09fa009c0070025035600381da81a7001c11940b7800e02da067c0072449033600381dc8197001c0b840c7800e273a062c0070301030e00380e6817f001c44540bd800e4dca04bc007012d02ee00382b48173001c13840b3800e063a057c007075502b600385528153001c49f40a7800e210a052c0071429028e00388548127001c1394063800e018a047c007243d01f6003854480e7001c2a44011800e0042036c02501f1018601588e904520b1420281148097001c4bb4023800e012c8de806d006a4704011911f11ba40b4030907100ea13944159213018a07848e54023809646f4039806d006a4704011807d13c640b203ec00700e601b4215840080e701b401a91c11f9a0a2402591bc80db012c8e390cb064646f2030c00700c60a247e6405f806a226a02ec7290235015e0e78056801b00240064059800e0182027c04f027901360038a708097012c46e902c80970f9c0a5400fa352003c0bd8051000e00b421485ff266a012c003802d085217fc8108035099201c415582a907160b940268059104604fc02e90a9030e050202ec4c90aae17144039157011e031c0324059800e132401684290bfe00d48658557100e023c8e4804700c9013621485f7017208b448a806524da219c153889700d9003e02882c9001d012e7c0820b1f35003e838800f00ea000c4948919009a012c41186d31fde2a0c816404d8bf21dbc4798fee80971b4c804400f80a2006415482ab13ee26ac0d68d7f05e1002e03e83b4800f0134291800701d608148c380a3015a002c8e68241007a0162005c93d00be01342c680eb000e08148c38523014602b40438a6923ad001e049804d00be002c02580070606028c02e8205001e46ac8c48fd104ce433c098815d23be22744c191dc80bb002c025800706060814051804d189e152c04991ab2312021c2a891e0809701740258073007a476a039c05d009a03ac03991d08097017402680eb23a2017c0258007014a017402680a3235e434c102918d00a6017c7ea815d113a47ac09889af23d902960ac91da80bb019c02e409380be04ac02640738256017a034c2411fa1014e13383c6809b0174004805100ba00240298093009a46b4004918a809b024c8d6821b014a01a4049800b23b243440268073135e0cc42bb91e5090e0c84053841f0dae0a6c2838fd2814f017c3be803d1fa50296034809300be012c8ec91ad23ce002419f918b0482252c7e991e30c9a127435f857d06cd01a602f812502260814052918b21a2017c039808723d201a48f3800f0016001c10b84e323c6234c7e980a705b60b84156907d033a035407981fe814f1af4025822a814b024c8d6409d87ce409c03880b2811b0e4c3134073a39e013610d804d235a01cc37a91e280e7086c02691ad0656476402f81250226012c0038073032e27d2042c02522f9017e0a3805f010a0024086847680bf017c042810f01250216042912101d6280c03b820500ae174c88a4085813a023404280a3840a015a046c00900a2021c04e804b000e01cc802912d011a01c44844073809602fc0398234813b081405180250096001c0c6819700ea40140399052812b21048294073818601ca049c205009902368928035224501ce04884d7188a0b3c5b289c280cf1bd406d405b8032029405480dd035610e4057811d04c60f6456d40338066027429180670d5201cc04686c100b602542e3820f129e119404980a70176250c91784c902e902ee8ea902f00e204ca053c08f23aa40bc2c580711199024e81b8fd70392474a046c0f101260652019c0f1006603340788073006646a4033808d0e860194067809d90fe019c354805b01e201cc05391ac80cf03c404e803d006a) (q (ReplayFast.packedGroup 6 0x14c046402582022374000802b0e62000c0168783005e09a4069802520f100be016842b002a032a015c99300e201d4015802f081a475481c908309c6018c43b8fd8805f264c0388075005a000c01a842b23be41ec19f88b1017100ae0018009132601c403a802d006a10ac000800700560cfc017825520f6270405c402f881a00ae8f890392106062c03182671fb100968668125001208fc01a842b205e02bc031815d079a12b414d80c71601008e216800c80430004006401f802a3f42006c01f000e003419191cd005a0034003801f0646000c04385230012475c05089a109c61c742fb847720f21884923902f0afa018c017400d803e001c0168021001a476401180330856000c5c089050026482445a86730171008e2158003010e478400391df1702241490488b50ce6004c05c8089057241ea009c4c900e2220c05b91dc801b00b40108003010e001c271821711a62d3c4028c4d001a10ac01280230026032c8f7815b23d90096003802d0042138c0018217100a003421588d3003e00cc0f580b2801b000c469808723c63f4c8198039001a018c8f289830055008e2718003010e20140128fd3004600aa012c003176215f440088c1169e244c2718737001210ac39680c5018601cc03e80770bd218b42b38477097a18242638127004a00ec81d865b009e0594802403b81ee24ea012cfeb1f1e03fc49d40138006138c46988050072004c0129080807324f4951845b08f6241445a83210abe19b42c8824b055e1e5413182a900d60322009c0131fad00ce019907b042e07ac83f4033800600cc0f5836323b500ce03a8731018900c681a912700b23f52010c01f005a001c8e691cf00421cc401880c320f100c639891cd0062015481740318856000c043807900c602bc05a82670eee44840c5884f06e2474c4c183cc8043007c8e684e3000600b404391d7001247541c19121169e2ec413b89130afa0b84070802120f100be01481f101060d74049868d0cfa05ac279807e803f00f401a802d0006007c5c08905241222d43398fd2803f001c016801f0006021c19190790e3a475a00fc003001200f4026801f005a11e416d802f00062f9c7e7402f800e00f400180870aae09042a88fda805b036c001402ba3d2479c0ab907c8047018c819401380c640da003c01d21a2001c00780030012014400980230bee2d3c400891324da1f2c01590cd21a6410c35f849301dd00ae001800f000e00240288013004600b400a802a805b12bc01790e08057436c87387e51f41008e0098003010e43dc87d90e301021fac87640138006021c01190f721f61fac87686bf002a3ea401380130cd63ffa011c003170248244a19255169e244c2fb87cb158a008c8268ffd00c619cc7d3402380062d3c48985f7158a200493692b1095e2dd41c58023188a3fd47fc8a411ef9008e001826703262192003c007001e008c015802d005f17dc27182d1128e2e0403889132426154425e845b0a96131c23d844b0f82006c7fc402d800e00ac2fb802309c600744a38b811762244c90985850afe154425e845b085e140c3118e8f1d1600bc2b1402b803a000c00480510046003c87786bd0006250c5c09255241200ac86e86ad0f36412405686731f4500ae5c0921309c622144f18fa31fee018c0809048804700748688003001201440118007170248244a389131286495400e800f0bee1f2c869802d005e1f94015402d803a00b4017c737038212e4866402d800600240288007100249b452086bd170248244a19255092610cc01686731f0d008e011801d21ca26bc8784023801e008c87389af21e9008e00385f70006251c48987cb170248244a192550012014404380230fca00bc8748fa104ce31444588243055e0cdc16d805d054900be35e880124da124c3a68433005a4202011c0070bee000c4a389130f962004936894324aa0024028802321b6411486f8a41005a3e7c4b6805e8047001c2fb8003128e244c3e58b812412250c92a800900a22b1401190471fea018c015c6731f41008e00385f70006251c48987cb003a200493685f70aa214b42be800900a2021c2439043005a1bca003c01d001e000c0048051010e43dc879800721da02048718953025e43e2003c00300120144043800f21ee1af400e90f308a6008c87186ad045627b4080814705b642948278477173e24c401480ad000e314a011c4e30006021c4c9807500e2413c7ff806310ee3ea200ec01d006a433a00ec01d00464332012c4e317020b84061802f0d420342011c0191f3a278c7f880630202410a010c04f08ed0076001800900a2007400b80151f39007600e842b0046009401b808f089e131c4a389130e7227440108fe2804b007401180030012014400186ad000200d40438947189a0094083802b1f4e3e847d4815b1f0d00ae5c092091286495413387190e9d009621580cf170248244a192550006021c01286731f5100963568b8124122004460894324aa00d400181070ce63e9c7d081651f2d008e001800f001201444a18b8124aa482401180ad0ce63e92011c00f127a3fe4021904a803b0004001800900a2021c02440198006002402880158482000a007c0670007264c060800307fe003c00a80230f3a06fc00e805706760b1c00c808b07d9008e007800300460b1c00c80ab053e02f40f440238006) (ReplayFast.packedGroup 5 0xc007915f004641f401280170daa004489280270312004a012c0010006002400e918a804700040018009231602b400ec0151fa5003e00787eb0025003e001802d001a002423b8003127a249c01e8087084e1f3c011800f1f1e17bc389804d0afa3ebc00d801c8047000c4a392b1127a249c48288b5170248240438267116226e45ee8c51135201c416d82af054a0e2c0119085225a029c81d40238bde17dc468400b8ba6241445a893d124e21cc190866d049605fc2ac89cb194609942f58591024615fc3cf93430015008600784591f1d007e00080ad014e06cc343867f0c1e04e200ec001010624bc0e640138026007c0168003003a021c8f087e500d1007e001802d0026001c00e80871e4a3ca48f091db0bee09a438e89051756189c83d88511076046418e831f015a3f4445888151372011402083d705ba01c424480ec803b00048ec4013800247648e68323000d003e0048fc1010e3f6a000c1010002007c010908080030074012872d0002000c009800f005a138c011912111a601547d780632009008e012872d0026008c02a8029000600240a3847703e21cb40008013085602bc01b802a8047000c004814708ee004c27180250e5a003c0168087042e234c02a80310132008a015c7e3017d008e0018009004500960018009028e11dc00f800f225200340018013005a021c00480ad016a008e3f1804e803f000c004816100460094398802d0026003c0018087128600540619255001a007c05480b51f1d009601680030026003c004800d1702250c9099255003e02a400a80251a6e013a012c0871286495449e92411702484c7ce8def1fb637cc7ec8f8f0496026c5318959007e09a432185ed0b06140c246401fa142092c1348267224e3ebc3568017015a0252009c00f000600b401a80132246476c13490cf03164774000872d0049004e007802d006a448c015872d005e473400f90310026433a017c003010e24f4024826d206100968e680a5004900ae0f5803523be000c016808723c2003c8918009005617f423b80151fa21b54006402b9002219c001802d010e00d48f0800f22462dd41c58c45206200540528fd101524732012d031003f016400f400f804a000c004894324aa003c015802d006a00bc110826923b61e0c12a402f8006009401682af043a105c43240258006250c92a800f005600b401a822304d207ac8ed400f80561cc401680c3001e009405281eb005d00960158731018600b4215802520f203140388015015d00964c98071001e24f4920802b0e62030c21584e3176215f405185e9097a131c0128037089e032a012c003001e0094015802d03d6))) (q (ReplayFast.packedGroup 3 0x1a008c0050026000c0168993010e27b4038912d200a15442a58090801f0014009800f011204a44c9807520a5003e36a8003000a004c00c8020800f07c400f819b10ba025a002c001005a001401e801c800b00f40168007000a003c4d78008801f0404001876b03cd0016003800300121b0c01680870d5a02043a685f7000600f40028075208642040a48f8e800f2374004802d000600f4026801b000e021c7c1903b04ce17dc09089af206d0026006800f0022459400b80090026013400d828c8013000400180ad0012464404391f3084e114c0e1807b0a6e44aa00bc00f0202420a008c00123ce003e000800d084e) (q (ReplayFast.packedGroup 1 0xb400180151fa602b4080907c800700140098003084e00b40438009000e42ac8b386f5001645844c19162800f00040028003005a021c0078011014e) (ReplayFast.packedGroup 0 0xa3800d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42263 : (runProg 6 (evenMask 217) (s42263,get4 s42263 0) p42263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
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
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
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
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h37 h50 h51 h55 h57 h69 h74 h85 h89 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u37 Z2693 37) 49) 55)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s42263 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3234,Z6918,(R u1 Z13 1)⟩,⟨Z774,Z4205,Z7852,Z774⟩,⟨(R u32 Z1636 32),Z5312,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2327,Z6004,Z2327,Z2327⟩⟩,⟨⟨Z262,Z3430,(R (R Z7125 u25 25) u89 89),Z262⟩,⟨Z1021,Z4717,Z1021,Z1021⟩,⟨Z1821,Z5520,Z1821,Z1821⟩,⟨(R u112 Z2475 112),(R Z6180 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z398,Z3649,(R (R Z7296 u25 25) u89 89),Z398⟩,⟨(R u32 Z1219 32),Z4942,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2039 48),Z5684,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 Z2775 118),Z6394,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z628,Z3858,Z7494,Z628⟩,⟨(R u96 Z1452 96),Z5143,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2193,Z5823,Z2193,Z2193⟩,⟨Z3041,Z6718,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u112 (R u96 Z3306 96) 112),(R (R Z6960 u25 25) u89 89),(R u65 Z115 65)⟩,⟨(R (R Z906 u2 2) u50 50),Z4297,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1656 96),Z5351,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2352 48),Z6044,(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨(R Z294 u69 69),Z3460,(R (R (R Z7177 u25 25) u74 74) u89 89),(R Z294 u69 69)⟩,⟨Z1041,Z4775,Z1041,Z1041⟩,⟨Z1857,Z5564,Z1857,Z1857⟩,⟨(R u113 Z2512 113),(R Z6232 u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3699,(R (R Z7343 u25 25) u89 89),(R (R Z483 u2 2) u9 9)⟩,⟨Z1327,Z4999,Z1327,Z1327⟩,⟨(R u112 Z2076 112),Z5706,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2840,(R (R Z6494 u25 25) u89 89),Z2840,Z2840⟩⟩,⟨⟨(R Z665 u69 69),Z3876,Z7551,(R Z665 u69 69)⟩,⟨Z1508,Z5196,Z1508,Z1508⟩,⟨Z2224,Z5849,Z2224,Z2224⟩,⟨Z3078,(R Z6755 u74 74),Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3335,(R Z7039 u74 74),(R (R Z162 u2 2) u3 3)⟩,⟨Z941,Z4489,Z941,Z941⟩,⟨Z1752,Z5378,Z1752,Z1752⟩,⟨Z2401,Z6096,Z2401,Z2401⟩⟩,⟨⟨Z331,Z3506,(R Z7217 u74 74),Z331⟩,⟨(R u85 Z1124 85),Z4844,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R u37 (R Z1894 u33 33) 37) u53 53),Z5597,(R (R u37 (R Z1894 u33 33) 37) u53 53),(R (R u37 (R Z1894 u33 33) 37) u53 53)⟩,⟨(R u113 Z2605 113),Z6288,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z548,Z3764,Z7401,Z548⟩,⟨(R Z1381 u25 25),Z5046,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2130,Z5743,Z2130,Z2130⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6530 u25 25) u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z695,Z4009,Z7604,Z695⟩,⟨(R u96 Z1549 96),Z5237,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2240,Z5869,Z2240,Z2240⟩,⟨Z3121,(R (R Z6795 u25 25) u89 89),Z3121,Z3121⟩⟩⟩,⟨⟨⟨Z188,Z3388,Z7079,Z188⟩,⟨(R Z988 u81 81),Z4629,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1796,Z5410,Z1796,Z1796⟩,⟨(R u112 Z2433 112),Z6130,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z356,Z3615,(R Z7255 u74 74),Z356⟩,⟨(R u55 Z1167 55),Z4905,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u55 (R u37 Z1980 37) 55),Z5649,(R u55 (R u37 Z1980 37) 55),(R u55 (R u37 Z1980 37) 55)⟩,⟨Z2664,Z6342,Z2664,Z2664⟩⟩,⟨⟨Z588,Z3824,(R (R Z7438 u25 25) u89 89),Z588⟩,⟨Z1413,Z5075,Z1413,Z1413⟩,⟨Z2159,Z5775,Z2159,Z2159⟩,⟨Z2999,Z6600,Z2999,Z2999⟩⟩,⟨⟨Z740,Z4097,(R (R Z7704 u25 25) u89 89),Z740⟩,⟨(R u96 Z1599 96),Z5286,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2281 112),Z5966,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3165,Z6867,Z3165,Z3165⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3256,Z6933,(R u65 Z23 65)⟩,⟨(R u48 (R u32 Z793 32) 48),Z4233,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1644 96),Z5330,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2334,Z6020,Z2334,Z2334⟩⟩,⟨⟨(R Z269 u2 2),Z3437,Z7138,(R Z269 u2 2)⟩,⟨Z1025,Z4735,Z1025,Z1025⟩,⟨Z1837,Z5529,Z1837,Z1837⟩,⟨(R u112 Z2479 112),(R (R (R Z6192 u25 25) u74 74) u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z404,Z3656,(R (R Z7309 u25 25) u89 89),Z404⟩,⟨(R u96 Z1235 96),Z4956,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2047 48),Z5693,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u118 (R Z2781 u117 117) 118),(R (R Z6406 u25 25) u89 89),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨Z638,Z3862,(R (R Z7513 u25 25) u89 89),Z638⟩,⟨Z1463,Z5175,Z1463,Z1463⟩,⟨Z2202,Z5827,Z2202,Z2202⟩,⟨Z3046,Z6733,Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3318,Z6965,(R u65 Z125 65)⟩,⟨Z921,Z4345,Z921,Z921⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5360,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2363 48),Z6052,(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨(R Z298 u69 69),Z3467,(R Z7189 u74 74),(R Z298 u69 69)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4787,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1865,Z5577,Z1865,Z1865⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6242,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z519,Z3706,(R (R Z7350 u25 25) u89 89),Z519⟩,⟨Z1351,Z5012,Z1351,Z1351⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5714,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2921 113),(R (R Z6499 u25 25) u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z670 u69 69),Z3880,(R (R Z7578 u25 25) u89 89),(R Z670 u69 69)⟩,⟨(R u32 Z1520 32),Z5203,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2228,Z5855,Z2228,Z2228⟩,⟨Z3087,(R Z6763 u74 74),Z3087,Z3087⟩⟩⟩,⟨⟨⟨Z174,Z3351,(R Z7046 u74 74),Z174⟩,⟨Z967,Z4509,Z967,Z967⟩,⟨Z1759,Z5388,Z1759,Z1759⟩,⟨(R u48 Z2405 48),(R Z6104 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z335,Z3528,(R Z7225 u74 74),Z335⟩,⟨(R u118 (R u85 Z1128 85) 118),Z4861,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R u37 Z1931 37),Z5614,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R Z2626 u119 119),Z6300,(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨Z556,Z3771,Z7408,Z556⟩,⟨Z1395,Z5052,Z1395,Z1395⟩,⟨Z2135,Z5747,Z2135,Z2135⟩,⟨Z2982,Z6546,Z2982,Z2982⟩⟩,⟨⟨Z707,Z4037,Z7622,Z707⟩,⟨(R u96 Z1559 96),Z5247,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2249 48),Z5879,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3131 u53 53) u57 57),Z6812,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z192,Z3395,Z7086,Z192⟩,⟨Z993,Z4644,Z993,Z993⟩,⟨Z1800,Z5415,Z1800,Z1800⟩,⟨(R u112 Z2437 112),Z6142,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z374,Z3619,(R Z7262 u74 74),Z374⟩,⟨(R u85 Z1185 85),Z4915,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u55 (R u37 Z1993 37) 55),Z5657,(R u55 (R u37 Z1993 37) 55),(R u55 (R u37 Z1993 37) 55)⟩,⟨Z2671,Z6352,Z2671,Z2671⟩⟩,⟨⟨Z600,Z3829,Z7446,Z600⟩,⟨(R u32 Z1424 32),Z5087,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2167,Z5781,Z2167,Z2167⟩,⟨Z3018,Z6648,Z3018,Z3018⟩⟩,⟨⟨Z746,Z4129,(R (R Z7717 u25 25) u89 89),Z746⟩,⟨(R u96 Z1603 96),Z5291,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2295,Z5976,Z2295,Z2295⟩,⟨(R Z3182 u54 54),Z6888,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z3261 u119 119),Z6939,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4245,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1648 96),Z5337,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2343 u101 101),Z6028,(R Z2343 u101 101),(R Z2343 u101 101)⟩⟩,⟨⟨Z285,Z3446,Z7152,Z285⟩,⟨Z1031,Z4746,Z1031,Z1031⟩,⟨Z1846,Z5547,Z1846,Z1846⟩,⟨(R u112 Z2483 112),(R Z6196 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u65 Z450 65),Z3663,Z7318,(R u65 Z450 65)⟩,⟨(R u96 Z1242 96),Z4981,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2061 112),Z5697,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z6414,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨Z645,Z3868,(R (R Z7520 u25 25) u89 89),Z645⟩,⟨(R (R Z1488 u21 21) u25 25),Z5184,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨Z2206,Z5831,Z2206,Z2206⟩,⟨Z3050,Z6739,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3322,(R (R Z6983 u25 25) u89 89),(R u65 Z129 65)⟩,⟨Z926,Z4397,Z926,Z926⟩,⟨(R (R Z1733 u33 33) u50 50),Z5368,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2377 112),Z6064,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z308,Z3493,(R Z7196 u74 74),Z308⟩,⟨Z1107,Z4812,Z1107,Z1107⟩,⟨Z1869,Z5581,Z1869,Z1869⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6254,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3733,Z7360,(R (R Z536 u3 3) u9 9)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5019,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2112,Z5727,Z2112,Z2112⟩,⟨(R u113 Z2933 113),(R (R Z6507 u25 25) u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z678,Z3906,(R (R Z7585 u25 25) u89 89),Z678⟩,⟨(R u32 Z1531 32),Z5217,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2232,Z5861,Z2232,Z2232⟩,⟨Z3099,Z6772,Z3099,Z3099⟩⟩⟩,⟨⟨⟨Z180,Z3359,Z7054,Z180⟩,⟨Z972,Z4536,Z972,Z972⟩,⟨Z1763,Z5395,Z1763,Z1763⟩,⟨(R u48 Z2409 48),Z6112,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z345,Z3564,(R (R (R Z7241 u25 25) u74 74) u89 89),Z345⟩,⟨(R u118 Z1134 118),Z4866,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 Z1966 118),Z5628,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2647,(R (R Z6308 u25 25) u89 89),Z2647,Z2647⟩⟩,⟨⟨Z560,Z3794,Z7413,Z560⟩,⟨Z1405,Z5058,Z1405,Z1405⟩,⟨Z2141,Z5751,Z2141,Z2141⟩,⟨Z2991,Z6562,Z2991,Z2991⟩⟩,⟨⟨Z721,Z4057,(R (R Z7691 u25 25) u89 89),Z721⟩,⟨(R u32 Z1574 32),Z5254,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2260 48),Z5926,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3141,(R (R Z6830 u25 25) u89 89),Z3141,Z3141⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3417,(R (R Z7096 u25 25) u89 89),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1008,Z4681,Z1008,Z1008⟩,⟨Z1812,Z5459,Z1812,Z1812⟩,⟨(R u48 Z2461 48),Z6160,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z379,Z3635,(R Z7275 u74 74),Z379⟩,⟨(R Z1199 u119 119),Z4927,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2021,Z5666,Z2021,Z2021⟩,⟨Z2675,(R (R Z6360 u25 25) u89 89),Z2675,Z2675⟩⟩,⟨⟨(R Z614 u74 74),Z3842,Z7454,(R Z614 u74 74)⟩,⟨(R u32 Z1431 32),Z5119,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2183,Z5786,Z2183,Z2183⟩,⟨(R (R Z3025 u51 51) u57 57),Z6668,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z761,Z4156,(R (R Z7730 u25 25) u89 89),Z761⟩,⟨(R u96 Z1607 96),Z5302,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2307,(R (R Z5986 u25 25) u89 89),Z2307,Z2307⟩,⟨(R u118 Z3192 118),(R (R (R Z6906 u25 25) u74 74) u89 89),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R u48 (R u32 Z3280 32) 48),Z6946,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4281,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1652 96),Z5343,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2347 u101 101),(R Z6036 u74 74),(R Z2347 u101 101),(R Z2347 u101 101)⟩⟩,⟨⟨Z290,Z3452,Z7170,Z290⟩,⟨Z1037,Z4767,Z1037,Z1037⟩,⟨Z1852,Z5560,Z1852,Z1852⟩,⟨(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R Z6208 u74 74),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u53 53) u57 57)⟩⟩,⟨⟨Z475,Z3670,Z7323,Z475⟩,⟨Z1250,Z4992,Z1250,Z1250⟩,⟨(R u112 Z2070 112),Z5701,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u55 Z2807 55),Z6428,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z651,Z3872,Z7532,Z651⟩,⟨(R u85 Z1501 85),Z5189,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2217,Z5836,Z2217,Z2217⟩,⟨Z3073,(R Z6749 u74 74),Z3073,Z3073⟩⟩⟩,⟨⟨⟨Z158,Z3327,(R (R Z6990 u25 25) u89 89),Z158⟩,⟨(R Z932 u81 81),Z4452,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5372,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2387 112),Z6078,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z320,Z3500,(R Z7202 u74 74),Z320⟩,⟨(R (R Z1119 u21 21) u54 54),Z4828,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u37 Z1880 37),Z5585,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u113 Z2557 113),Z6270,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z542,Z3760,Z7396,Z542⟩,⟨Z1369,Z5042,Z1369,Z1369⟩,⟨Z2119,Z5733,Z2119,Z2119⟩,⟨Z2958,(R (R Z6522 u25 25) u89 89),Z2958,Z2958⟩⟩,⟨⟨Z690,Z3981,Z7590,Z690⟩,⟨(R u32 Z1535 32),Z5227,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2236,Z5865,Z2236,Z2236⟩,⟨Z3105,Z6784,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z184,Z3382,Z7068,Z184⟩,⟨(R Z983 u81 81),Z4585,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5404,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2429 112),Z6120,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R Z349 u69 69),Z3591,(R (R (R Z7247 u25 25) u74 74) u89 89),(R Z349 u69 69)⟩,⟨(R u118 Z1141 118),Z4882,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u118 Z1970 118),Z5640,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6324,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z564,Z3820,Z7422,Z564⟩,⟨(R Z1409 u89 89),Z5064,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2146,Z5765,Z2146,Z2146⟩,⟨Z2995,Z6578,Z2995,Z2995⟩⟩,⟨⟨Z736,Z4081,(R (R Z7698 u25 25) u89 89),Z736⟩,⟨(R u32 Z1578 32),Z5269,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2274 112),Z5958,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3155 u117 117),(R (R Z6837 u25 25) u89 89),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩⟩,⟨⟨⟨Z247,Z3424,(R (R Z7118 u25 25) u89 89),Z247⟩,⟨Z1016,Z4692,Z1016,Z1016⟩,⟨Z1817,Z5505,Z1817,Z1817⟩,⟨(R u48 Z2471 48),(R Z6170 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z385,Z3642,(R Z7291 u74 74),Z385⟩,⟨(R u32 Z1212 32),Z4932,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2027 u101 101) u119 119),Z5671,(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨Z2679,Z6378,Z2679,Z2679⟩⟩,⟨⟨Z620,Z3852,Z7487,Z620⟩,⟨(R u96 Z1445 96),Z5128,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2187 u74 74),Z5801,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3032,Z6710,Z3032,Z3032⟩⟩,⟨⟨Z767,Z4173,Z7753,Z767⟩,⟨(R u32 Z1628 32),Z5306,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u37 Z2313 37),Z5992,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3207,(R Z6911 u74 74),Z3207,Z3207⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3249,Z6919,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z775,Z4217,Z775,Z775⟩,⟨(R u32 Z1638 32),Z5317,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2328,Z6006,Z2328,Z2328⟩⟩,⟨⟨Z263,Z3433,(R (R Z7126 u25 25) u89 89),Z263⟩,⟨Z1022,Z4720,Z1022,Z1022⟩,⟨Z1822,Z5524,Z1822,Z1822⟩,⟨(R u112 Z2476 112),(R Z6182 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z400,Z3651,Z7301,Z400⟩,⟨(R u32 Z1221 32),Z4946,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2041 48),Z5685,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u118 Z2776 118),Z6396,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z632,Z3859,Z7498,Z632⟩,⟨(R u96 Z1456 96),Z5147,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2197,Z5824,Z2197,Z2197⟩,⟨Z3043,(R (R Z6720 u25 25) u89 89),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u112 (R u96 Z3309 96) 112),Z6961,(R u65 Z116 65)⟩,⟨(R (R Z907 u2 2) u50 50),Z4301,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u96 Z1657 96),Z5353,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2359 48),Z6046,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨(R Z295 u69 69),Z3462,(R Z7186 u74 74),(R Z295 u69 69)⟩,⟨(R u85 Z1070 85),Z4778,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1858,Z5565,Z1858,Z1858⟩,⟨(R u113 Z2513 113),Z6234,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3701,(R (R Z7344 u25 25) u89 89),(R (R Z484 u2 2) u9 9)⟩,⟨(R Z1330 u25 25),Z5001,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2083,Z5707,Z2083,Z2083⟩,⟨(R Z2866 u54 54),(R (R Z6496 u25 25) u89 89),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R Z666 u69 69),Z3877,Z7555,(R Z666 u69 69)⟩,⟨(R u85 Z1512 85),Z5198,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2225,Z5851,Z2225,Z2225⟩,⟨Z3080,(R Z6757 u74 74),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3337,(R (R (R Z7042 u25 25) u74 74) u89 89),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R Z959 u3 3) u51 51),Z4492,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1753,Z5379,Z1753,Z1753⟩,⟨(R u48 Z2402 48),Z6098,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z332,Z3510,(R Z7218 u74 74),Z332⟩,⟨(R u118 (R u85 Z1125 85) 118),Z4848,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R (R u37 (R Z1896 u33 33) 37) u53 53),Z5603,(R (R u37 (R Z1896 u33 33) 37) u53 53),(R (R u37 (R Z1896 u33 33) 37) u53 53)⟩,⟨(R u113 Z2615 113),Z6292,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z550,Z3765,Z7402,Z550⟩,⟨(R Z1384 u25 25),Z5047,(R Z1384 u25 25),(R Z1384 u25 25)⟩,⟨Z2131,Z5744,Z2131,Z2131⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6532 u25 25) u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z697,Z4017,Z7612,Z697⟩,⟨(R u96 Z1556 96),Z5240,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2241,Z5870,Z2241,Z2241⟩,⟨(R (R Z3126 u53 53) u57 57),Z6804,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z189,Z3392,Z7080,Z189⟩,⟨Z989,Z4632,Z989,Z989⟩,⟨Z1797,Z5411,Z1797,Z1797⟩,⟨(R u112 Z2434 112),Z6132,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z357,Z3616,(R Z7256 u74 74),Z357⟩,⟨(R u85 Z1175 85),Z4909,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u55 (R u37 Z1989 37) 55),Z5650,(R u55 (R u37 Z1989 37) 55),(R u55 (R u37 Z1989 37) 55)⟩,⟨Z2668,Z6344,Z2668,Z2668⟩⟩,⟨⟨Z590,Z3825,(R (R Z7441 u25 25) u89 89),Z590⟩,⟨(R u32 Z1414 32),Z5078,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2162,Z5776,Z2162,Z2162⟩,⟨Z3005,Z6632,Z3005,Z3005⟩⟩,⟨⟨Z741,Z4109,(R (R Z7712 u25 25) u89 89),Z741⟩,⟨(R u96 Z1600 96),Z5287,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2285 112),Z5968,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3177,(R Z6884 u74 74),Z3177,Z3177⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3258 u119 119),(R (R Z6935 u25 25) u89 89),(R u65 Z25 65)⟩,⟨(R u48 (R u32 Z796 32) 48),Z4236,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1645 96),Z5332,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2337,Z6022,Z2337,Z2337⟩⟩,⟨⟨(R Z270 u2 2),Z3439,Z7139,(R Z270 u2 2)⟩,⟨Z1027,Z4741,Z1027,Z1027⟩,⟨Z1843,Z5530,Z1843,Z1843⟩,⟨(R u112 Z2480 112),(R Z6193 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z405,Z3658,Z7311,Z405⟩,⟨(R u96 Z1236 96),Z4961,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2048 48),Z5694,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u118 (R Z2782 u117 117) 118),(R (R Z6408 u25 25) u89 89),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨(R Z639 u9 9),Z3863,(R (R Z7515 u25 25) u89 89),(R Z639 u9 9)⟩,⟨Z1466,Z5178,Z1466,Z1466⟩,⟨Z2203,Z5828,Z2203,Z2203⟩,⟨Z3047,Z6734,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3319,Z6968,(R u65 Z126 65)⟩,⟨Z922,Z4352,Z922,Z922⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5362,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2364 48),(R (R Z6058 u25 25) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z299,Z3488,(R (R (R Z7191 u25 25) u74 74) u89 89),Z299⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4789,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1866,Z5578,Z1866,Z1866⟩,⟨(R u113 Z2550 113),Z6244,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z522,Z3708,(R (R Z7351 u25 25) u89 89),Z522⟩,⟨(R (R Z1354 u74 74) u89 89),Z5014,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5715,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2924 113),(R (R Z6500 u25 25) u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z671,Z3881,(R (R Z7579 u25 25) u89 89),Z671⟩,⟨(R u32 Z1522 32),Z5207,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2229,Z5856,Z2229,Z2229⟩,⟨Z3088,Z6765,Z3088,Z3088⟩⟩⟩,⟨⟨⟨Z177,Z3352,(R Z7047 u74 74),Z177⟩,⟨Z968,Z4512,Z968,Z968⟩,⟨Z1760,Z5391,Z1760,Z1760⟩,⟨(R u48 Z2406 48),Z6106,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z336,Z3530,(R Z7226 u74 74),Z336⟩,⟨(R u85 Z1129 85),Z4862,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z1950 u54 54),Z5624,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2628,(R (R Z6305 u25 25) u89 89),Z2628,Z2628⟩⟩,⟨⟨Z557,Z3773,Z7409,Z557⟩,⟨Z1396,Z5053,Z1396,Z1396⟩,⟨Z2136,Z5748,Z2136,Z2136⟩,⟨Z2984,Z6548,Z2984,Z2984⟩⟩,⟨⟨(R Z718 u74 74),Z4045,Z7632,(R Z718 u74 74)⟩,⟨(R u96 Z1560 96),Z5248,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2254 48),(R Z5887 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3132,Z6816,Z3132,Z3132⟩⟩⟩,⟨⟨⟨Z193,Z3397,Z7088,Z193⟩,⟨Z999,Z4645,Z999,Z999⟩,⟨Z1808,Z5416,Z1808,Z1808⟩,⟨(R u48 Z2456 48),Z6146,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z375,Z3620,(R Z7263 u74 74),Z375⟩,⟨(R u85 Z1186 85),Z4916,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u55 Z1996 55),Z5658,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2672,(R (R Z6357 u25 25) u89 89),Z2672,Z2672⟩⟩,⟨⟨Z601,Z3830,Z7450,Z601⟩,⟨(R u32 Z1425 32),Z5101,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2168,Z5782,Z2168,Z2168⟩,⟨(R (R Z3020 u51 51) u57 57),Z6652,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z747,Z4141,(R (R Z7720 u25 25) u89 89),Z747⟩,⟨(R u96 Z1604 96),Z5293,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2301,Z5978,Z2301,Z2301⟩,⟨(R Z3184 u54 54),(R (R Z6890 u25 25) u89 89),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z3262 u119 119),Z6940,(R u65 Z62 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4249,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1649 96),Z5338,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2344,Z6030,Z2344,Z2344⟩⟩,⟨⟨Z287,Z3447,Z7155,Z287⟩,⟨Z1034,Z4751,Z1034,Z1034⟩,⟨Z1847,Z5548,Z1847,Z1847⟩,⟨(R u112 Z2484 112),(R Z6198 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3665,Z7319,(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1244 96),Z4984,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2064 112),Z5698,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u55 Z2795 55),Z6416,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨Z647,Z3869,(R (R Z7521 u25 25) u89 89),Z647⟩,⟨(R Z1490 u21 21),Z5185,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2208,Z5832,Z2208,Z2208⟩,⟨Z3051,Z6742,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3323,(R (R Z6985 u25 25) u89 89),(R u65 Z130 65)⟩,⟨Z927,Z4429,Z927,Z927⟩,⟨(R (R Z1734 u2 2) u33 33),Z5369,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2378 112),Z6068,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z309,Z3495,(R Z7199 u74 74),Z309⟩,⟨Z1112,Z4814,Z1112,Z1112⟩,⟨Z1870,Z5582,Z1870,Z1870⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6260,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3756,Z7363,(R (R Z538 u3 3) u9 9)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5030,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2113,Z5729,Z2113,Z2113⟩,⟨(R u113 Z2936 113),(R (R Z6508 u25 25) u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z679,Z3942,(R (R Z7586 u25 25) u89 89),Z679⟩,⟨(R u32 Z1532 32),Z5221,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2233,Z5862,Z2233,Z2233⟩,⟨Z3101,Z6777,Z3101,Z3101⟩⟩⟩,⟨⟨⟨Z181,Z3372,(R (R Z7057 u25 25) u89 89),Z181⟩,⟨Z979,Z4557,Z979,Z979⟩,⟨Z1765,Z5396,Z1765,Z1765⟩,⟨(R u48 Z2410 48),Z6114,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z346,Z3566,(R (R (R Z7242 u25 25) u74 74) u89 89),Z346⟩,⟨(R u118 Z1137 118),Z4867,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 Z1967 118),Z5631,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2648,Z6310,Z2648,Z2648⟩⟩,⟨⟨Z561,Z3799,Z7414,Z561⟩,⟨Z1406,Z5060,Z1406,Z1406⟩,⟨Z2143,Z5752,Z2143,Z2143⟩,⟨Z2992,Z6564,Z2992,Z2992⟩⟩,⟨⟨(R Z723 u74 74),Z4061,(R (R Z7694 u25 25) u89 89),(R Z723 u74 74)⟩,⟨(R u32 Z1575 32),Z5255,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2261 48),Z5943,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3147,(R (R Z6832 u25 25) u89 89),Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3418,Z7098,(R u1 Z205 1)⟩,⟨Z1010,Z4685,Z1010,Z1010⟩,⟨Z1813,Z5499,Z1813,Z1813⟩,⟨(R u48 Z2462 48),Z6164,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z380,Z3637,(R Z7277 u74 74),Z380⟩,⟨(R u32 Z1203 32),Z4929,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2024 u101 101) u119 119),Z5667,(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨Z2676,Z6362,Z2676,Z2676⟩⟩,⟨⟨Z616,Z3847,Z7458,Z616⟩,⟨(R u32 Z1432 32),Z5122,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2184 u74 74),Z5787,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3028,Z6672,Z3028,Z3028⟩⟩,⟨⟨Z763,Z4157,(R (R Z7732 u25 25) u89 89),Z763⟩,⟨(R u96 Z1608 96),Z5303,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2308,(R (R Z5987 u25 25) u89 89),Z2308,Z2308⟩,⟨(R u118 Z3193 118),(R Z6907 u74 74),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R u48 (R u32 Z3283 32) 48),(R (R Z6948 u25 25) u89 89),(R u65 Z68 65)⟩,⟨Z883,Z4285,Z883,Z883⟩,⟨(R u96 Z1653 96),Z5345,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2349 48),Z6038,(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨Z291,Z3454,Z7171,Z291⟩,⟨Z1038,Z4769,Z1038,Z1038⟩,⟨Z1853,Z5561,Z1853,Z1853⟩,⟨(R u113 Z2506 113),(R Z6212 u74 74),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z478,Z3672,Z7325,Z478⟩,⟨Z1307,Z4994,Z1307,Z1307⟩,⟨(R u112 Z2071 112),Z5702,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),Z6440,(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩⟩,⟨⟨Z654,Z3873,Z7536,Z654⟩,⟨Z1502,Z5190,Z1502,Z1502⟩,⟨Z2218,Z5837,Z2218,Z2218⟩,⟨Z3074,(R Z6751 u74 74),Z3074,Z3074⟩⟩⟩,⟨⟨⟨Z159,Z3328,(R (R Z6991 u25 25) u89 89),Z159⟩,⟨(R Z933 u81 81),Z4473,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1749,Z5374,Z1749,Z1749⟩,⟨(R u112 Z2388 112),Z6080,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R Z322 u3 3),Z3501,(R (R (R Z7204 u25 25) u74 74) u89 89),(R Z322 u3 3)⟩,⟨(R (R Z1120 u21 21) u54 54),Z4837,(R (R Z1120 u21 21) u54 54),(R (R Z1120 u21 21) u54 54)⟩,⟨(R u37 Z1886 37),Z5586,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨(R u113 Z2558 113),Z6272,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z544,Z3761,Z7397,Z544⟩,⟨Z1370,Z5043,Z1370,Z1370⟩,⟨Z2121,Z5738,Z2121,Z2121⟩,⟨Z2959,(R (R Z6524 u25 25) u89 89),Z2959,Z2959⟩⟩,⟨⟨Z692,Z3985,Z7594,Z692⟩,⟨(R u96 Z1546 96),Z5230,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2237,Z5866,Z2237,Z2237⟩,⟨Z3108,Z6787,Z3108,Z3108⟩⟩⟩,⟨⟨⟨Z185,Z3384,Z7069,Z185⟩,⟨(R Z984 u81 81),Z4589,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5405,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2430 112),(R (R Z6125 u25 25) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R Z352 u69 69),Z3593,(R Z7248 u74 74),(R Z352 u69 69)⟩,⟨Z1148,Z4900,Z1148,Z1148⟩,⟨(R Z1972 u101 101),Z5643,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6328,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z565,Z3821,(R (R Z7434 u25 25) u89 89),Z565⟩,⟨(R Z1410 u89 89),Z5067,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2151,Z5766,Z2151,Z2151⟩,⟨Z2996,Z6580,Z2996,Z2996⟩⟩,⟨⟨Z737,Z4085,(R (R Z7699 u25 25) u89 89),Z737⟩,⟨(R u32 Z1580 32),Z5271,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2275 112),Z5960,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3156 u117 117),(R (R Z6838 u25 25) u89 89),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩⟩,⟨⟨⟨Z249,Z3425,(R (R Z7119 u25 25) u89 89),Z249⟩,⟨Z1017,Z4693,Z1017,Z1017⟩,⟨Z1818,Z5506,Z1818,Z1818⟩,⟨(R u112 Z2472 112),(R Z6172 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z386,Z3644,(R Z7292 u74 74),Z386⟩,⟨(R u32 Z1215 32),Z4937,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2028 u119 119),Z5681,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2680,Z6380,Z2680,Z2680⟩⟩,⟨⟨Z621,Z3854,Z7488,Z621⟩,⟨(R u96 Z1446 96),Z5129,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2188 u74 74),Z5813,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3033,Z6712,Z3033,Z3033⟩⟩,⟨⟨Z768,Z4177,Z7785,Z768⟩,⟨(R u32 Z1629 32),Z5309,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2314,Z5994,Z2314,Z2314⟩,⟨Z3211,(R Z6914 u74 74),Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3250,(R (R Z6921 u25 25) u89 89),(R u65 Z19 65)⟩,⟨Z777,Z4221,Z777,Z777⟩,⟨(R u32 Z1642 32),Z5322,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2331,Z6008,Z2331,Z2331⟩⟩,⟨⟨Z267,Z3434,(R (R Z7127 u25 25) u89 89),Z267⟩,⟨Z1023,Z4725,Z1023,Z1023⟩,⟨Z1828,Z5525,Z1828,Z1828⟩,⟨(R u112 Z2477 112),(R Z6184 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z401,Z3652,Z7304,Z401⟩,⟨(R u96 Z1229 96),Z4947,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2044 48),Z5689,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u118 Z2778 118),Z6398,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z633,Z3860,Z7500,Z633⟩,⟨(R u96 Z1457 96),Z5159,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2200,Z5825,Z2200,Z2200⟩,⟨Z3044,Z6730,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u112 (R u96 Z3310 96) 112),Z6962,(R u65 Z117 65)⟩,⟨(R (R Z908 u2 2) u50 50),Z4309,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u96 Z1658 96),Z5357,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2361 48),Z6048,(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨(R Z296 u69 69),Z3463,(R Z7187 u74 74),(R Z296 u69 69)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4779,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1860,Z5574,Z1860,Z1860⟩,⟨(R u113 Z2518 113),Z6238,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z512,Z3703,(R (R Z7346 u25 25) u89 89),Z512⟩,⟨Z1333,Z5002,Z1333,Z1333⟩,⟨Z2084,Z5712,Z2084,Z2084⟩,⟨(R u118 Z2879 118),(R (R Z6497 u25 25) u89 89),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R Z668 u69 69),Z3878,Z7556,(R Z668 u69 69)⟩,⟨(R Z1515 u89 89),Z5200,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2226,Z5852,Z2226,Z2226⟩,⟨Z3081,(R Z6758 u74 74),Z3081,Z3081⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3339,(R Z7043 u74 74),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z960 u3 3) u51 51),Z4497,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1754,Z5381,Z1754,Z1754⟩,⟨(R u48 Z2403 48),Z6100,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z333,Z3512,(R Z7220 u74 74),Z333⟩,⟨(R u85 Z1126 85),Z4854,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R u37 (R Z1897 u33 33) 37) u53 53),Z5610,(R (R u37 (R Z1897 u33 33) 37) u53 53),(R (R u37 (R Z1897 u33 33) 37) u53 53)⟩,⟨(R u113 Z2616 113),Z6294,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z551,Z3767,Z7404,Z551⟩,⟨Z1385,Z5048,Z1385,Z1385⟩,⟨Z2133,Z5745,Z2133,Z2133⟩,⟨(R (R Z2971 u50 50) u57 57),Z6536,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z705,Z4021,Z7615,Z705⟩,⟨(R u96 Z1557 96),Z5242,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2247 48),Z5871,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z6807 u25 25) u89 89),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z190,Z3393,Z7082,Z190⟩,⟨Z991,Z4633,Z991,Z991⟩,⟨Z1798,Z5413,Z1798,Z1798⟩,⟨(R u112 Z2435 112),Z6134,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z359,Z3617,(R Z7258 u74 74),Z359⟩,⟨(R u85 Z1177 85),Z4911,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1990 37),Z5651,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨Z2669,Z6348,Z2669,Z2669⟩⟩,⟨⟨Z591,Z3827,(R (R Z7442 u25 25) u89 89),Z591⟩,⟨(R u32 Z1419 32),Z5083,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2164,Z5779,Z2164,Z2164⟩,⟨Z3006,Z6644,Z3006,Z3006⟩⟩,⟨⟨Z742,Z4117,(R (R Z7715 u25 25) u89 89),Z742⟩,⟨(R u96 Z1601 96),Z5288,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2286 112),Z5970,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3179 u54 54),Z6886,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3259 u119 119),Z6936,(R u65 Z27 65)⟩,⟨(R u48 (R u32 Z797 32) 48),Z4237,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1646 96),Z5335,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2340,Z6024,Z2340,Z2340⟩⟩,⟨⟨(R Z272 u2 2),Z3443,Z7142,(R Z272 u2 2)⟩,⟨Z1029,Z4743,Z1029,Z1029⟩,⟨Z1844,Z5537,Z1844,Z1844⟩,⟨(R u112 Z2481 112),(R Z6194 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u65 Z443 65),Z3660,Z7313,(R u65 Z443 65)⟩,⟨(R u96 Z1238 96),Z4969,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2050 48),Z5695,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z6410,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨(R Z643 u9 9),Z3864,(R (R Z7516 u25 25) u89 89),(R Z643 u9 9)⟩,⟨Z1482,Z5182,Z1482,Z1482⟩,⟨Z2204,Z5829,Z2204,Z2204⟩,⟨Z3048,Z6735,Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3320,Z6970,(R u65 Z127 65)⟩,⟨Z923,Z4369,Z923,Z923⟩,⟨Z1712,Z5363,Z1712,Z1712⟩,⟨(R u112 Z2375 112),(R (R Z6060 u25 25) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z300,Z3489,(R Z7192 u74 74),Z300⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4791,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1867,Z5579,Z1867,Z1867⟩,⟨(R u113 Z2551 113),(R (R Z6250 u25 25) u89 89),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z531,Z3710,(R (R Z7352 u25 25) u89 89),Z531⟩,⟨(R Z1355 u89 89),Z5015,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5716,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2927 113),(R (R Z6505 u25 25) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z676,Z3886,(R (R Z7581 u25 25) u89 89),Z676⟩,⟨(R u32 Z1523 32),Z5211,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2230,Z5857,Z2230,Z2230⟩,⟨Z3092,Z6766,Z3092,Z3092⟩⟩⟩,⟨⟨⟨Z178,Z3355,(R Z7051 u74 74),Z178⟩,⟨Z969,Z4521,Z969,Z969⟩,⟨Z1761,Z5393,Z1761,Z1761⟩,⟨(R u48 Z2407 48),Z6108,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z343,Z3531,(R (R (R Z7238 u25 25) u74 74) u89 89),Z343⟩,⟨(R u118 (R u85 Z1130 85) 118),Z4863,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u118 Z1962 118),Z5625,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2645,(R (R Z6306 u25 25) u89 89),Z2645,Z2645⟩⟩,⟨⟨Z558,Z3774,Z7410,Z558⟩,⟨Z1403,Z5054,Z1403,Z1403⟩,⟨Z2138,Z5749,Z2138,Z2138⟩,⟨Z2985,Z6558,Z2985,Z2985⟩⟩,⟨⟨(R Z719 u74 74),Z4049,(R (R Z7688 u25 25) u89 89),(R Z719 u74 74)⟩,⟨(R u96 Z1561 96),Z5250,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2255 48),Z5891,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3135,Z6817,Z3135,Z3135⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3399,Z7089,(R u1 Z195 1)⟩,⟨Z1001,Z4648,Z1001,Z1001⟩,⟨Z1809,Z5417,Z1809,Z1809⟩,⟨(R u48 Z2457 48),Z6148,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z377,Z3632,(R Z7264 u74 74),Z377⟩,⟨(R u85 Z1188 85),Z4921,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u55 Z1997 55),Z5661,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨Z2673,(R (R Z6358 u25 25) u89 89),Z2673,Z2673⟩⟩,⟨⟨(R Z612 u74 74),Z3831,Z7451,(R Z612 u74 74)⟩,⟨(R u32 Z1426 32),Z5105,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2170,Z5784,Z2170,Z2170⟩,⟨(R (R Z3021 u51 51) u57 57),Z6662,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z748,Z4149,(R (R Z7721 u25 25) u89 89),Z748⟩,⟨(R u96 Z1605 96),Z5297,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u37 Z2303 37),Z5980,(R u37 Z2303 37),(R u37 Z2303 37)⟩,⟨(R u118 Z3189 118),(R Z6902 u74 74),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3264,Z6943,(R u65 Z64 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4253,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1650 96),Z5339,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2345 u101 101),Z6032,(R Z2345 u101 101),(R Z2345 u101 101)⟩⟩,⟨⟨Z288,Z3449,Z7160,Z288⟩,⟨Z1035,Z4756,Z1035,Z1035⟩,⟨Z1848,Z5549,Z1848,Z1848⟩,⟨(R u112 Z2485 112),(R Z6200 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z471,Z3666,(R (R Z7321 u25 25) u89 89),Z471⟩,⟨(R u96 Z1245 96),Z4985,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2065 112),Z5699,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u55 Z2796 55),Z6424,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨Z648,Z3870,Z7522,Z648⟩,⟨(R (R Z1492 u21 21) u25 25),Z5186,(R (R Z1492 u21 21) u25 25),(R (R Z1492 u21 21) u25 25)⟩,⟨Z2209,Z5833,Z2209,Z2209⟩,⟨Z3052,Z6745,Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z139,Z3325,(R (R Z6986 u25 25) u89 89),Z139⟩,⟨(R Z930 u81 81),Z4437,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5370,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2385 112),Z6074,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z310,Z3496,(R Z7200 u74 74),Z310⟩,⟨(R Z1116 u21 21),Z4816,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u37 Z1873 37),Z5583,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6266,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z539,Z3758,Z7381,Z539⟩,⟨(R Z1359 u74 74),Z5031,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2115,Z5730,Z2115,Z2115⟩,⟨(R Z2942 u89 89),(R (R Z6510 u25 25) u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z680,Z3973,(R (R Z7587 u25 25) u89 89),Z680⟩,⟨(R u32 Z1533 32),Z5223,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2234,Z5863,Z2234,Z2234⟩,⟨Z3103,Z6779,Z3103,Z3103⟩⟩⟩,⟨⟨⟨Z182,Z3375,Z7062,Z182⟩,⟨Z980,Z4561,Z980,Z980⟩,⟨Z1770,Z5399,Z1770,Z1770⟩,⟨(R u48 Z2411 48),Z6116,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R Z347 u69 69),Z3572,(R (R (R Z7245 u25 25) u74 74) u89 89),(R Z347 u69 69)⟩,⟨(R u118 Z1139 118),Z4879,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1968,Z5635,Z1968,Z1968⟩,⟨(R (R Z2649 u50 50) u51 51),Z6312,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z562,Z3800,Z7416,Z562⟩,⟨(R Z1407 u89 89),Z5062,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2144,Z5760,Z2144,Z2144⟩,⟨Z2993,Z6568,Z2993,Z2993⟩⟩,⟨⟨Z724,Z4065,(R (R Z7695 u25 25) u89 89),Z724⟩,⟨(R u32 Z1576 32),Z5263,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2269 112),Z5954,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3152 u117 117),(R (R Z6833 u25 25) u89 89),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3420,Z7100,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1014,Z4688,Z1014,Z1014⟩,⟨Z1814,Z5500,Z1814,Z1814⟩,⟨(R u48 Z2465 48),Z6166,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z382,Z3639,(R Z7280 u74 74),Z382⟩,⟨(R u32 Z1209 32),Z4930,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2025 u101 101),Z5668,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z2677,Z6364,Z2677,Z2677⟩⟩,⟨⟨(R Z617 u74 74),Z3848,Z7477,(R Z617 u74 74)⟩,⟨(R u96 Z1440 96),Z5126,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2185 u74 74),Z5788,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3029,Z6704,Z3029,Z3029⟩⟩,⟨⟨Z764,Z4165,Z7739,Z764⟩,⟨Z1624,Z5304,Z1624,Z1624⟩,⟨(R u37 Z2310 37),(R (R Z5988 u25 25) u89 89),(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨(R u118 Z3201 118),(R Z6908 u74 74),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R u48 (R u32 Z3284 32) 48),Z6950,(R u65 Z71 65)⟩,⟨Z894,Z4289,Z894,Z894⟩,⟨(R u96 Z1654 96),Z5347,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2350 48),Z6040,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z292,Z3455,(R Z7173 u74 74),Z292⟩,⟨Z1039,Z4772,Z1039,Z1039⟩,⟨Z1854,Z5562,Z1854,Z1854⟩,⟨(R u113 Z2508 113),(R Z6224 u74 74),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3677,Z7329,(R (R Z480 u2 2) u9 9)⟩,⟨Z1321,Z4996,Z1321,Z1321⟩,⟨(R u112 Z2073 112),Z5703,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),Z6444,(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩⟩,⟨⟨Z656,Z3874,Z7537,Z656⟩,⟨(R u85 Z1506 85),Z5191,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2219,Z5842,Z2219,Z2219⟩,⟨Z3075,(R (R (R Z6753 u25 25) u74 74) u89 89),Z3075,Z3075⟩⟩⟩,⟨⟨⟨Z160,Z3331,Z7035,Z160⟩,⟨(R Z934 u81 81),Z4477,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1750,Z5375,Z1750,Z1750⟩,⟨(R u112 Z2389 112),Z6090,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨(R Z323 u3 3),Z3503,(R Z7206 u74 74),(R Z323 u3 3)⟩,⟨(R Z1121 u54 54),Z4839,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R (R u37 (R Z1892 u33 33) 37) u53 53),Z5594,(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R u37 (R Z1892 u33 33) 37) u53 53)⟩,⟨(R u113 Z2603 113),Z6284,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z545,Z3762,Z7398,Z545⟩,⟨Z1378,Z5044,Z1378,Z1378⟩,⟨Z2122,Z5741,Z2122,Z2122⟩,⟨Z2962,(R (R Z6526 u25 25) u89 89),Z2962,Z2962⟩⟩,⟨⟨Z693,Z3997,Z7596,Z693⟩,⟨(R u96 Z1547 96),Z5234,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2238,Z5867,Z2238,Z2238⟩,⟨Z3109,Z6790,Z3109,Z3109⟩⟩⟩,⟨⟨⟨Z186,Z3385,(R (R Z7071 u25 25) u89 89),Z186⟩,⟨(R Z985 u81 81),Z4617,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5408,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2431 112),(R (R Z6126 u25 25) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z353,Z3613,(R Z7250 u74 74),Z353⟩,⟨(R u55 Z1155 55),Z4902,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨Z1977,Z5644,Z1977,Z1977⟩,⟨Z2659,Z6338,Z2659,Z2659⟩⟩,⟨⟨Z567,Z3822,(R (R Z7435 u25 25) u89 89),Z567⟩,⟨Z1411,Z5068,Z1411,Z1411⟩,⟨Z2154,Z5767,Z2154,Z2154⟩,⟨Z2997,Z6592,Z2997,Z2997⟩⟩,⟨⟨Z738,Z4089,(R (R Z7702 u25 25) u89 89),Z738⟩,⟨(R u32 Z1581 32),Z5272,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2279 112),(R Z5962 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3157 u117 117),Z6850,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩⟩,⟨⟨⟨Z255,Z3427,(R (R Z7121 u25 25) u89 89),Z255⟩,⟨Z1018,Z4705,Z1018,Z1018⟩,⟨Z1819,Z5508,Z1819,Z1819⟩,⟨(R u112 Z2473 112),(R Z6174 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z391,Z3645,Z7293,Z391⟩,⟨(R u32 Z1216 32),Z4939,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2029 u101 101) u119 119),Z5682,(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨(R u118 Z2771 118),Z6390,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z622,Z3855,(R (R Z7490 u25 25) u89 89),Z622⟩,⟨(R u96 Z1450 96),Z5135,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2189,Z5815,Z2189,Z2189⟩,⟨Z3034,(R Z6714 u74 74),Z3034,Z3034⟩⟩,⟨⟨Z772,Z4185,Z7821,Z772⟩,⟨(R u32 Z1632 32),Z5310,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u37 Z2315 37),Z5996,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨(R u55 Z3222 55),(R Z6915 u74 74),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3253,Z6932,(R u65 Z21 65)⟩,⟨(R u48 (R u32 Z787 32) 48),Z4229,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1643 96),Z5325,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2333,Z6018,Z2333,Z2333⟩⟩,⟨⟨(R Z268 u2 2),Z3436,Z7130,(R Z268 u2 2)⟩,⟨Z1024,Z4732,Z1024,Z1024⟩,⟨Z1834,Z5526,Z1834,Z1834⟩,⟨(R u112 Z2478 112),(R (R (R Z6190 u25 25) u74 74) u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z403,Z3654,Z7307,Z403⟩,⟨(R u96 Z1232 96),Z4950,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2045 48),Z5692,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u118 Z2780 118),Z6400,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z634,Z3861,(R (R Z7512 u25 25) u89 89),Z634⟩,⟨(R u96 Z1458 96),Z5160,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2201,Z5826,Z2201,Z2201⟩,⟨Z3045,(R Z6731 u74 74),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3317,Z6964,(R u65 Z118 65)⟩,⟨Z920,Z4337,Z920,Z920⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5359,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2362 48),Z6050,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨(R Z297 u69 69),Z3465,(R Z7188 u74 74),(R Z297 u69 69)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4783,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1864,Z5576,Z1864,Z1864⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z6240,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩⟩,⟨⟨Z518,Z3704,(R (R Z7347 u25 25) u89 89),Z518⟩,⟨Z1348,Z5007,Z1348,Z1348⟩,⟨(R (R Z2105 u9 9) u33 33),Z5713,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z2891 u119 119),(R (R Z6498 u25 25) u89 89),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨(R Z669 u69 69),Z3879,Z7566,(R Z669 u69 69)⟩,⟨Z1519,Z5202,Z1519,Z1519⟩,⟨Z2227,Z5854,Z2227,Z2227⟩,⟨Z3086,(R Z6762 u74 74),Z3086,Z3086⟩⟩⟩,⟨⟨⟨Z173,Z3341,(R Z7044 u74 74),Z173⟩,⟨(R (R Z962 u3 3) u51 51),Z4501,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1756,Z5387,Z1756,Z1756⟩,⟨(R u48 Z2404 48),(R Z6102 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z334,Z3515,(R Z7224 u74 74),Z334⟩,⟨(R u85 Z1127 85),Z4860,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1924,Z5611,Z1924,Z1924⟩,⟨(R u113 Z2617 113),Z6298,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z554,Z3769,Z7405,Z554⟩,⟨Z1394,Z5050,Z1394,Z1394⟩,⟨Z2134,Z5746,Z2134,Z2134⟩,⟨Z2979,Z6544,Z2979,Z2979⟩⟩,⟨⟨Z706,Z4025,Z7617,Z706⟩,⟨(R u96 Z1558 96),Z5246,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2248 48),Z5872,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3130 u53 53) u57 57),Z6811,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z191,Z3394,(R (R Z7084 u25 25) u89 89),Z191⟩,⟨Z992,Z4637,Z992,Z992⟩,⟨Z1799,Z5414,Z1799,Z1799⟩,⟨(R u112 Z2436 112),Z6136,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z366,Z3618,(R Z7259 u74 74),Z366⟩,⟨Z1180,Z4912,Z1180,Z1180⟩,⟨(R u55 (R u37 Z1991 37) 55),Z5652,(R u55 (R u37 Z1991 37) 55),(R u55 (R u37 Z1991 37) 55)⟩,⟨Z2670,Z6350,Z2670,Z2670⟩⟩,⟨⟨Z599,Z3828,(R (R Z7443 u25 25) u89 89),Z599⟩,⟨(R u32 Z1420 32),Z5086,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2165,Z5780,Z2165,Z2165⟩,⟨Z3009,Z6646,Z3009,Z3009⟩⟩,⟨⟨Z745,Z4121,(R (R Z7716 u25 25) u89 89),Z745⟩,⟨(R u96 Z1602 96),Z5289,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2287 112),Z5974,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3181,Z6887,Z3181,Z3181⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3260,Z6937,(R u65 Z32 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z4241,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1647 96),Z5336,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R Z2342 u101 101),Z6026,(R Z2342 u101 101),(R Z2342 u101 101)⟩⟩,⟨⟨Z284,Z3445,Z7143,Z284⟩,⟨Z1030,Z4745,Z1030,Z1030⟩,⟨Z1845,Z5543,Z1845,Z1845⟩,⟨(R u112 Z2482 112),(R Z6195 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u65 Z447 65),Z3661,Z7314,(R u65 Z447 65)⟩,⟨(R u96 Z1241 96),Z4971,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2058 112),Z5696,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6412,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨(R Z644 u9 9),Z3866,(R (R Z7519 u25 25) u89 89),(R Z644 u9 9)⟩,⟨(R (R Z1487 u21 21) u25 25),Z5183,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨Z2205,Z5830,Z2205,Z2205⟩,⟨Z3049,(R (R Z6737 u25 25) u89 89),Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3321,(R (R Z6982 u25 25) u89 89),(R u65 Z128 65)⟩,⟨Z925,Z4389,Z925,Z925⟩,⟨Z1723,Z5365,Z1723,Z1723⟩,⟨(R u112 Z2376 112),Z6062,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z302,Z3491,(R Z7193 u74 74),Z302⟩,⟨Z1095,Z4798,Z1095,Z1095⟩,⟨Z1868,Z5580,Z1868,Z1868⟩,⟨(R u113 Z2552 113),(R (R Z6252 u25 25) u89 89),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3716,Z7355,(R (R Z534 u3 3) u9 9)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5016,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2110,Z5720,Z2110,Z2110⟩,⟨(R u113 Z2930 113),(R (R Z6506 u25 25) u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z677,Z3894,(R (R Z7582 u25 25) u89 89),Z677⟩,⟨(R u32 Z1530 32),Z5213,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2231,Z5859,Z2231,Z2231⟩,⟨Z3094,(R (R Z6768 u25 25) u89 89),Z3094,Z3094⟩⟩⟩,⟨⟨⟨Z179,Z3357,(R Z7052 u74 74),Z179⟩,⟨Z971,Z4529,Z971,Z971⟩,⟨Z1762,Z5394,Z1762,Z1762⟩,⟨(R u48 Z2408 48),Z6110,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z344,Z3533,(R (R (R Z7239 u25 25) u74 74) u89 89),Z344⟩,⟨(R u118 (R u85 Z1131 85) 118),Z4865,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z1963,Z5626,Z1963,Z1963⟩,⟨Z2646,(R (R Z6307 u25 25) u89 89),Z2646,Z2646⟩⟩,⟨⟨Z559,Z3793,(R (R Z7412 u25 25) u89 89),Z559⟩,⟨Z1404,Z5056,Z1404,Z1404⟩,⟨Z2140,Z5750,Z2140,Z2140⟩,⟨Z2988,Z6560,Z2988,Z2988⟩⟩,⟨⟨(R Z720 u74 74),Z4053,(R (R Z7690 u25 25) u89 89),(R Z720 u74 74)⟩,⟨(R u32 Z1573 32),Z5253,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2259 48),Z5918,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3138,(R (R Z6829 u25 25) u89 89),Z3138,Z3138⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3412,Z7093,(R u1 Z199 1)⟩,⟨Z1005,Z4677,Z1005,Z1005⟩,⟨Z1810,Z5430,Z1810,Z1810⟩,⟨(R u48 Z2458 48),Z6158,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z378,Z3633,(R Z7272 u74 74),Z378⟩,⟨Z1191,Z4925,Z1191,Z1191⟩,⟨Z2010,Z5662,Z2010,Z2010⟩,⟨Z2674,(R (R Z6359 u25 25) u89 89),Z2674,Z2674⟩⟩,⟨⟨(R Z613 u74 74),Z3832,Z7452,(R Z613 u74 74)⟩,⟨(R u32 Z1430 32),Z5116,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2176,Z5785,Z2176,Z2176⟩,⟨(R (R Z3023 u51 51) u57 57),Z6664,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z749,Z4153,(R (R Z7722 u25 25) u89 89),Z749⟩,⟨(R u96 Z1606 96),Z5298,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u37 Z2306 37),(R (R Z5985 u25 25) u89 89),(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨Z3190,(R Z6904 u74 74),Z3190,Z3190⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R u48 (R u32 Z3274 32) 48),Z6944,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4269,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1651 96),Z5342,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2346 u101 101),(R Z6034 u74 74),(R Z2346 u101 101),(R Z2346 u101 101)⟩⟩,⟨⟨Z289,Z3451,Z7161,Z289⟩,⟨Z1036,Z4758,Z1036,Z1036⟩,⟨Z1850,Z5550,Z1850,Z1850⟩,⟨(R u112 Z2487 112),(R Z6206 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z472,Z3668,Z7322,Z472⟩,⟨(R u96 Z1247 96),Z4990,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2067 112),Z5700,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u55 Z2797 55),Z6426,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨Z650,Z3871,Z7529,Z650⟩,⟨(R u85 Z1500 85),Z5188,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2211,Z5834,Z2211,Z2211⟩,⟨Z3054,(R Z6748 u74 74),Z3054,Z3054⟩⟩⟩,⟨⟨⟨Z141,Z3326,(R (R Z6989 u25 25) u89 89),Z141⟩,⟨(R Z931 u81 81),Z4445,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5371,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2386 112),Z6076,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z314,Z3498,(R Z7201 u74 74),Z314⟩,⟨(R (R Z1117 u21 21) u54 54),Z4818,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨(R u37 Z1875 37),Z5584,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u113 Z2556 113),Z6268,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z541,Z3759,Z7386,Z541⟩,⟨Z1360,Z5037,Z1360,Z1360⟩,⟨Z2116,Z5731,Z2116,Z2116⟩,⟨Z2946,(R (R Z6512 u25 25) u89 89),Z2946,Z2946⟩⟩,⟨⟨Z689,Z3977,Z7588,Z689⟩,⟨(R u32 Z1534 32),Z5225,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2235,Z5864,Z2235,Z2235⟩,⟨Z3104,(R (R Z6782 u25 25) u89 89),Z3104,Z3104⟩⟩⟩,⟨⟨⟨Z183,Z3380,Z7065,Z183⟩,⟨Z981,Z4577,Z981,Z981⟩,⟨(R (R Z1786 u33 33) u51 51),Z5402,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2428 112),Z6118,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R Z348 u69 69),Z3575,(R (R (R Z7246 u25 25) u74 74) u89 89),(R Z348 u69 69)⟩,⟨(R u118 Z1140 118),Z4880,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1969 118),Z5638,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6314,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z563,Z3818,Z7417,Z563⟩,⟨(R Z1408 u89 89),Z5063,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2145,Z5764,Z2145,Z2145⟩,⟨Z2994,Z6576,Z2994,Z2994⟩⟩,⟨⟨Z735,Z4077,(R (R Z7696 u25 25) u89 89),Z735⟩,⟨(R u32 Z1577 32),Z5267,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2273 112),Z5956,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3153 u117 117),(R (R Z6836 u25 25) u89 89),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3422,Z7101,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1015,Z4689,Z1015,Z1015⟩,⟨Z1815,Z5504,Z1815,Z1815⟩,⟨(R u48 Z2466 48),Z6168,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z383,Z3641,(R Z7282 u74 74),Z383⟩,⟨(R u32 Z1210 32),Z4931,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2026 u101 101) u119 119),Z5669,(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨Z2678,Z6374,Z2678,Z2678⟩⟩,⟨⟨Z618,Z3849,Z7486,Z618⟩,⟨(R u96 Z1444 96),Z5127,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2186 u74 74),Z5791,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3031,Z6708,Z3031,Z3031⟩⟩,⟨⟨Z765,Z4168,Z7752,Z765⟩,⟨(R u32 Z1627 32),Z5305,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u37 Z2312 37),Z5990,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨(R u118 Z3202 118),(R Z6910 u74 74),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),(R u112 (R u96 Z3300 96) 112),Z6957,(R Z87 u74 74)⟩,⟨(R Z905 u50 50),Z4296,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1655 96),Z5350,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2351 48),Z6042,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z293,Z3456,(R Z7175 u74 74),Z293⟩,⟨Z1040,Z4774,Z1040,Z1040⟩,⟨Z1856,Z5563,Z1856,Z1856⟩,⟨(R u113 Z2509 113),(R Z6228 u74 74),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3697,Z7331,(R (R Z481 u2 2) u9 9)⟩,⟨Z1324,Z4997,Z1324,Z1324⟩,⟨(R u112 Z2074 112),Z5704,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),Z6448,(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩⟩,⟨⟨Z660,Z3875,Z7550,Z660⟩,⟨(R u85 Z1507 85),Z5192,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2223,Z5847,Z2223,Z2223⟩,⟨Z3077,(R Z6754 u74 74),Z3077,Z3077⟩⟩⟩,⟨⟨⟨Z161,Z3333,(R Z7038 u74 74),Z161⟩,⟨Z936,Z4481,Z936,Z936⟩,⟨Z1751,Z5376,Z1751,Z1751⟩,⟨(R u112 Z2390 112),Z6092,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨(R Z326 u3 3),Z3505,(R (R (R Z7216 u25 25) u74 74) u89 89),(R Z326 u3 3)⟩,⟨(R u85 Z1122 85),Z4843,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 (R Z1893 u33 33) 37),Z5595,(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨(R u113 Z2604 113),Z6286,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z547,Z3763,(R (R Z7400 u25 25) u89 89),Z547⟩,⟨Z1380,Z5045,Z1380,Z1380⟩,⟨Z2125,Z5742,Z2125,Z2125⟩,⟨Z2965,(R (R Z6528 u25 25) u89 89),Z2965,Z2965⟩⟩,⟨⟨Z694,Z4001,Z7598,Z694⟩,⟨(R u96 Z1548 96),Z5236,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2239,Z5868,Z2239,Z2239⟩,⟨Z3115,Z6791,Z3115,Z3115⟩⟩⟩,⟨⟨⟨Z187,Z3386,Z7076,Z187⟩,⟨(R Z986 u81 81),Z4625,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5409,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2432 112),(R (R Z6128 u25 25) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z354,Z3614,(R Z7254 u74 74),Z354⟩,⟨(R u55 Z1166 55),Z4903,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨(R u37 Z1978 37),Z5648,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨Z2660,Z6340,Z2660,Z2660⟩⟩,⟨⟨Z573,Z3823,(R (R Z7437 u25 25) u89 89),Z573⟩,⟨(R Z1412 u89 89),Z5072,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2156,Z5770,Z2156,Z2156⟩,⟨Z2998,Z6596,Z2998,Z2998⟩⟩,⟨⟨Z739,Z4093,(R (R Z7703 u25 25) u89 89),Z739⟩,⟨(R u32 Z1582 32),Z5280,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2280 112),(R Z5964 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3158,Z6854,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z261,Z3428,(R (R Z7122 u25 25) u89 89),Z261⟩,⟨Z1019,Z4709,Z1019,Z1019⟩,⟨Z1820,Z5511,Z1820,Z1820⟩,⟨(R u112 Z2474 112),(R Z6178 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z392,Z3647,Z7294,Z392⟩,⟨(R u32 Z1218 32),Z4940,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2035 48),Z5683,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u118 Z2774 118),Z6392,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z627,Z3856,Z7492,Z627⟩,⟨(R u96 Z1451 96),Z5137,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2191,Z5816,Z2191,Z2191⟩,⟨Z3035,Z6716,Z3035,Z3035⟩⟩,⟨⟨Z773,Z4189,Z7831,Z773⟩,⟨(R u32 Z1633 32),Z5311,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2318,Z6002,Z2318,Z2318⟩,⟨(R u55 Z3228 55),(R Z6916 u74 74),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42263 ok42263)
