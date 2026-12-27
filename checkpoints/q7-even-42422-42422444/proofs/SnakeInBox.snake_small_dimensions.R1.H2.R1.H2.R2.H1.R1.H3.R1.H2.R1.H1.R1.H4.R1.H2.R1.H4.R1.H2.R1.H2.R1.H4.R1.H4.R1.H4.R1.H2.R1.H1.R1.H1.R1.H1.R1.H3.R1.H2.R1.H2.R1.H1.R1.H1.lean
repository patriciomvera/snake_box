import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s14565 : Store4 := (node (node (node (node (node (lf 1204359) (lf 17114325167) (lf 140204310323415) (lf 91270471270436)) (node (lf 32437673631771) (lf 15906480269) (lf 3293467) (lf 129752707727386)) (node (lf 128104447385737) (lf 999917878962176198) (lf 6862963501421172195358) (lf 135255500439656)) (node (lf 134702322573477) (lf 1777873) (lf 78074720927756) (lf 134702322573477))) (node (node (lf 900812294115631238) (lf 179226167328839) (lf 1121531563521802424) (lf 135251071254566)) (node (lf 103364630364300) (lf 999913480378728590) (lf 3293511) (lf 137449960325156)) (node (lf 15906250925) (lf 67626072694859) (lf 7453115184498247565320) (lf 15906250925)) (node (lf 135801968418983) (lf 136905372803241) (lf 9224119711366920847372) (lf 135801968418983))) (node (node (lf 96217938911367) (lf 128107668906183) (lf 2072701) (lf 134153707094086)) (node (lf 98967590600869) (lf 185823505596499) (lf 3162467) (lf 115460666966066)) (node (lf 105015105872015) (lf 138003407855771) (lf 115457848393736) (lf 105015105872015)) (node (lf 67623924949019) (lf 138554573168812) (lf 97866064740366) (lf 67623924949019))) (node (node (lf 12013756563) (lf 119860593524939) (lf 140204511576254) (lf 137454523727976)) (node (lf 1384489) (lf 16443416787) (lf 3187075) (lf 134153707094086)) (node (lf 102816619602099) (lf 14967070935) (lf 7748524298456525225992) (lf 102816619602099)) (node (lf 12685107357) (lf 16309182643) (lf 9076599803072016171022) (lf 12685107357)))) (node (node (node (lf 303117) (lf 1564849) (lf 9372063017957968363702) (lf 127554355527716)) (node (lf 1270064576834289691) (lf 43435743043599) (lf 3227943) (lf 7453232293481722200100)) (node (lf 8560118005452542083208) (lf 5973385241) (lf 7896026205547059920926) (lf 137455463252086)) (node (lf 1098979476296319140) (lf 1982694) (lf 97865930522636) (lf 1098979476296319140))) (node (node (lf 1946296333) (lf 118210990497927) (lf 69827377979483) (lf 115460666966066)) (node (lf 2080595983) (lf 14027448521) (lf 3260747) (lf 111061815083046)) (node (lf 12684992653) (lf 104576584825608357357895706) (lf 9076428662987640897544) (lf 12684992653)) (node (lf 1107989974287311014) (lf 1117024664621465768) (lf 9002812825677532119052) (lf 1107989974287311014))) (node (node (lf 927828394321764486) (lf 14027399305) (lf 139105067180221) (lf 129755928952906)) (node (lf 1368103) (lf 1089990970954121427) (lf 3309923) (lf 135251876560946)) (node (lf 11879702673) (lf 9224371956933029609626) (lf 134149546344456) (lf 11879702673)) (node (lf 16845873339) (lf 132506990739664) (lf 127552879132686) (lf 16845873339))) (node (node (lf 3691241497) (lf 14631420107) (lf 3285391) (lf 2015350)) (node (lf 57727112241161) (lf 1761367) (lf 3309947) (lf 115462277578826)) (node (lf 133602945163411) (lf 14967038159) (lf 8707773004689676255240) (lf 133602945163411)) (node (lf 16980091061) (lf 136905641074869) (lf 129751902421006) (lf 16980091061)))) (node (node (node (lf 11208351879) (lf 104466222612656) (lf 9372058511608756486326) (lf 97867675353126)) (node (lf 102815008776339) (lf 114912858267791) (lf 3195187) (lf 97867541135396)) (node (lf 12483674284) (lf 14564384921) (lf 9298086841542593069086) (lf 12483674284)) (node (lf 3691405351) (lf 16577781959) (lf 127552744914956) (lf 3691405351))) (node (node (lf 112160656195725) (lf 1035941177416278150) (lf 139105067229371) (lf 134152364916786)) (node (lf 122056462254222) (lf 16174948557) (lf 3227987) (lf 129753513033766)) (node (lf 8707709976289488437388) (lf 138003542139083) (lf 6567680476157833232392) (lf 8707709976289488437388)) (node (lf 12416639129) (lf 8255283307) (lf 9076707888363561631756) (lf 12416639129))) (node (node (lf 79724190736521) (lf 8560262142083443769480) (lf 1139548161054572732) (lf 137452510462026)) (node (lf 100617059377319) (lf 1089990970954113170) (lf 3285391) (lf 9224281872839343685702)) (node (lf 16174686381) (lf 16980353243) (lf 6567788562548890320904) (lf 16174686381)) (node (lf 16845889723) (lf 16846332147) (lf 6125057700878335901710) (lf 16845889723))) (node (node (lf 152835740385304) (lf 14832738507) (lf 3293455) (lf 7305658335394219212826)) (node (lf 92919941079177) (lf 7986667591) (lf 6641539518842936737816) (lf 9076861044835752968266)) (node (lf 1089973376620322962) (lf 14966972575) (lf 129751499767816) (lf 1089973376620322962)) (node (lf 12819325111) (lf 1117027414004367540) (lf 90170288537626) (lf 12819325111)))) (node (node (node (lf 1122313) (lf 1736908) (lf 136905775554745) (lf 127554489745446)) (node (lf 981886983952629915) (lf 122609439662223) (lf 3350935) (lf 9076707901557701165092)) (node (lf 1523886) (lf 16711885001) (lf 9298276005921082507318) (lf 1523886)) (node (lf 101717107957927) (lf 1621361843598065704) (lf 135249326424076) (lf 101717107957927))) (node (node (lf 1216014782356914191) (lf 14027399367) (lf 1144052860663513274) (lf 115462009143366)) (node (lf 1351717) (lf 16174948497) (lf 3391829) (lf 7453376416366379712562)) (node (lf 97318524477583) (lf 138003676356811) (lf 91268592222216) (lf 97318524477583)) (node (lf 16711622837) (lf 13429788191944845393964) (lf 137448349712396) (lf 16711622837))) (node (node (lf 936828446616682632) (lf 1486246156383649867) (lf 1720444884831944766) (lf 134154512400466)) (node (lf 1035927981531660455) (lf 14564368595) (lf 3252619) (lf 127556637229126)) (node (lf 1466419) (lf 14832803997) (lf 8560090965708674318344) (lf 1466419)) (node (lf 16845856923) (lf 16577880275) (lf 9002758783581515202574) (lf 16845856923))) (node (node (lf 1261056277933662216) (lf 15906513101) (lf 3326231) (lf 8707809043382299934746)) (node (lf 128105521160359) (lf 122609976631495) (lf 7895918118056491204636) (lf 8707908153360427843666)) (node (lf 101716973740197) (lf 1827033) (lf 137448081276936) (lf 101716973740197)) (node (lf 12819292335) (lf 1684415537855774774) (lf 127553684439066) (lf 12819292335))))) (node (node (node (node (lf 1196166) (lf 17114325151) (lf 140204310323383) (lf 97867541135396)) (node (lf 50029859676187) (lf 8707854109071898132620) (lf 3178789) (lf 9224434971037418749978)) (node (lf 128105521160329) (lf 1108007568621101266) (lf 8043555122140730982430) (lf 135255768875116)) (node (lf 134702591025317) (lf 122060556402896) (lf 84671790792716) (lf 134702591025317))) (node (node (lf 900812294652502150) (lf 118211393167559) (lf 1121531562716496056) (lf 137450094542886)) (node (lf 120958896808090) (lf 999913480378695822) (lf 3342663) (lf 7305712385186817523750)) (node (lf 12684992677) (lf 50033349713947) (lf 7748263089678137262088) (lf 12684992677)) (node (lf 135802505322663) (lf 132506789159081) (lf 7453286323483111211020) (lf 135802505322663))) (node (node (lf 113810124955783) (lf 119310502125705) (lf 68727732084845) (lf 135253218738246)) (node (lf 11544101029) (lf 120410953392339) (lf 3195235) (lf 9076743938051301589042)) (node (lf 855780697969049742) (lf 138003407790235) (lf 127552476479496) (lf 855780697969049742)) (node (lf 12685107379) (lf 131957301805228) (lf 108861181181966) (lf 12685107379))) (node (node (lf 14161240211) (lf 119860593524939) (lf 140204243140798) (lf 1933420)) (node (lf 31338833174565) (lf 16443449557) (lf 3219847) (lf 135253218738246)) (node (lf 133602945179827) (lf 14967070927) (lf 8707754990291166740488) (lf 133602945179827)) (node (lf 16980091067) (lf 2007157) (lf 9224173755661961019406) (lf 16980091067)))) (node (node (node (lf 9597689991) (lf 1548473) (lf 9372063017957968232630) (lf 1343524)) (node (lf 102814874558611) (lf 52232104501263) (lf 3260711) (lf 91270471270436)) (node (lf 8560118009301034123400) (lf 14564384981) (lf 7896134291938117009438) (lf 8560118009301034123400)) (node (lf 1098981675319574692) (lf 16577798375) (lf 108861046964236) (lf 1098981675319574692))) (node (node (lf 112711552868493) (lf 127008023109831) (lf 69827377979451) (lf 127555295051826)) (node (lf 122606218076303) (lf 16174948559) (lf 3293515) (lf 115459861659686)) (node (lf 15906349229) (lf 121510733439179) (lf 9224002615577585745928) (lf 15906349229)) (node (lf 1107989974220161190) (lf 1080992019110232232) (lf 8560199054298754662412) (lf 1107989974220161190))) (node (node (lf 927837190414786694) (lf 15638143177) (lf 139104664527037) (lf 1654858)) (node (lf 161631296618535) (lf 981902380739747986) (lf 3342691) (lf 137450899849266)) (node (lf 16174686383) (lf 6241869909) (lf 135249057988616) (lf 16174686383)) (node (lf 12819325107) (lf 132506990543024) (lf 129751902421006) (lf 12819325107))) (node (node (lf 5838725145) (lf 1679437) (lf 3350935) (lf 2048122)) (node (lf 57727112224777) (lf 65426781003847) (lf 3416479) (lf 9224317903835385970762)) (node (lf 1089973376620331187) (lf 17114587351) (lf 111059801817096) (lf 1089973376620331187)) (node (lf 12684992669) (lf 139104664330421) (lf 9224434964440348983310) (lf 12684992669)))) (node (node (node (lf 13355835527) (lf 14228750536) (lf 66528440393833) (lf 108862791794726)) (node (lf 120409073901723) (lf 122609439695047) (lf 3277107) (lf 7748542328248197529636)) (node (lf 12483674284) (lf 14564368585) (lf 9371873817837565493278) (lf 12483674284)) (node (lf 65424633258023) (lf 16577781927) (lf 129751768203276) (lf 65424633258023))) (node (node (lf 112161729937549) (lf 1035945575462789254) (lf 139105067032763) (lf 135251876560946)) (node (lf 122058542669978) (lf 14027432081) (lf 3277139) (lf 134151559610406)) (node (lf 1433647) (lf 122610245066955) (lf 78074452492296) (lf 1433647)) (node (lf 16711622839) (lf 7315742795) (lf 9224281840953506480140) (lf 16711622839))) (node (node (lf 97316511015049) (lf 1663051) (lf 1139548160517701820) (lf 127557442535506)) (node (lf 100617059360903) (lf 1744981) (lf 3178869) (lf 8707809067571555745862)) (node (lf 11879653521) (lf 14832853149) (lf 9002758780282980319240) (lf 11879653521)) (node (lf 12550824091) (lf 16443662547) (lf 7453223274187839537166) (lf 12550824091))) (node (node (lf 152837888065560) (lf 15906480331) (lf 3211543) (lf 7453376403172240179226)) (node (lf 128104447402149) (lf 119311441748167) (lf 6715425574329711493144) (lf 135253487173706)) (node (lf 1482805) (lf 17114587295) (lf 9076861008551869251592) (lf 1482805)) (node (lf 12819325103) (lf 1135041812513849524) (lf 91269800181786) (lf 12819325103)))) (node (node (node (lf 92918464454791) (lf 1630279) (lf 136905775456473) (lf 129753513033766)) (node (lf 981886983818403986) (lf 999913480378728646) (lf 3211591) (lf 9224281854147646013476)) (node (lf 1417261) (lf 14564270233) (lf 76974940848136) (lf 1417261)) (node (lf 135802102669479) (lf 136905372803303) (lf 137448349712396) (lf 135802102669479))) (node (node (lf 1216014783430770703) (lf 14564270279) (lf 1144052860663316666) (lf 127556637229126)) (node (lf 3557105701) (lf 1728595) (lf 3391835) (lf 111062620389426)) (node (lf 12819226791) (lf 122610245001371) (lf 97865662087176) (lf 12819226791)) (node (lf 12416524441) (lf 132507057627309) (lf 9224479999337111142412) (lf 12416524441))) (node (node (lf 936845489248256140) (lf 1486246157188956235) (lf 140204578889919) (lf 135254024044626)) (node (lf 1035923583082487942) (lf 134704738771155) (lf 3277175) (lf 129755660517446)) (node (lf 168228903354419) (lf 16980353229) (lf 97865662087176) (lf 168228903354419)) (node (lf 9224227824150620029082) (lf 16577880243) (lf 9076545759876487626766) (lf 9224227824150620029082))) (node (node (lf 12349284488) (lf 14027432077) (lf 3408153) (lf 115459056353306)) (node (lf 128104447402121) (lf 135804653068499) (lf 6862963500321660567580) (lf 129756465823826)) (node (lf 134702591025331) (lf 1827025) (lf 9224479997138087886856) (lf 134702591025331)) (node (lf 12819292319) (lf 140204444672231) (lf 1261594) (lf 12819292319))))) (node (node (node (node (lf 106505) (lf 1564861) (lf 140204310192311) (lf 108862657576996)) (node (lf 50031738724379) (lf 1695823) (lf 3162407) (lf 137449289236506)) (node (lf 8560118009301034123428) (lf 1108007568621101254) (lf 6715425577628246376478) (lf 137454792163436)) (node (lf 846777897163571364) (lf 2900074) (lf 90169349013516) (lf 846777897163571364))) (node (node (lf 900812294652559497) (lf 127007486189767) (lf 1121530463204868280) (lf 108863597101106)) (node (lf 120958896808076) (lf 999912930287337614) (lf 3195211) (lf 97867675353126)) (node (lf 11611185293) (lf 67626072694811) (lf 8559919828922833928200) (lf 11611185293)) (node (lf 1107989974287311026) (lf 136904835670185) (lf 8560090967907697573900) (lf 1107989974287311026))) (node (node (lf 113811198828687) (lf 128106595147913) (lf 139105067245805) (lf 115462277578826)) (node (lf 12080971941) (lf 118211795902611) (lf 3228003) (lf 127555295051826)) (node (lf 11879702701) (lf 9224371956933029675210) (lf 129751499767816) (lf 11879702701)) (node (lf 138001394393267) (lf 138554371571884) (lf 111060204470286) (lf 138001394393267))) (node (node (lf 14161436819) (lf 13826097355) (lf 3219847) (lf 134156257230956)) (node (lf 22542605918217) (lf 16443482325) (lf 3244411) (lf 9076897071433748742214)) (node (lf 133602810945683) (lf 17114587355) (lf 9076689871766028861448) (lf 133602810945683)) (node (lf 12685058221) (lf 1675407238955171892) (lf 8707773007988211138574) (lf 12685058221)))) (node (node (node (lf 11208302727) (lf 1548465) (lf 9150697582724241866934) (lf 135250937036836)) (node (lf 120407060603027) (lf 114912858300615) (lf 3309863) (lf 9224119724561060380708)) (node (lf 8560118009301034107016) (lf 14564384969) (lf 8043708244528061857822) (lf 8560118009301034107016)) (node (lf 1098981675520925860) (lf 15638257863) (lf 111060070252556) (lf 1098981675520925860))) (node (node (lf 112711552966797) (lf 1035945575865450695) (lf 13946297033705294348346) (lf 129754318340146)) (node (lf 122608365592731) (lf 14027448465) (lf 3342667) (lf 9076743931454231822374)) (node (lf 15906218125) (lf 138003542139091) (lf 78074452492296) (lf 15906218125)) (node (lf 12416639157) (lf 1117020816129196200) (lf 111060070252556) (lf 12416639157))) (node (node (lf 927837191354310790) (lf 14564270217) (lf 1139548161054703836) (lf 134153975529546)) (node (lf 161631833489447) (lf 1089988771796639890) (lf 3211625) (lf 7748542346939895201862)) (node (lf 11879686313) (lf 14832853205) (lf 137448081276936) (lf 11879686313)) (node (lf 138001528610995) (lf 132506722107568) (lf 1163278) (lf 138001528610995))) (node (node (lf 5838921753) (lf 59928551710733) (lf 3547567) (lf 137455329034356)) (node (lf 97318121824421) (lf 5839151175) (lf 3539327) (lf 8707908148962381332554)) (node (lf 1089971177462849682) (lf 14967038111) (lf 9076707886164538376200) (lf 1089971177462849682)) (node (lf 16980091053) (lf 1135043461982863572) (lf 137448483930126) (lf 16980091053)))) (node (node (node (lf 13356032135) (lf 1671368) (lf 136905775554793) (lf 111061815083046)) (node (lf 837756402579759250) (lf 113813078204559) (lf 3309875) (lf 8560199067492894195748)) (node (lf 1425580) (lf 16711885013) (lf 8043618180232095678508) (lf 1425580)) (node (lf 7986405427) (lf 15503777959) (lf 1146892) (lf 7986405427))) (node (node (lf 918828892453732493) (lf 1035945575865442438) (lf 140204578660539) (lf 137450899849266)) (node (lf 999903581552459918) (lf 16174948553) (lf 3293523) (lf 135251071254566)) (node (lf 11879702695) (lf 138003676356819) (lf 9076437670186895654920) (lf 11879702695)) (node (lf 12416622761) (lf 8255266891) (lf 129751768203276) (lf 12416622761))) (node (node (lf 114908697059465) (lf 58829979639883) (lf 1139544861982818492) (lf 129756465823826)) (node (lf 127005875364007) (lf 64327403610195) (lf 3277173) (lf 9002956972751445442630)) (node (lf 16174686377) (lf 14832804045) (lf 9224119709167897591816) (lf 16174686377)) (node (lf 16845856947) (lf 16443662515) (lf 6567788565847425204238) (lf 16845856947))) (node (node (lf 152837888065566) (lf 13758980237) (lf 3277079) (lf 7748524308352129875994)) (node (lf 128104984289447) (lf 135804250415315) (lf 7896017195049270280216) (lf 137452510462026)) (node (lf 31339638579237) (lf 1585318752055656528) (lf 9224434961141814099976) (lf 31339638579237)) (node (lf 12819325087) (lf 69827109511223) (lf 108861986488346) (lf 12819325087)))) (node (node (node (lf 756688309946753158) (lf 179225630408775) (lf 136905775456441) (lf 1359910)) (node (lf 981886983952621714) (lf 8191291231262545068174) (lf 3227975) (lf 129753378816036)) (node (lf 59926403915789) (lf 1794139) (lf 6567671468958578475016) (lf 59926403915789)) (node (lf 105015642841255) (lf 132506789404841) (lf 6567788564747913576460) (lf 105015642841255))) (node (node (lf 96216999387271) (lf 15638012103) (lf 1135045111048782010) (lf 129755660517446)) (node (lf 1315079681447624741) (lf 185823237144659) (lf 3318163) (lf 9002920932959310135346)) (node (lf 11745419407) (lf 138003407855819) (lf 108860778528776) (lf 11745419407)) (node (lf 16711622825) (lf 139104127393965) (lf 90169483231246) (lf 16711622825))) (node (node (lf 936845489248256136) (lf 1486246157188972619) (lf 140204511772894) (lf 129757942218856)) (node (lf 1035927981128999046) (lf 14832804051) (lf 3309943) (lf 9076861042636729712710)) (node (lf 168229171789875) (lf 14832738461) (lf 9002812823478508863496) (lf 168229171789875)) (node (lf 12685107381) (lf 16846315731) (lf 9224119712466432475150) (lf 12685107381))) (node (node (lf 14497022105) (lf 15906611405) (lf 3522841) (lf 9076743924857162055706)) (node (lf 97318121808009) (lf 135804116164807) (lf 8043555121041219354652) (lf 9003074072938827055186)) (node (lf 103915996995749) (lf 1810649) (lf 78074720927756) (lf 103915996995749)) (node (lf 17114325175) (lf 136905775440087) (lf 134150754304026) (lf 17114325175))))) (node (node (node (node (lf 303113) (lf 1564857) (lf 9372063017957968363734) (lf 115459727441956)) (node (lf 50031738740763) (lf 44535523106831) (lf 3211559) (lf 9076897047244492931098)) (node (lf 8560081976655523119240) (lf 5973385289) (lf 7896017198347805163550) (lf 9224480052113669275756)) (node (lf 1098981675520925874) (lf 1990887) (lf 91268860657676) (lf 1098981675520925874))) (node (node (lf 1155085) (lf 127008023060679) (lf 2056315) (lf 111062620389426)) (node (lf 1302559) (lf 14027448525) (lf 3244363) (lf 8560181054193896308774)) (node (lf 15906218149) (lf 67626072629275) (lf 76974940848136) (lf 15906218149)) (node (lf 1107986675685277862) (lf 1117024664621465800) (lf 97865930522636) (lf 1107986675685277862))) (node (node (lf 783713206245908614) (lf 15638077641) (lf 139105067245789) (lf 127556905664586)) (node (lf 12081004709) (lf 120410819158163) (lf 3260771) (lf 129754318340146)) (node (lf 11879702697) (lf 8191345281055680184474) (lf 1114120) (lf 11879702697)) (node (lf 12685107355) (lf 1135039063399170220) (lf 115458251046926) (lf 12685107355))) (node (node (lf 115460667555987) (lf 14631403723) (lf 3252619) (lf 1998964)) (node (lf 57727112241189) (lf 1098999269854716114) (lf 3277179) (lf 9224480031222948347974)) (node (lf 102816619585683) (lf 14967070879) (lf 7748542312855034740744) (lf 102816619585683)) (node (lf 12685058205) (lf 139104664576213) (lf 9224281842053018107918) (lf 12685058205)))) (node (node (node (lf 13355786375) (lf 1515697) (lf 9372063017957162926262) (lf 137449960325156)) (node (lf 120409073885339) (lf 114912858300559) (lf 3326247) (lf 7748434241857140441124)) (node (lf 12550791341) (lf 16711885015) (lf 9150512888952648220702) (lf 12550791341)) (node (lf 1499191) (lf 15638257831) (lf 115458116829196) (lf 1499191))) (node (node (lf 94568470151309) (lf 963883583378350214) (lf 13946306040904549089338) (lf 1458226)) (node (lf 104464276209806) (lf 14027432137) (lf 3195219) (lf 127554489745446)) (node (lf 130304007577765) (lf 121510733439131) (lf 6124958618387998687240) (lf 130304007577765)) (node (lf 12416639145) (lf 1117024664621220008) (lf 9002920912068589207564) (lf 12416639145))) (node (node (lf 1187857) (lf 15638012041) (lf 1139548161054703804) (lf 135253487173706)) (node (lf 161631833538599) (lf 1089990970819895442) (lf 3178861) (lf 8707773038774536716358)) (node (lf 11879686289) (lf 14832853197) (lf 6125057697579801018376) (lf 11879686289)) (node (lf 12819325083) (lf 16577896691) (lf 134149948997646) (lf 12819325083))) (node (node (lf 5838921759) (lf 14027432139) (lf 3244303) (lf 137455463252086)) (node (lf 101716168335525) (lf 7986667603) (lf 7895918111459421437968) (lf 129755928952906)) (node (lf 1089973376486105234) (lf 17114587343) (lf 8707908112678497615880) (lf 1089973376486105234)) (node (lf 8523341855) (lf 1135043461982863540) (lf 9224480000436622770190) (lf 8523341855)))) (node (node (node (lf 891803995215036551) (lf 1736904) (lf 136905775554777) (lf 115459861659686)) (node (lf 981871590655615122) (lf 122609439694991) (lf 3326259) (lf 111061680865316)) (node (lf 1523884) (lf 14564368537) (lf 7896026217641687826484) (lf 1523884)) (node (lf 7986405415) (lf 1108013067185733798) (lf 134149814779916) (lf 7986405415))) (node (node (lf 112161730035853) (lf 1646665) (lf 1144052860663513306) (lf 111063962566726)) (node (lf 122058542669966) (lf 14027399313) (lf 3342675) (lf 137450094542886)) (node (lf 11879702671) (lf 122610245066907) (lf 90169080578056) (lf 11879702671)) (node (lf 12416622745) (lf 1941613) (lf 135249326424076) (lf 12416622745))) (node (node (lf 114908697043081) (lf 1486237360290627659) (lf 2089087) (lf 1720402)) (node (lf 819750800968704134) (lf 1531287651155116117) (lf 3211639) (lf 9224317901636362715206)) (node (lf 16174686353) (lf 16980353237) (lf 7305712368694143107080) (lf 16174686353)) (node (lf 138001260109979) (lf 16846348531) (lf 8707610878401625505806) (lf 138001260109979))) (node (node (lf 1253401) (lf 130305886871693) (lf 3293463) (lf 9224263834251578359834)) (node (lf 101716168335497) (lf 135804250415303) (lf 6346391615862070296604) (lf 9224480033421971603530)) (node (lf 64324987412517) (lf 1827037) (lf 135249057988616) (lf 64324987412517)) (node (lf 17114325179) (lf 1684412239320891446) (lf 111061009776666) (lf 17114325179)))) (node (node (node (lf 900803498022609030) (lf 179226167279687) (lf 1121531563521933528) (lf 134151559610406)) (node (lf 1286173) (lf 936862535504150670) (lf 3260743) (lf 135250937036836)) (node (lf 11879686309) (lf 51133398278219) (lf 7305541231908302716936) (lf 11879686309)) (node (lf 135802505322675) (lf 136904835915945) (lf 7453232280287582666764) (lf 135802505322675))) (node (node (lf 113810124972175) (lf 13490512009) (lf 1144052310303523002) (lf 1622086)) (node (lf 99517413531813) (lf 185823505580115) (lf 3408225) (lf 8560235103986494619698)) (node (lf 12819226767) (lf 120410684874907) (lf 111059801817096) (lf 12819226767)) (node (lf 1531963) (lf 138554573168844) (lf 91268994875406) (lf 1531963))) (node (node (lf 936845489248239752) (lf 120410416455883) (lf 1148555360443547838) (lf 1900648)) (node (lf 1035927981531652230) (lf 134705007206611) (lf 3342711) (lf 9224434995226674561094)) (node (lf 168229171806259) (lf 8523603999) (lf 9076599799773481287688) (lf 168229171806259)) (node (lf 12685107373) (lf 16846315699) (lf 8560090969007209201678) (lf 12685107373))) (node (node (lf 1269787) (lf 14832738445) (lf 3277083) (lf 9224317877447106904090)) (node (lf 101716168319113) (lf 135804653068487) (lf 6715371534432717832222) (lf 137453047332946)) (node (lf 134702859460787) (lf 1810641) (lf 6124958620587021942796) (lf 134702859460787)) (node (lf 12819226783) (lf 136905775308983) (lf 135250265948186) (lf 12819226783))))))
set_option maxRecDepth 524288 in
private def p14565 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3c443c487b84ee099243cc00d01b521de005802090eb0d341a44873802a037a438c23b042d21be1ee834100c60b3a436c04d009221ae0a4805e90d30bbc15e483d8202091441e80c30462054440e486783260332432c21905a60f92431c34100c62082060c0c1041a083c0c3486183d2061a42fc0b3009921760f281450421216e07880c290b3104c1cc48578326056a42ac31700f9214e0a883ca90a305cc062481f83260334070881e898b13141c284a709420872427c1010189213617587e4903f207c0624847871e211a408c2ef1021212e175821e90930aac118484781e6036a422c1b50215210e2628385094e1cfc12c82bd050a0ba41174841830205b212ec323098a0e14253873f04b9060e0c180c4907f0acc3dd483d820209141d5483b80ca05c241cc3dd059e0b341798334906f10f421c81fd0f7120d621f843703c61152419c0fb00451f9e032816e843b0a2410e41ab85920ba43f341a78356081c0d34831837e1caa417c2e1042d20b607480cc90570b7410c47e985ba1fa2414c1bd08410cd619683350705209e11e8214904b10f422a820508c5133e26784c090470b8410c482187ba0b4240fc17302b5207615583ca9037136415f445788ae0fe240cc0070a79205e0ca87fe902b093c10b481385a60afa408c19700e9203e11f8216901b08e4118480b871a08f41184809871a2022270c197019d126626d849889bb138426e4809847a08ca3f2c7130fca085c16987f4900f1c4c10f4805842e0854185880386aa0e0a400c30f08411ffe0bb815a8ffb08dc3fdc2d3042d1fe618e825a8fef09ac16982188feb13841c247f3842a086411b82d3043e126e24d82bc8fe306bc0d247ef830603bc06247ed850a1c3a3f5c2b300b91fa613f82188fcf085c3f2c237043d0976268825d05d20a1411a43f788261d5c26b83f689d70f7c0eb84e380c205ba270c73f0579135611f800f003d134e0af84ad892e12b2268c323058112f6144822089330fe41608457063a10fa24bc499092d11e624c8478890312f42404477897a11da25dc4eb0975133626884d488ff134423f44c989c6133225fc4e109a50e16264838486eb12fc1ba408d86a602323f1c193090d1f6607387be898f004c11a44c380a200ca249c0510091121e1c284c3098e138c26884870926033405d815a854b0bac3ec429f854a0dec14f47e1826604623efc27304c91f7609e801100991f6e1ec83888fb30c843a3471585da1c520b3c13d0e9604640b3878a8faf0f741c447d5825a045a3a5c13d0022037a10ec21d0e9609ac12c47d387c20e2201dc03b019d11c625e84708fa30bc411047cf801e000a3e6c27504c91f2e00680028f93104c1fb47c7867e09a226dc4d109b5139e26884e68f8b0c7416047c3876a1c6a3a4c3230e9113961da832704b910be217846788ce1392232c13308c91f0624682ed09691ce639c82c0896b12f425a82c08f7f1cd406645158e9e033a265c4cb0709020e04185148f7b0c9c1da871c87cf0f9c1c447bb829e016a3dcc36508c51ede157834f07051ed615b805a81170fac1ab8450807b00f404547b387b61ec603282d08f5f0f5c3d047ad86ee0dec14147ab861a0da43d4c2a907051e9e1078207072a050a3d2c31100f91e8e09e81188f430e2c1c4479f80c2000a3cec23f04291e6e0e981708f3308fc0114797879e0e223cac29504d11e4e11f80208f23049406144d789c6135a3c7c1c109211e3612782148e271c4c1c244c189820e12387c3850e1e09623c5c011000511f608080c288db11b423e474d87be075c0308170891f123c3a6821e8f13018c001478786de0e0a045c08b0005079e1538214811b079c04680a28e7b0c4c10c429d85520d8c3c2829d0e7a0c4c1c14785869a0d3c10c429d85520a741c14783871e037a05fc0bf02191e0605f8110853b08ec14e440f828e0442205c40b070e103a3bfc1910c4112e627584b88efb097c1a3447389c611ca3bdc13b02311de60e88118839b07340ce83df02e11dde0f881188eeb0e941f6477387ae0e223b8c3d107111dbe144821c8edb0d6c22a476b802a000a3a2c74508e51da61ca83888ecf07d40574017802e000a3b2c745090d136625384b0891300142c4446f87220e2201dc03b09121364237476385fa0b423b0c1d5023111a6044847f08d212a412e475f847a08b23aec125005d1d6e1ed8388899f138426747598e6a032a3abc4c307091d56032858e8ea7122c23ac4d108e91d460328002894312f425044a5894a0872235c46b091d1d3e24782210e9b11ac251446588ca033a3a5c23704291d26175874784420b0424dc49b0e8b138c25744a789b2129a3a1c3df07111d0613a82188e7f12f425a473d84be086239cc73907091cee1c282bf0e73131c259c4d109651cde11e83a68e6b0e1424384e309851cce13983be8e6312d425e84948e4b064c248c3850e4a057a232c48708ca12440af472f8e1a1242396c15b0922119424380cc8e57064c0af4729898e0e12241c4e109051c9e39283848e1f1c3c2534725898e1c8e26884928e430144005804a8e3f09ac38e471b8e360972255c4bd09551c7612d871b88ce129a252c71109491c660cb80cc8e2f002c0014715870a0884389c4c30e23138c24d446788ce131626283848e1f1364262470d89c6121a385c3930811) (q (ReplayFast.packedGroup 6 0x36a27ac00d106513ce0f080a289e3065439341b184d2257445e40b1801a0372035c5170a0a01ac279406d86ce02c2034c06d0a0e01a427a406f836201f2036c06f00da13c24c7c1ff016d0ab61008460806b0d8c01a82ad0545262e032898a931b0c8c12d498b834205b24c4c06502d9261e0ea87d4930b0d341aa8266930708843e2c2850f8a09a24bcc1d50fcd140e19e88a70a0609a2122c00f048a08ca0adc17702b5138e0e984e28bd7076421f45e78fc2057a2f2c5e7076a0ec42f245e78bce0ecc2f5496986420ed439d47e1819e06fc3f0408f8252023a0d4c1af0351133e07884ce920307cc480494f854e25e246fc273129d234e09d88d291632594458487391be21ca4a2c38b12890ea61c583a88f6300444b4410987c21ec2083c109041e041a4c0c24b12a122e6093890285870d84161489d87aa22e23ccc1d3113910d6007879883d707dc21a402d83d600b24b3c31512cd23be1ca88ee92830e344a0488f872a223a466c0651199117e0fb845e91530d6c454483b87c220ea3f3c3e10fcd25fe09380c69237037406f80ef01da246a4bec01f037706ec03e497b83da0d5c2294979855208520d4c1f9035125de178821e89730d44228443183c610c4228447b84de08541548264886b10d41b2846085af01e416b84b908f50e861d083cc92eb049c0894973898212fc1f248e5887a10ec1eb88e48ec70f643b1497184ee099a4a2c415074d0ea620a83a889b3136412d488d86421c723d9c3b112890d7e175888c83df0d7c0f7440587b601940b884050f6525be13a87cd04ce24cc14e821492db06b40d4496b828a04c21a9c353014522ce1a988b292d304f406d402d805a23fa4b3c1b907d210924b2c14f00bd0b9617182e50705258e139826692c308cc154823492bf07940c24071815201c24aec267054e09a24adc3d1088a10f24acc34f0505221e11f888692af06041ea83f2826f04fc09b821092ab0fb40dc83f292a701840b781ad02e1237613a8262807b04b444287d5050200cc01e8036917f07c406388dd0189140e15383dd0a060f7441088bf059d254616c8216929f1f7c1b18266929b08140e88915121d252e1c6823d075525260c080c4928f10541f7494588860ee24a1c415075923ae0da81ad01b9228e07f8211024623ac08b40a5869a0d844514095812a0d4c0524941848a003c118493f8046007449ec30d056e0e0a46cc1af028e034408540b580ca0f8405a876702e102d61f0806503f6236405a836705a124ee19282be927309d410a416582ca031a49bc37706fe0a8249ac1fd06d61014231408b83d2022a499c29504c924c6111892f921208541aa8216909323cc42483cc925b0e4c3b9492b85da0af2494c14f0185249e15b805c924b0d8c151492381ba07e40d6885c899f003426781b701891ed60928116899f00743da84ce86e7113c22a837706a2118c21f420384060dcc05a492186a2114a48fc45307e5043e08f810e923b045c08c8123023e246e09d8210821f048c1c780f3021e03640f880c5035a084248bc125122d246609383c2907b0e34080800f0186049c41e4917822a045c284890088bf0d9421a845e922b08040fb811892270c6418a82168eef07e43bb491184022392487c43b087e0f4422a47a98f520992486c3610706242e186830b042d24263d58369042e0c2c1c147a98432099c10a831306c60d343d4490784ca09a411882350f6f0d843db4901824a1e4447a8901018d240e08b81150186031c47d81dd120524060ee8900920b045c08a890383e624060a3821091ff0d7405248fd86b2029247dc0c7036a030a47cc0ff018523de07f80c491eb04943c881b5018d232600a88c891e70ad41e648f181e2030c0f280c491df005411a48ed8246045a475c1dd018d23a615382a091cf0dbc23048e586de118a07bc00d01ee035a439c39510e5238e08c81df022921e607d88788f6f0c343db44d989b20b02470c12b011f072408b4035825a1f5401a81e1011e028a46fc395002a046406d811503e223760d788d491b7046446a811491b307ec46bc36d016d23560a681df0421234e3bb80d691a3004409e8046919f12dc15e48cd87c20b32465c3c1078607a41ad845082970aac0a583cc91930e5411848c7878a0f04462c2b10799230e1b680b0918301d41108479094522fe18588bd86d20e0a45dc3df02dd024e0fa8367012602ca45cc18102d522de1ef816c916b01442618031116707ac05148b180be22be0a48114915b0c3c21142c386160b0c18148ab823204540ef814f026122a60f683bd08a5229e19e8266914b0a0410a4509822a07cc08b4503869e0d54167418b806e00c40a7805c8313062c105818887930f341e4814b0a03048408a44f7835e084222cc0a9032a14220f7c1ef08b1021627b8503010a1402451c2c3068d2286028801e913f076408b415b8322056a233c44308ce10b244ec0610139226e07383b30eb12266193871c912f005406e48958e46056a449c0a702660132448c3b30e1d09661448258911f005411944cf801a03c401143b9899e0ee2446c1930a291e4e00787929117039c065488983b21f52428c0e110a1126e24d8220910f003c1194885825a0452441c0130f11220619082c08e4f1c9c0ad487f83b20462252c1d302310e663ab84c907310966252825890fb) (ReplayFast.packedGroup 6 0xacc1dd4a2183ba07cc1084897802a0e5406d8897018a030c4e6c1f913990a763ef8963053a22ea50fc2d9070523964d5834303b223923bdc903024603b43bd86cb04212876154825094370a741334a1984ea1ea250bc19705e201ca4f7c2e113dd08361068205028604423bfc0450232238c0ed4553832a1dfa2a7c5510aa605dc2a740e98c0203a43044a1581ce14e2509c33104cd079e1b1834d05b20a641c1829d03cd28461c382cc941f0a9c1238214932b0b344ca82d093cf0f4c17089e086430c8438d49658002012a457c23904de0852449c013045e279c134415182a223ca27ac2950fbd13661da832109b102c6408889309c101be058806f09e9115e22b843e877700ac4b243ab8186031410a821707760eac1d7838b062a0fa40dc8420825f04bc0aa80c28f77016c3dd88ae8eb70e4c3ad475f871a1d7a27cc3dd059113be1638218805313bc01484f8941b049c0614a0b87be07540b849ff83aa20ea494c3b30ddd02f607380bc891f123c06748bb84e60852420c23d042d1ee61c8875a82170534085470b87aa2102366c35505cd1b2e077817901890c0e1b483028cef244c211467581fa24a401244cd818a2354063444f834213344c5435786ca042206cc39301b10cb62278455065a0d5c501467388c61ee41b5810880df0c5c03744bb87b61c2c4ff830f04ed07160e288ba86eb0dd433986cb0d990dd61ba86d7064e19d21bac323064219da194c37509760ca2504c1250221281e08f80fd018527c61ea818113e128161ac82e68a2f06b428b406b835a1d1c419876080d301a4035477b83961dea501c3e100ca0b3a0d8c985036128061a7825f069127fe1ed81a1072610424b6c83b12da1f9a4fec061016527ee1be830493e7048c0be80c681db03b44f949b5808e26d4025498987c226224fcc01101ad27de15c83cc81470d6405149f5841a028a4f9c11f018527c645f816e93df0f4c00089e193c20b324f6c319083d27ae1e982e1059927a61c38267059e0b441aa81b1861606c24f3c34d06160d841c149e193c2085a4f2c95d0f0e09a24f1c7b704e21eac13449e184321edc16749df828a277a2f5c5eb13551e5e1c8879693870f744e148a381fa228a0a0c00d028105961c38164835303540d44847801a211a267c20f099d262e1ec898a848b0e34122487780a221da4efc09d03fe050a0ddc2890375248e00a8395108d236e0c887f1824e1cb6063872d018507c63a587b10f46037c0f887f090a70644491419b888a10da06fc393002204f40cd80de81f70ad442940b1871e03ec05840f9871e03e206fc7b1027a037c46d44c7852a131a4a3c3cf128d277622283c4903f049c22283c0834711ac40f40f9827a1e8c3d8811503a203e446a414191e203c442d811f13b9037e0d1814101bd22f615888bc93bb234c1084971875a22f60aa83ca89cf0bac15e40f3871e03ca220c3b1117910b639184e702ba11042164035806a25c24edc3db0f41233e17788ce8d970c9436845eb8bd621fa0e3c3b50d9504ae09581c7022d067e0cf889c93b30dac22e49bf8e8a0af2463c387088a256c21c88c704121ee24c6c9bf022d1cb60b980e10e591f863f0872a927711141f94731838224ec398872a811302a404446ef8dde0ed4382481b8646206c4c649d786d61182356c191032a1ab24eac9d50c21239e0bb872689db239c203446d88da13b24eac0610be5274e4e7862e93a317fc030863292f70f3c4bd49cf80c217ea4bdc41507e1248e265849111d711ac3f0487d864e096a1f7c3f112f60fba423c8f110fa03c442d80dd018a05140fc88eb042103ce42380f3018a248c06149cd91d6217248dc7351235272e19381c1015211a24e4c1f708c521ce09e8872923706443938851019922b61f983ed02d306e44564165800205a40b2812312351106220817307e5271e1c88772938b07740c34465910a11943ea49c387060cd416f82c893670ecc354429985320a441c1497d9366057a010c97d004124461a182668bd724441a185ea938317d40308624937f0454232c1bf08c91376177819509ba1f224dec269137a0992473c40d03fa239a4dec25f11921edc47742f785ee08ca016c02d013126ee31380650c891ce61d987f486130ecc39c41b38366109216bc3b3099505d6184817505ad26e617684d0936f191403185f6935b02a44d649b586e202ca233c3b108cd179e0c88495891a12542f3472f82b61cbc4d149b38112120424a48a186260c5c45049b1867a09a24d7c2f1032a23024d6c2f100e926ae1a1826888b30bc422c49a985b60b223c7c3b10f1d269e099887e9347039c4d149a589c21d4e3a9881093470644066419b8336037a4d0c4a3096e260a4cfc69d07621a824cec0070a81266e003853e80f70144000807a8e8f075408b41bb85da0c8c3a3407b914206ec010401d80f600724ccc3b10df51db63b6843c8637014418d836700910c6e000831a8e430bb4110449b85da126a18dc0510e42012410fc1ff016501f6176821e80f701ec03e831b0041265e017803306ba028a4cac36310e9264e17488ee932308dc174888e8fd700bc3f5803684ef06e4212403584ee00d443d44cd83ba20ea1f2c4cd07c925ce22183b112e503660d080d8806b0d8c01a837f054522f6221842c906707e442e451783e20842283c0df0fe2))) (q (ReplayFast.packedGroup 6 0x247e1c389c50846082c0dc891e938b0e1c50789c507d9058e1f0806502c52776007822e93af0b64463482b915220ac22949c583d2114a021c2e107a60b2201fc03f0086007a46bc8d7125125b606388fb13891dd63ba88ac927b0be41798951127a08e410a493d85f20bcc4a888b30431098645788c704c106d61f081b4920b018c4b641b5836a058a46ac013009624f411841b5836a070c0e588d5120927261e988ad06b6208a4dfc2e110461fa45118216900309ec10a427f85ba09fa376c239042d1a560dc8800823b1bb434a811d0b55209641a839b104924a61c6823d125126861248382932308f4417486b90462874417485f9046278c417405f8096017c435820910bd263e1c6877092a309c44a8428d84ca0a34133482b83d2031a1a5c82b07050ca61a58328926724cc1a78794930b0b84198497184fa20aa120c38d12c20904119496d867e27a2463c333118d25ae2a580070c191cf630080838012161a040c0850102020a120c24107051036139873d12c608643c2840d05cd23661cc899107ed1b3610b86cd0429228e0d788d9028e07e4451810492cf0dec1bb828308a60ce421f4953839608424a2c0650a051bd617584bc8ddf0f2c37783b10de924d610881370016014e02989b4887704d40e1821082df05bc0b8896d035a08140c6432d87be05c449a843a838b019419681e903890a9614482a4927f0bac4d0493181520bb403a41298252083241fc02b107d0ef60f683bd12d506d60d781b5131123ae3e6828f12610c06186830082db082447540bf817e05b245bc1c5116e0664108493b815226fa058c285016124c63a089390f9a26141898297070524be3a08275058e099a3f0c1930fc10bd616d82f5059120b611d82f304651cd639a882c91d7054c4da451d800e002428e42f784760bda13fc27f042522f6003854686ff13cc1bf805c9037064c39288eb099514de00080510a6e07d402343ad84d6206a1d3c3ad117a0e9a049c2690fba024c3d1492992e20e9a0f9c1f3022d231e195838291270d3c3d68348911b0464047813690f300541ca886d910e08fc42e892f046121764a7880c80830d04020479b835a27c2185c12306151df61da888c8a130a5444944bb834212ea1e3c3c7018d02fe0da80be888f01843cd43cb84a624a20f1c1e3079511161a78930887b0e3c43c43c78186086410a808b07460f1a1fdc44704290d8e0008151871a05421a2c2150716263c4a2841506f625c2154c001009a012415483fb10d50aa600082a910d905260a485090285097e1a7836304be0d140318a0080b3007c1c1831100b601640a9893e87f70acc10a43cd849209e410a43a1866a20821cdc36b1391053621e8365087103a619c8268817f053405f40e5879a0394074433187a2111449d83ed03720cc40f281210422074421c8119040221720aac3c105620552198c3d1071211141e083d107da0e6c1d0843d08720fec19843a183aa0e8222fc34f06c61df21d0c93b07a211141f681dd037206144ee83d1088a0fb41e082b10742030a198c45f118d0a361b18331051a0e0a486c39105fa08b2484ca21066e0e0a202c24d042e0c5c00f43eb8f5209bc138890d121209a20f5c1eb13120f8408488cd13ae10441c5896686c30d84182837d069101ae4ff806b12f105fe0e984a512a6045a0bdc17b02fe08420fec34110de13ac0eb874d07d610ec0fe84050ce51cf6139873d117527de000892f046524861c887da923300940db885492031f54480888491af0c545124537801601444da4447941a0e8c48c43bf856e08521d5c101049e0eaa1b8c38d047a0e9c18a8840843f1114223828282a308f41b840eb888a08544ee8151077d012e024821f009501060ec887f0006027402081ff11ad039607280eb0c31055e0ab89f6886700242c143cd8a86285429b415582aa0f321e5c43312410ae615c8157079528a61bd83810601289e3d5821493db11143b8843907f60fb24a8c26f0705107e4f68951083d24ee1e8893a93af20ec0f5840a83370f440cd440d91be0b9414787de8813103420481f713ad288616882cf11670be416e8382806300c44598032943b0abc1414a0f870e0fc2154c2a9056e01224c7c217128a0ac4172492b832e1efa1b8c2330462283c497430384660c0c118404586e201144c747fb8562201203ec07d046e1fec4954321876a0c824dfc2ef137e20423e4c2b30f39137e1da8289064103763e4807508f2137a05bc38701ba031406d80b701851c2e032870a93e306941028186939b2884063494182f2217210ec4a10956087241bc3df106d145e0ee851692630d8c15383828617047c48a8210848b091440a879d12820c2c1aa8369141e0e0a0f3c23d071a0bf41ec8233045a000442081e705a101be127806f1029223e140878c906f07540b1c16f02c605c2419c3d9059e0b3419582f507050e66209839882c706b408c8833022d05860b08163106d034e0118855042d02de06980d51399026e464888f054e24c204bc097016e026a4ccc9990dfd22461448890836304240d88a0292a701840b7895310b9138e1ef874d00d6138a493c149124d0e860aa83a084470c341118a1c83e7076c0f981148f870c9c3e1470b93e21c2a0efc1df11e7074410843a382aa0e8c4794a258496085a05bc1f5016d288e15783828777) (q (ReplayFast.packedGroup 6 0x1d3a04ec009050e02720ebc4a103ad0276004842710fe1ebc099809d0b610a1e43f82890f5e04cc1af8598813b11540c982eb06be139c160848f050e0a2c183832880e30274003805d002e17ec038832d045a1502196c0410ac101c600b85fb019209140388638813b001c04e832d07360e343b9854a87371ebc2b2432d848a07f63d78642813b06340038455019e14f404e8840819f205404ec2d310d100ee4d382890326033c01d848d014e12ac0ec809d063a095c13580070f1a15020ebc193091a269c06741c5808219120cdc53f0f9e18da020c04110c501c61a08070831b18bc00b84e30bf501c60ec887f13be227a027c95b0736066a01cc7130de9007e431834103fa13ac3a681d7065a06b40c684490389005e02e801707f211bc1ee80650b0218bc325801f05a200c4246898510460b8425084ab0b9609ac0d583b30ff1007e00380010512197c0c880a913461234250847108ee1dbc01c8071046e013c03b801f0a8d160623783f90b02001c32f872f0d0718fc33384c30a8d197631b86470a7e1cbc261864c8b03005c23780650c5d11be02e864b08de16042e6446f8b9a005c03f846f0c83056403345cf8db2271c38045c38b561972237c65708de039c05485c30b9318fc4e3866888df017432580a908de0bbc408874509a111be1fc86c50db21c041ef846e8b871d4c38c43f9802e0fe403285f10012001c31785858b2a151c40a888f03220b8433187ff0ccd0fe602e83f90b9a192c2c0c1bb0cad11b629682450b850fe600b81ef86c618fa071c00102a218da03cc719032e0bc450b80e307f201d403c846d03dd005e00b85cc85a317044d185c88063173c39785c8802f0b4410d80310192005a168c05d0b0200c4003853d045a150c035853b000627bc3978548845b0e341ee81e7047a1a0c17082d906e208b4158882680af11ac24b87e0806317c42c083dd0e221e8432082890012056403f80c90152064446082e9059a0b444f582d9066a161402b827b006119063e7863b00061cbc4f786408f4317c4388858107ba1eac3d086688f57219c14487aa90cf1f3c31f47118c5e01ac2c040dd85e2065c06e45818e2216042e34857832227922c0c7110b02001c29645818e22002402e88570b8a0c8c2c087f307661c7a3f9c7f30b95215e38887cf0b8520d61d984c48e231c4432b47ab815226ba388c711037617c22d7c0070a95115625b8497095e1c3443380bb10ad0d4621c835108a916ae1d984868b47168c2d5872f0b5d1c46003863f0f9e151a2f8c05d0c9510ce1c58942875b1e7440782d307590ef61ee833d114e09a4388827105921eac10b405d80ba23ac3c3805d877a10cc02e85f08a2b064417685148867017421983bd922209cc13883bc83ef07dc41a43bd8686244443f889f129a0ef4472450191c2084409b8500851b03a41464339870a1cfc25082eb1305017602e860a829300ac0a4405d90be23ac42f807f04ea1f344a78267142600c419c818b13ea017242fc0090b291ff625b84a30e9f1ff4273471184de0d54139833d0e2105260a48114851b2544146433984ea099c50983390e9e24e242cc0090b1520a611b88588807100c0b547b185de12623c3c93904ea286c3e64779926a04dc3bc40e9852603a2115c387067a1e1c134895d04560a4c4e1478785e626a23b6c85f008507de231820503ee1db2153c2a7060a278a0bdc38701aa04ec0bd816a81d70a040754499832e1384245838709661262261c2e1101d07ce45481f2889f06cc49b8786835f2324181836907020a820d2c7b10e9606bc3bb81a4887700443a8441d8502130a190c9910aad05c60ca88e681eb0c844c9888081b301940d0844f107605c40e5841d042210ec07a80d89027068450547f7838a25e40b089fe8e3f1cec169871f04311df610b82e300f50bd61ec837d06f20d2417a43658aae0bf41ec8763059a0b6443a83650365106e18980208813106c366417187b610240b8442d8966204c21647378efa1fdc4b4437192961cdc1b888289073003c43646838dda20e22abc8dd088912d61da83b30d0508ce00985570465095612a84b48fff1ffc40149e587661efa3ffc7230ffd026e04d82148fe70bb43f9430194520c0440247f385021fca4c9c285132521963d9844304d6219217fc391047e003c17f485d8722000417fc23310ba0bfc402484b87020a0a3fec7fd109507ae08481eb107526861ec87a0932b27bc3a847d3872a1f4a222c9ef0086208c41684450469237617e82f905e60b844e486ed0705155e2ab8230917f0a6411748bb802a03ca419c989117e1f9a401c3b30e511d3e12689a086270c5c189801e8e230f7414182e105b2279441a42a7854e200a2c2c5850b2216242c3872f0b2d155e1798298882306442ab40cd83221d3c0664221850222d2058c2ef00021c44239870d01620882203c127022d0f1e09383c68367101c0d98410859f0f644198333059d1cce0fb8460856b0ad445d44b9838205720f6c73312c607b41e143bf85ba237425c89d7077e00c225cc2dd0971237619f84b98212289c46e434b83ca0634107813083db07b425c42618696098206dca1101b524261bb837905cd0e864638266845b0b7445983a112122654116434b85b208ec1094261915e0984149834a858f0b1c10b49e986aa287a4f1c33509f1) (ReplayFast.packedGroup 6 0x22b41648785123d0aae092872c8543094c1da85e511b6178a145c5df032e1cd2085c0c50216031a0aac12707f605545064279876a1c2212ac3e1014d07f603a855683d30ed435041d7876a17b2065c0cb03ae07f40f4875e84830ecc1da870683d30aac05e417f86fa0de4179824082c306640ce817f042207a40b041c381da08440be81c30fcd02560e9879913e60252123c279042508b60768015072a049c1c4884907820f0c1ad843111da11420bdc2d90741032e49e80ca81b304d40bd409f871e0362040c09f010107f61c088d683db0b844e4416d84e607b20a3c14702d907be1b1822c83af0e341b841c584de0862068c0d1114506d616c88b283370d6c415417f839a22da00fc061003d040e03281b481d709c410c40e387220bda067c3b510f9005e05c8016819b070426984e48197079c1c6807506e20be4065407593de01d2065c23d0ff6209a05ec38d06e224a440e820f084102ee1da86b6814f111c0bf81f90949025e1c18063065e0b2c1ac8096811f0c9c38d40759012202c17082f90dda0a82038c0eb0502229410c824d140a04b401b404981ca1efa020c0170c0d00f6148880c8057005c3054023800201d200bc05d004601043238041000e01c401e8023002e00ac32980070012018c2c8854303221fa445a82810b850106003803d002e017402086450092018c05d404980ba005c011803d00e2001c02080bb0012001c32283dd0cba16344cd872f13461fa4326848d116a0b843be84a104f606ac1268334808300f402480410cad01ee4f785488093005c0388049000e0024011872f1346123424284a10956120c03d8683043616543eb83dd0192023c0288779132e046c05e81730cce0e5c170841907e101ee1ee80070a92261441182e10a8a09ac1d9825b063a06ac3414049800e01c401e80170c820122020c063008101c63178071007a01e6032865680931c5c2a0403d8be201e40c8803d05da029c0738048807b01e40c885f1002e01ec2fd80a701ce1efc00483b30b2a00f433140a78046197a03dc079032217c40118017064602c406580e70e5e268c2f387bf09160024003873f07661c8c15f815f05a606fc05389c70e0615dc03d85b681970c8c2e780b185de1154160407980f2274c05882ed0be2008c00b83230cbe039c00480070196156c2d3807b06121b1a065c76102661f0406540b180f2001c05885fb138201840ec887f138e14ec31981330f6220e2058c5f1019a039c05885c8819b008c362874303aa1d8409987b10b9d02c617787190eca1342053c6e3038a1b841eb89ec80fb0c8c38f407b825a107203cc071033601e403d80e703220bb4024c9a300921efa03dc19b002e1c5c03880230012001c292819108ca16ac2b740798336005c38b807102b2002400380030026147c2088465090e0ecc2b14049819a0954246402b8e2e150a011c017019e008c0158009000e012403d806303b201e203dc1590b0a019a024c02b0092179c250873f00f901de0c8848680eb228403d402b80ee033c00b807500ee00ac31440798b1e150412781fc80eb260400480070b1201d429d4077802e033c015800100ca0024003858f0a82014440a824f062601ea03ac24f00f500ae01180cf002e01244e987af005501260f780ce805719a405884af1371008e067801700ba1ebc03c864f0002064c1b18637092a2634250847705e21f444bb8a1700ea0a1411b8077014e085410b804d00920acc1dd8355027e00ac01182830206140203cc0cf00ba005c07189bb0f5e193c213836303ae0bac12380b1095e1d3c273849f09460b5423a84db08d6001c03c42478d7a1d0c0ea828b0ec1075e35c874303aa1d84177828a81c701743d7864f05ae017407182d107a2064c24a84a1060e075c1708981042e06ac1238334860f2054170864485af01744c7863685a3017406789bb01c70174071899a851704cc24c40e3902a0b8c169824f01c6033c00b805d0f5e0a2c27380b1095d0a2e004807b0b61038e067805d01c50a1e1d9857081f710cc07d83a883fb22340818876819f005c00380ce83af001c2b341c587661b6a0cdc00700ba02ec00b418d800e156a067c7170a8d02ee38b853e80e3005c00388370e2e14ea01dc24f0689005e02e80170bf600ec03880bb0b8a0184004857d05a2222423582d70b9502ee038805d002e17ec01d80630012001c2be85c70b8a14b4236881505da1fcc169873880e3017400b85fb10be01c4325887f111204cc32f80e70eb202761d9866280e3217c02e80170bf600ec0318001000e01c44db854102a21e34447863904d6224432a407180c2001c038800102a2027406781fd051206441768721019a127c05d8894819f001c22a81d7019e14f204ec63703ae0a1a038c0010c4e14ec0a8878d111e270413588910c5900ee2e6805d002e17ec0c6803b013a01c40e2819b0082194c44489a30caa12341d9821c83370024020858e813b063402e80170bf601c4325828910fe04cc28a4071831a00ec003805d002e17ec0388003033621fc4448133000e032404e800f01ca215c2a2409d8c76226c31e4071800e00242c587cf0a3500ee0c6805d002e17ec038809d007601043d7865a80770714020803a813b001c04e81d7050e0a2414588890f5e20d42b9428b902a0b4c24d42878f5e1bca0ebc45503ae)))) (q (q (ReplayFast.packedGroup 6 0xf60f7833080630ecc3584013924200c40098751009200c44398013007a054405e81470459012601e80bd01c500f602f817f009200f20a3c789024a030c0a380c6809306441558048807b05fc02f803d03221194024c0bd060d00f601e80310316017c0bf81b302fe064437780488367005c306417f80be00c4439862080bf00f402f8193036a05fa0c3c1e90d2d05fe02f817f030e079c48d4187806205fc0d9805f0326012601881fd017a012202fc05f006221cc0c384f50d51080e35883b10d6d07f61ca81a480bf0654018817f030e079c441805f0bee12440e0865083cf00c40d9c6ef03170a543e3805e830f06540bf8031031621cc05d8187117206ca0c5c25302fe00c4377818b017a21cc0ebc91705a1062e0bf8195006221cc0d98187830e018c0c541b381961c9a0bfc17f0366079c32541b38326206c0d981b588ca02f407241b38766005c34e80bd055603920bfc03110e6187205ec031002608fc38b880f05ba0b6416288be807b0e341908031002605fc1c6803d047a202440581b5042602f4119405f8062004c14a88af03661e544b7833300bd061e01884c30aae075c0c5882f044a089c41180430f0a0d240c3836705020aa20a3c1471089079e01882951361075e0f381d683df0b0c02741e78062004c14a879512660994115833300960acc46382f305b608bc121831900be21ec4e241d787a600c414a84c705f2235419582df04c60d6c45640bd84fa02f201ec013007900c601881b304c209d407240318062192a0d9c261127a22bc11f89dd042e0a4c4f4418b8aae0b844f581ed05e60be41138383048e247a0c3c55705c220bc11d891e82e30e5441c899a82df00242d9415788ce1a1a083c9d906ae1172047c33f036101b60df8456806300c403680650f9e0392036c03104aa023c018883302fa01941f089e100da028c09287910eba054c3f5408f806209540368253006203f40ab8995020e023c2fd81710212233418e834d10ea0dec0b781bf09e6062c13582810dde096c254847f011105be03283e102dd05c617c82f300620194001822904fe20041c141578fa600c2083c06b006101b6018800f0ea100c6018806d07221f5a036c06d0c5d038e29d80070c0501b603680e301cb1654002854681c7003c11f880f05b200843e480c180b6083c0a98855086901b648b80310182069c071825303de0f74072806d12d503961ee806310de0d04431878905b22884114880080db065407e81070bf602a4072806d09fd038e01880c1034e0f7400784c30f12062403685fb0aa6038c2df80170b79038e05485050056032e30081770c3d030601883dd0ed101b6101806d0ece10fa04bc8c300da2082018c2530062023e1ec82fd0722079c222808f06ca00040718961089e08d2047c39105fa11140f383d900c61d8c166833705b2025c0d98239121a11842768207084901d63df88510e4d00c60608031001e08fc407879d05b209ac0eb8021056606d43f6822e806300c406080750542023c48080cb02ae1784145853082af0a8448d408f8afa0014296407580620304129815712021fa42f280cb00ea05c41ca8015112e026c416878901c208e41c182f911de0a142fd85c1011e07f42f741718062055c48080cb0182069c2ee85db0baa175c0ca878f0625055e01880c102ae05c42e0809b046e225c07083951176155c19483b505d505c617b853482af14bc002857e806303040ab84c3048a21e40b885bd006217020b8c5dd0bb617442ea85d9076a05c20abc0c101fb14b400385bc81830b2c48b8157001e0b2c261823f101e1e7416c80210566016c41f80fd0181055e0ab863502ae0b2c0c382c10d920ed40cb87bf01c21e42160c157045b122429d4187876a055c1658253030e240406580750c5618cc30888970136038411b83990c61061e0c388bb112e026c0708237045a0b041ca85570732157400285a885830bdc2af422d8ab200142d241878aa200142ce41578596055c0c3800f032208fc407879d05b2008441f872c830f055c1658187045a0644155422d8a9a00142cd418782ae0b2c1da891a82af0b2c129822d001e20f4261823f1246203c3ce82dd05b200840ab883f0566031c4b688f90706061c46581290f5908b616582c1065224040658623072a225c2ab80e1045a19bc0fec66103fa19b2194c309072a22ec44b809b0aae038411b822d05d60bdc2bd422d876608b438243098aaa00142d042c185960ed418489010fd2032c1608395002a026c416878904720e0c17c88ef050a272c2fd42c1834e18840ca82c1062717cc3f489010f1227bc30c861b089a107c30f844308261462065c15113de032a184c3b505a20e5445d88970136155c070823705d60c1e2a582f7800a1662175c2eb0a860e642a442eb800a165c0fe859085a3161c002853885970b4416586910596001c31981c7032e14ec12287d90d890b2e30582cb00ef00240c88077079611942dc42d185a21a4416880070a760b5e43c86a485a30b44307869f032a0b042fd8789002a1802168c2d105aa21e431142d5800e1532168c007076a0b442d7800f047e1e242fd80a903820c9c234828511921ad2168c3b5032a0b042fd8789002a003c4f7854f0e4d0b2e0c883b5090d0b0605481c1064e25f20fec19511b101d61e9882305c207f403a819b10e2) (q (ReplayFast.packedGroup 6 0x257414b82a706fa07da055c78b008e02ac09c860b028b018c09e811511c61e8c0e88053133504e605e80468157011c02881a5071e0f4c17080ab059a0b2410c8063069e0d241bc891e81570b840f680ab123d0146028804682630024003852080a714dc0298130809301243744047808e04f443f878b0ec2019a095c6f307661c0a082c2870ad5014e008813900a5036e17687e4807f001c01f4047808e195a034c87901c5011e023864b0e6e19aa023c0690f16103402340d78012166a023c8eb008d02fe09e801101b6059c1c3838f0f46045447181cb136a053c108819901ee02fc06b40f580121662075c2ed0e521c5425987c48147028c50140dd872a1d0a06dc13d094901a6475807500d1032e1ee82e11046085c124824d066a278c17d8401137e087c21b40bd91d60ef2058c23f101e22bc28440738a0624bc1de405585c201cc3b6838901d6071402a80b1058d02ee03982e107a61db40758217038a0e24058c33307060c644e240ab861e2712028c0110f4604f40f8811511c624141c781db040e082446981f5021a04c402888d080d31e8c09e801103a601a2048c4290859011e000813d0f4622ac0238965012207d43bf4033850222940968885124e00ca052c2750f9a099c4a7892480ff0a3c458407780e609cc3ef896311be05b427782b5118e0a8c4eb80110426092c11183a30296036a01dc38b049e1e3401d8409074d01d6206829c80e709cc411406d81520372034c1191156072c4da405784ea0efc3a0405585c20714167403d84e60f340bd82188043001c020803d138e1ca4259825302b2008407a854c8083010400b8055076a19bc1d983b5000e064c00b825302b200842ba8465001214aa02ac057000e015202bc7e30083001c020805584a60564010854a8083001c12981590042010400a8538808301040a8800904a605640108527050e2294140812d0472013e1e483c2808300f43ab83850e5211cc39f87230e3e0c7c0ca82ef102e21a4393817500e500fe0048522807b004c303800704a6056401080130a81009e01e86bb001e009c009803d007e091417f8041047e085c169821504d6003c01581c71085010634780410d7e1b0c0e380e7125500fe16b803d801e008c013c23f042e08541aa80268047008401f802300261a4c11f800f0006085c42e82d30d32015c4674023807e0324122823f009e00842fb800f0026000c10a821700fe0d5420d864500461eec141812b11fa00f405840238046052201fc02100d900c6004858c8043008411f8217042a0d5400780279172245c05240218062009c010403d801e000c11f821705a6085403f835510ba0b8c1728299015608bc17482c3057a026425b81bf092e06440af4027804e0ed4015807703d100c611f800f004203240278031042e1e741aa801305fe1ab402080bd007a1c5c03f80230506004c02080bd092206fc007823f042e1c5c011879d00fe09ac387871d050a0c7411788050156026409588fc807b004c17f86ad048a20e43ce8491037e046408b81450f4e20fc08287928063004c33d402180ea008411f821504d6085c169809b001e210c45c8030804f08fc0078215042e0b4c05d402185fe01d40ae8879004e08fc0078013034e05bc10a821706aa00840c480cb05ce242c18b822f007e01a2010c23f001e05bc10b821506aa09ac171802105320154117828305d200f426c862282df091411f82170f3a0b4c06086af0d66137435a40c1847e003c17180210566030202cc23f001e004c44380590461057603a88790b0e08fc10b82d3042a003c4528031017709ac42140a5850601fe1c082b3004101d600988790c2d017e09b811880b30da4181838106220df402c404f809e189c02782ff0de601d4027805f00fe029402582ff047e085c16980bb002e1cc432840bb8d321cc4015869a814b0bfc05240b18012168a052c075048a08fc027805f014a085c16980b10176061c377897f0116055205dc04f0de6013c02f807f047e01d40528839042e0b4c058879d06aa0e1c00780bb122e057445c80130f5a23a41a38825045d02ee169893b0ba502c600b86ef114a1bcc00b873102dd0296027823f00be085c16980a5009e017c03a823f042e0b4c05880ba82bb09143ce8a07118a245c11f821706aa003c40f8283129e0acc117879309aa03fc3d240bb847e085c1698839070e1e7400784cb0fea1cec24b82e9063a08bc474836f087e06fc0e8872502ba1a640b988f7099902c600b80a58e760c943284075809e01b643c861480bf013c00986e8809f013c02f82d7075a071c0bf801711721a42027c05f064608fc03f800f009e0bfc41c8217075a1e741c382d3076609ac15f84af096212dc26b84a7092e095c142822f05d2029403683cd100a0dac45c832300ea09e4058818680eb005c21f88310d3d01b63778703032601b4395404f90f20c8c122823f00fe003c17f8217075a1e7416980bb006209ac15f86af0d6a12c42538257050a08bc052804f09ba1aca02fc01300be1b02025c23f042e08541aa800f1172245c14187ad05220154025405f8026062c11f809b05fe01d402f804880eb004c11f809b05fe1aac3568074831721e411f80130316085413587bd0dfd062e00980410d5505fe1d986c6828f125c0d140bd876a1bfa02fc6ab0d5a1fc2024c3b30df5) (ReplayFast.packedGroup 6 0x1ff40cb8479126212d42fb408b81b60dd438f8636809b0134047808b00de179402c86fd00da1be2026c639070a191410e85c68097035450389f30422072c08c400b81aa27cc09b801b0092012c05380dd00161c5c02689fd03ea0462024ca0703a601244f984a5022e07fc4a088f7042103f64f981150232047c4a940fb922e039206ec94f0535036636b86d30f661b5206bc91304ed016e1be831508a6255a007c00f115e08fc058880f0d9a101418b867500b503560bc88f681a700142a240a792121eb410c40a391fa23fc10c401b87c2029c035801b106605cc38580d30bfa0f8403289e105a61a144b98680803701ac1f0806513c2006c0d8847b13ad006e385801b01a6028c336864d076a165c332826d1131028e069883302e6028c33540d390661c2c1f0812707120f1c50688cb025e0e7446240a387c201944f082d312e619241f0806513c20b4c069866280370f8400d81d313e623d42238a09011207e4108401b80ca20cc0be8179014604943c880030eba006c0a982110fd6072c09f8a0881470d4c05140d388860f9440140c38432085c1268950817b040407d847c816b040423e884f049e1e3440a883f123102ae03189e6813f261404f40a5812e094204fc3d105c2208c10b83bd0f5a0abc4ac8283043e010c1be83ed060a1054128409786f20c341a48042812b09cc3d4408f87660ec4375408b8cfe0ec433c406f848201ba044c11f081e030a02fc1df00bd01ee1eb81d108b601de1a8843e80eb051c49f405583220152038c0cf095a12e202cc05907660ed436f406f8dee0ec437840598d9e0ec43684055892a0bb401340538202093c00580d280a30f6402a404b8162012a027c6cb038501260308094808f217c305403990b2181201bc4cf003d00d6029801e8067014400f4031808e007a013c73f0942260a010c2810faa04b410c8037078a0d640f08450803f182c003801f004e008403287cb0a65007e0138021003e06840f582fb034220ec032898b1026027c39989e70975007e010802704aa009c0098033053e007c0188021016a17ec0548065006a041c02482e9119a042418e80070cde00e4144827908d2144c0df842b0fce022c28840498152004c003866f00720a24193850b06c2143201cc7cb0ad900d60328a0b03aa058409a8113024200d2019c0270042023c0108027003e2514010802700ca004c01980070f9601dc2b94033804e00840b181bf03620c74032803300720224240800709d2000c3e5844100f500e601f81568067004c00480aa803f00c4013801300420bc40198253051212f414f849f08ea007c083825505e2004c01080b50bf602a44d685130a16063c1fa83611312143c50183e90d29007e009829f05e20084032801f039a025c2fd8673015226b4289850b031e0fd44c4850f02d21a541c78770806700cc013802100ca1f2c4cd403580ca279c3fb40338042009c02b885e8063009c009863e804f016401986570b9a00843ad8027006a01bc018804f0012035c2d64031804e01bc01a80710042138c018403580421d6c086802109c601242fd403380b2009c0048033001a086c01080a50eaa000a019c05900120a7403a80eb0f0e0332013c99d01fa009c3ad8020804f009c0198007001203540038577000e00e42b54033804e001c004821b006a029419c8528804f001c03a802109c617ec0138033020a036a03ac0750041016631f80bd00421d6c02c899c817b0054010875b072a001c00480dd0f3e016405e85fb01aa09744cd40d58dde00cc293407581b201d406a4059802a0e5402c823f110e25bc0d740d587be1d0c0ea8a190ec21d1c1a580d502d503663a181d501b21d82010c60b00421732086c6ef01b5035e06b82a501e9008645e806f021a008442f812b009f0f34027412b8256027604e864a80930124095c4c50c95012609580490262192a018c5fb001200c42c780f502630a243a440cd819a16d2086c0210436029442f404f850204b402740f98bda0ec42f440ab814a16ea020c3b10cd500d60558527006a15c201fc0730175009e0038009007e06ec29040218c16008431f402385c21d02010c0210046009c010818c804725bc43c851c804303e408680410046001c004813100420ed429580330ae904c62b480330261043607c8041000e0edc01186ef004215aa07cc3951072002400380bc819b0ec42dc40bd92de149a055c3b10af101a607088288083010431280690083182c055863f125a01041ca8171000222bc483828d047627da055c0ab0ed61812055c76b0f962062029c05107261f6c0234051815601443c5860b008e018c02989710442217a029c04700c604f408c88e3022a074402940ab80a203e4023878b027a018c008811903a226d408a83bb0026086410a82d9056e0942028c62f008e1e2c031813d0c16004405587a311c6076c103820911a6043429b80d7008e1e2c03187a3027a238c0ed81f50fba0a1402887c30bf502ae02880470f16018c2fd813d0c1600441c78783087a141c0c781fb0fba0a1406682d480a30144055860b027a221401840ab808e02f40238013007a01da028c0ab00a204e43c5860b028a011a09cc0ab00a2011c3c580630bf60aec30586ef0996125c4dd8177097213c437b405187c60142055c0ab0c9a0146023801300a20f7419e88a704d2))) (q (ReplayFast.packedGroup 6 0x3c2e6801300de184a007c2e1042e092412689e313de004c007830500960db41b4849280df0b8410b8237104609ac02c402380460ef2036c06d122e01ba039c081010a13ec04384fc80df2654029406d8026027a012c0250cd50136031889309dd012e17083bd130a012a007c217049a0924007804c8067085c11b803280d70ac41e44005800a214a034c0050989019e002807c80bb0014495405b800a0fda02cc00504b1013e0028728808b001406d401b8756006a01ec0050fc500ce0028806805b026c0348896805700143ab4019800a213200ac0050709004600585bf0fde0502007c82300da231c17d8042800b00541da80110056003c00280331202049c2dc88fb01da01dc01e400f801e00ac00c82d1005a003c0088987120201ba016c02b000e00541da800f0022006418489010d190056015804f005a00540078689122e011200ac033122e00b400a802a807b03b403d8974805b0254008400f8056001c0074015800a16b2008c09d00ba00b400a801100b600cc02e8075041603b40158019024a1ed43f5837f132d005604e847b00ba027402d803300ea081c00880af005600544de803d000a160a01ec09d00b60174019892d00ea1fbc3bd80ef018a1e6c1f580110056006401e857d0b120c1c22c858a802b016c0198067002a240c02d803300ba027403a87ef0022082c039802b00320164151827108be0de41b7890f0d9a043c128406780b6027402e80670065004602d803300ba027403a82070056006409e8011122e21fc049807f1369016e02d861c80bb016c10180330056245c00280cc80b700ac003800b013a01744cf404f800e00aa022c0050b3d00f6002802b808a00ac48b805a8057013c0358539007a01ac027802b0405013e02780310a8e00de0788141018a00dc0d6813d13f1013e027806b0056016c04182030a8e03c400688f102821e2401b87a311a6076a041c8b900b5013e035802b02c6040c0e5805b009e2834101406b8016016e0228a19008d011601580450c9500ce018801f01be10ec019402b80b600ac035801e8057016c015800d0a8d00ae02d8067005501d6076807480cf03b4481806703be2472033c003125a1dec03980ef016e17ac033405b8056016c30e406f80de1a2a02dc00b00b9014e02a860a807b0a7401e840c805700ac029805a80eb01dc48e40538056014c03a808301de283408240838056014c03a80ed00ee020c4ba8104810703b403dc13b11da084203bc1c911e501d60a08917006d014e015807501da04f43d18115024e014c08280f70a2e23da03ac02b00b7002c45c805a805700ac03b801f00ea182a03bc06b00ea1a2a035c03101be01ac0194075802e1872037c01700a9016e4d986b0803b20fc00e4045876a19aa016c911068626ac0ec887f113e0114016405984ce249413240558c3a02e401a404d81961dc2020ca190105009600b800f8c16002e48b88b900b2003c005808b009a002c00780590132002c020800f0f2e009440d8668804b023c005c02500b2003c03b8059001618fc317865700ea19a2012c059001e002c012862d0c7a00fc02a8654804b039402c800f00de048c0128a0704221ddc185811b017a0f3c00583eb0f5201ec02d80a3081609ac20b8951011218bc33586570bf60ec439483b9064a0704048842e813303a4457809880f7240c091811f0f5209bc012830b03be10e44b3807a81330a341728870811f002c0078059045a022e3ce880f01620302044c33b015a073c04c407b85ca030a03bc3bd0175016e01283d310460b841de806d03360ccc1f6804305f619da02cc8b90c96198c02c805a80bf279c41182e10fd2018c13d80a5042d014e091805e804b03fc0c1400f922e00940298013001e0392029c91700a5009648b863f004a014a037ca07022a045c47c89cc804b199c012805500b5009604a806f0cc5006e080884f049e006c0dc81b7075e0ae4012406f8f5209ac481811b0f66195c1de866a80db09bc4f480c280a7192c029800b00b60164331812712fe0eac0aa88fb10c1016e005862e80a7016c005805280b7049c026800b0c5e192c02cc3b31235014e4b681168097004c10b82190f5a0abc4ac828313f613e2005c00b00960754203404d81a6164a025c00b03aa27cc025889d0ec207e404484f71291012e00583df13e6075403b804d0096118c1b9814c8097002c0258742809b08043b0404b83aa0f7c4f987470ec201dc03d8941080501260c0894712f60e2c1f3400b8192002c1ea8181071225fc014c18107aa00a44a480c7073e0fba014c04903020f544a48029018d01260c083d512fe281c06a80c702460fbc108805b0396067c2114029821606f41f7401b80a602d2005c8b901f6002c50380d513e608440e581170236245c02480a101fa07fc48a8777026e04cc00d83eb0f52003c05a883f00960fac48b804d1332033407c8059015200a44d286e280530bb401440598d0a0ec4331404d8f5209ac3ab870d009a130425f87570e1a1d6407080c502e603ac27086dd0dca2194373404d81b2013432c865b0ca601b42e3404d89c219f2025c3db00b1002e48b80fb001602d4025801b00de01240058a07009901be11f879d101e1b341aa884a809b006c05380c9060201341ed8143055a072c0fc80598816035c0b5404d809a022c03785e500b2) (q (ReplayFast.packedGroup 5 0x400680fa8003187400f8053000202fa004c0010e2d001600087ce8007000c000c005000218ba002c0050c3a00040088034800301e400480230002006430a40018046002400080410d15006603080670bf5000600083d5004622e400c8029071100664a487430ec2075444e80d1009206a2004c00b0c16002450c885e801300844e740018036008c01280010c32007430980650c021cf40038009003214e401d862080370094000801d004600ac00d81d68057008c0008025008a1a9a00ec02306c61862000c001003a0086033864a8013261c01040018016286401280010b22002430440019432002c0008151008a00e2012c01d004a00ac0058067005a286430580e700ba03d2016c00b0d2e039c02e864e8057008c30e4025808a009401187b90c250096022800b00ce1ee43058859143218da011c065000200c407686cb02ca27cc10881cb033a04ec469878102d5007600e80610bf900760118061008a00942fa806100ca05642ff801d0056065c26489d5005a00c2012c0610f7217d2011c02300c217e2011c02302b2276c4e8402380c200042fc8151003217d200ec2ef00b5004648b803701f5003e4ca800f084e0f4c17089ef0026008c01f8011105e27ac021821900c60d3c02a80970c16012c45c819b003a224c1f683a50f210046411802300222654007842707a60b84017802506ee0dec41780550c1622e40cd82830eea1e42017c30d105d009600880130609008e17080c9003a20544ca800b0c160044071803d0b5d007600883d300260e5c1c44011815626841708995001e109c02882f5105e0f4c0098023004a0ba417d89bf005e25541f683f307fa0ffc0b9882304d61edc435835d00221d2c00e860b0bf606144af8055040a0774059811100e604cc01c800f07a60b840d5849d0946129c23580cf1116047200ec995001e0b84009800b0c2a00cc35180710ce10046009800f084e014441782f5004a0bec41182af04a209ac1e982e1004626fc01783f312aa08dc4ca89ef003a01340c2800b0c2a004402c8612809b07940ee820c805f208c1ad886a804b008c007842700a20b844ca83d313de004c4f580430432097c3c2804d00be0c6c00e802508a6078c094402592aa0fcc0468149122e257c0174023801e109c4ca83d305c2086445c806b004625541f9895f0781008e22581f2801f279c011800f07a60b844f7801300ca085c4118025006a012e15780f30fde0944423885b072622a433b83ec804b0b8410b8063004a003c1be8096804b003c05d4023804a188c007c02513de008c0368823001e00740258614803b007c42d80f10fde0072025c02500da) (ReplayFast.packedGroup 2 0x380050006002400980010016182c0078667009e1c8c31f85cd02b601a431780570c95001e000800b117a182a002c0010016182c003800d000a151a006c0010016182c003854700121734000800b0c16005c3358657002a18fc17684df004e192a001c0010016011a000c61d0006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14565 : (runProg 6 (evenMask 217) (s14565,get4 s14565 0) p14565).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 54] [15] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 54] [63] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h50 h51 h55 h57 h69 h74 h75 h85 h98 h114 h117 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6217 u10 10) u55 55) u74 74) u119 119)
  have u80 := (R (R (R (R Z6218 u10 10) u55 55) u74 74) u119 119)
  have u64 := (R (R (R (R Z6219 u10 10) u55 55) u74 74) u119 119)
  have u128 := (R (R (R (R Z6220 u10 10) u55 55) u74 74) u119 119)
  have u11 := (R (R (R (R (R Z7184 u10 10) u55 55) u74 74) u75 75) u119 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s14565 := ⟨⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1607 96),Z3042,(R (R Z7202 u10 10) u74 74)⟩,⟨Z621,(R u98 Z1969 98),Z3447,(R (R Z7479 u55 55) u119 119)⟩,⟨Z1031,(R Z2237 u75 75),Z5211,(R (R Z7838 u55 55) u119 119)⟩,⟨Z1342,(R u112 Z2481 112),(R (R Z6897 u55 55) u119 119),Z1342⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z3101 u128 128),(R (R Z7225 u10 10) u74 74)⟩,⟨(R (R Z718 u74 74) u80 80),(R Z2027 u119 119),Z3649,(R (R Z7563 u55 55) u119 119)⟩,⟨(R u85 Z1125 85),Z2312,Z6723,(R u85 Z1125 85)⟩,⟨Z1401,Z2672,Z6970,Z1401⟩⟩,⟨⟨Z343,Z1852,Z3158,(R (R Z7262 u10 10) u74 74)⟩,⟨(R (R Z931 u81 81) u114 114),(R (R (R Z2109 u9 9) u33 33) u57 57),Z3765,(R (R Z7714 u55 55) u119 119)⟩,⟨Z1191,Z2340,(R (R Z6757 u10 10) u74 74),Z1191⟩,⟨Z1485,(R (R Z2782 u114 114) u117 117),(R (R Z7042 u10 10) u74 74),Z1485⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z1918 u97 97) u117 117),(R (R Z3261 u119 119) u128 128),(R (R Z7282 u10 10) u74 74)⟩,⟨Z989,(R u98 Z2170 98),Z3866,(R (R Z7791 u55 55) u119 119)⟩,⟨Z1281,(R u112 Z2428 112),Z6849,Z1281⟩,⟨(R u96 Z1548 96),(R u113 Z2939 113),Z7126,(R u96 Z1548 96)⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z41 1) 2),(R u96 Z1645 96),Z3047,(R (R Z7209 u10 10) u74 74)⟩,⟨(R (R Z644 u5 5) u9 9),Z1990,Z3501,Z7493⟩,⟨Z1039,(R u48 Z2255 48),Z5252,(R (R Z7851 u55 55) u119 119)⟩,⟨(R Z1357 u74 74),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R Z6906 u10 10) u74 74),(R Z1357 u74 74)⟩⟩,⟨⟨(R u2 Z258 2),Z1800,Z3108,(R (R Z7241 u10 10) u74 74)⟩,⟨(R u11 Z735 11),(R u112 Z2061 112),Z3666,(R (R Z7608 u55 55) u119 119)⟩,⟨(R u85 Z1129 85),Z2319,Z6729,(R u85 Z1129 85)⟩,⟨(R Z1411 u75 75),(R Z2676 u114 114),Z6989,(R Z1411 u75 75)⟩⟩,⟨⟨(R Z348 u69 69),(R u98 Z1857 98),Z3193,(R (R Z7267 u10 10) u74 74)⟩,⟨Z936,(R Z2130 u97 97),Z3773,(R (R Z7728 u55 55) u119 119)⟩,⟨(R u96 Z1235 96),Z2345,(R (R Z6761 u10 10) u74 74),(R u96 Z1235 96)⟩,⟨(R u85 Z1501 85),(R (R Z2887 u119 119) u128 128),(R (R Z7047 u10 10) u74 74),(R u85 Z1501 85)⟩⟩,⟨⟨(R u11 Z518 11),(R (R (R Z1923 u69 69) u97 97) u117 117),Z3324,(R (R (R (R Z7288 u10 10) u55 55) u74 74) u119 119)⟩,⟨Z999,Z2189,Z3871,(R (R Z7799 u55 55) u119 119)⟩,⟨Z1296,(R u112 Z2432 112),Z6858,Z1296⟩,⟨(R u96 Z1558 96),Z2988,(R (R Z7163 u55 55) u119 119),(R u96 Z1558 96)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3051,(R (R Z7216 u10 10) u74 74)⟩,⟨Z656,Z2010,Z3555,(R (R Z7518 u55 55) u119 119)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u112 Z2275 112),Z5290,(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u11 Z1374 11),(R u113 Z2615 113),(R (R Z6911 u10 10) u74 74),(R u11 Z1374 11)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R Z1814 u97 97),Z3138,(R (R Z7245 u10 10) u74 74)⟩,⟨(R (R Z772 u75 75) u80 80),(R u112 Z2070 112),Z3701,(R (R Z7623 u55 55) u119 119)⟩,⟨Z1147,Z2329,Z6737,Z1147⟩,⟨(R u96 Z1445 96),(R u49 Z2686 49),Z7014,(R u96 Z1445 96)⟩⟩,⟨⟨Z380,Z1869,(R Z3207 u128 128),(R (R Z7271 u10 10) u74 74)⟩,⟨Z967,(R Z2135 u97 97),Z3823,Z7775⟩,⟨(R u96 Z1242 96),(R u112 Z2377 112),Z6807,(R u96 Z1242 96)⟩,⟨(R u85 Z1507 85),(R u113 Z2924 113),Z7082,(R u85 Z1507 85)⟩⟩,⟨⟨(R u11 (R (R Z533 u3 3) u9 9) 11),(R u98 Z1955 98),Z3388,Z7414⟩,⟨Z1018,(R u11 Z2209 11),Z4924,Z7810⟩,⟨(R Z1306 u81 81),(R u112 Z2436 112),(R (R Z6874 u55 55) u119 119),(R Z1306 u81 81)⟩,⟨(R u96 Z1599 96),(R Z2996 u114 114),(R (R Z7188 u10 10) u74 74),(R u96 Z1599 96)⟩⟩⟩,⟨⟨⟨Z141,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z3082,(R (R Z7221 u10 10) u74 74)⟩,⟨(R Z668 u69 69),Z2021,Z3613,Z7544⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R u112 Z2285 112),Z5705,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1388,(R (R Z2652 u50 50) u51 51),(R (R Z6915 u10 10) u74 74),Z1388⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),(R u98 Z1845 98),(R Z3153 u117 117),(R (R Z7258 u10 10) u74 74)⟩,⟨Z883,(R u112 Z2076 112),Z3708,Z7697⟩,⟨Z1180,Z2335,(R (R Z6751 u10 10) u74 74),Z1180⟩,⟨(R u96 Z1452 96),(R Z2759 u50 50),(R (R Z7033 u55 55) u119 119),(R u96 Z1452 96)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z1894 u5 5) u33 33),(R (R Z3235 u55 55) u64 64),(R (R Z7275 u10 10) u74 74)⟩,⟨(R Z984 u81 81),(R u98 Z2164 98),Z3854,(R (R Z7783 u55 55) u119 119)⟩,⟨Z1254,(R u112 Z2387 112),Z6833,Z1254⟩,⟨(R u85 Z1512 85),(R u113 Z2933 113),Z7104,(R u85 Z1512 85)⟩⟩,⟨⟨(R (R Z591 u10 10) u16 16),(R u98 Z1962 98),Z3430,Z7469⟩,⟨Z1024,Z2226,Z5067,Z7818⟩,⟨Z1335,(R u112 Z2473 112),(R (R Z6880 u55 55) u119 119),Z1335⟩,⟨(R u96 Z1603 96),(R (R Z3025 u51 51) u57 57),(R (R Z7196 u10 10) u74 74),(R u96 Z1603 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R u96 Z1608 96),Z3043,(R (R Z7204 u10 10) u74 74)⟩,⟨Z622,Z1974,Z3488,Z7482⟩,⟨Z1035,(R Z2238 u75 75),Z5217,(R (R Z7844 u55 55) u119 119)⟩,⟨Z1348,(R (R u112 (R Z2487 u80 80) 112) u128 128),(R (R Z6902 u10 10) u74 74),Z1348⟩⟩,⟨⟨(R Z191 u66 66),Z1796,(R Z3103 u128 128),(R (R Z7226 u10 10) u74 74)⟩,⟨(R (R Z720 u74 74) u80 80),(R Z2028 u119 119),Z3651,Z7579⟩,⟨(R u85 Z1126 85),Z2313,Z6724,(R u85 Z1126 85)⟩,⟨Z1404,Z2673,Z6984,Z1404⟩⟩,⟨⟨Z344,Z1853,Z3163,(R (R Z7263 u10 10) u74 74)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z2110,Z3767,Z7716⟩,⟨(R Z1199 u119 119),Z2341,(R (R Z6758 u10 10) u74 74),(R Z1199 u119 119)⟩,⟨(R u85 Z1497 85),(R (R Z2783 u114 114) u117 117),(R (R Z7044 u10 10) u74 74),(R u85 Z1497 85)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z1919 u69 69) u97 97),(R (R Z3262 u119 119) u128 128),(R (R (R (R Z7283 u10 10) u55 55) u74 74) u119 119)⟩,⟨Z991,(R u98 Z2176 98),Z3868,(R (R Z7792 u55 55) u119 119)⟩,⟨Z1284,(R u112 Z2429 112),Z6851,Z1284⟩,⟨(R u96 Z1549 96),Z2946,Z7127,(R u96 Z1549 96)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u96 Z1648 96),Z3048,(R (R (R (R Z7211 u10 10) u55 55) u74 74) u119 119)⟩,⟨Z650,Z1995,Z3503,(R (R Z7497 u55 55) u119 119)⟩,⟨Z1040,(R u112 Z2269 112),Z5286,Z1040⟩,⟨(R Z1358 u74 74),(R u113 Z2603 113),(R (R Z6908 u10 10) u74 74),(R Z1358 u74 74)⟩⟩,⟨⟨Z289,Z1808,Z3109,(R (R Z7242 u10 10) u74 74)⟩,⟨Z765,(R u112 Z2064 112),Z3668,(R (R Z7614 u55 55) u119 119)⟩,⟨(R u85 Z1130 85),Z2326,Z6730,(R u85 Z1130 85)⟩,⟨(R Z1412 u75 75),(R Z2677 u114 114),Z7010,(R Z1412 u75 75)⟩⟩,⟨⟨(R Z349 u69 69),(R u98 Z1858 98),Z3202,(R (R (R (R Z7268 u10 10) u55 55) u74 74) u119 119)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z2131 u97 97),Z3774,(R (R Z7729 u55 55) u119 119)⟩,⟨(R u96 Z1236 96),(R u48 Z2349 48),(R (R Z6762 u10 10) u74 74),(R u96 Z1236 96)⟩,⟨(R u85 Z1503 85),(R (R Z2890 u119 119) u128 128),(R (R Z7048 u10 10) u74 74),(R u85 Z1503 85)⟩⟩,⟨⟨(R u11 Z519 11),Z1924,Z3328,(R (R (R (R Z7289 u10 10) u55 55) u74 74) u119 119)⟩,⟨Z1005,Z2203,Z3875,Z7802⟩,⟨(R Z1302 u81 81),(R u112 Z2433 112),(R (R Z6859 u55 55) u119 119),(R Z1302 u81 81)⟩,⟨(R u96 Z1559 96),Z2991,Z7166,(R u96 Z1559 96)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R u98 (R Z1759 u97 97) 98) u114 114),Z3054,(R (R Z7218 u10 10) u74 74)⟩,⟨Z660,Z2014,Z3559,Z7539⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R u112 Z2279 112),Z5291,(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1375,(R u113 Z2616 113),(R (R Z6912 u10 10) u74 74),Z1375⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R Z1815 u97 97),Z3141,(R (R Z7246 u10 10) u74 74)⟩,⟨(R (R Z773 u75 75) u80 80),(R u112 Z2071 112),Z3703,(R (R Z7627 u55 55) u119 119)⟩,⟨Z1148,Z2332,(R (R Z6744 u55 55) u119 119),Z1148⟩,⟨(R u96 Z1446 96),(R u49 Z2687 49),Z7015,(R u96 Z1446 96)⟩⟩,⟨⟨Z385,Z1871,(R Z3208 u128 128),(R (R Z7272 u10 10) u74 74)⟩,⟨Z979,Z2136,Z3842,Z7777⟩,⟨(R u96 Z1244 96),(R u112 Z2378 112),Z6815,(R u96 Z1244 96)⟩,⟨(R u85 Z1509 85),(R u113 Z2927 113),Z7087,(R u85 Z1509 85)⟩⟩,⟨⟨(R u11 (R (R Z536 u3 3) u9 9) 11),(R u98 Z1956 98),Z3424,Z7453⟩,⟨Z1019,Z2217,Z4979,(R (R Z7813 u55 55) u119 119)⟩,⟨Z1307,(R u112 Z2437 112),Z6876,Z1307⟩,⟨(R u96 Z1600 96),(R Z2997 u114 114),(R (R Z7189 u10 10) u74 74),(R u96 Z1600 96)⟩⟩⟩,⟨⟨⟨Z173,Z1765,Z3086,(R (R Z7222 u10 10) u74 74)⟩,⟨(R Z669 u69 69),(R Z2024 u119 119),Z3644,Z7545⟩,⟨Z1095,(R u112 Z2286 112),(R (R Z6714 u10 10) u74 74),Z1095⟩,⟨Z1395,Z2659,(R (R Z6916 u10 10) u74 74),Z1395⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R u98 Z1846 98),(R Z3155 u117 117),(R (R Z7259 u10 10) u74 74)⟩,⟨(R u2 Z897 2),Z2083,Z3735,(R (R Z7708 u55 55) u119 119)⟩,⟨(R u85 Z1185 85),Z2336,(R (R Z6753 u10 10) u74 74),(R u85 Z1185 85)⟩,⟨(R u96 Z1456 96),Z2776,Z7036,(R u96 Z1456 96)⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z1896 u5 5) u33 33),Z3250,(R (R Z7276 u10 10) u74 74)⟩,⟨(R Z985 u81 81),Z2165,Z3855,(R (R Z7787 u55 55) u119 119)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R u112 Z2388 112),(R (R Z6835 u55 55) u119 119),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z1515,(R u113 Z2934 113),Z7105,Z1515⟩⟩,⟨⟨(R (R (R Z612 u74 74) u75 75) u80 80),(R u98 Z1963 98),Z3433,(R (R Z7470 u55 55) u119 119)⟩,⟨Z1025,Z2227,Z5091,(R (R Z7823 u55 55) u119 119)⟩,⟨Z1337,(R u112 Z2474 112),Z6883,Z1337⟩,⟨(R u96 Z1604 96),Z3030,(R (R (R (R Z7198 u10 10) u55 55) u74 74) u119 119),(R u96 Z1604 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),(R u96 Z1643 96),Z3044,(R (R Z7206 u10 10) u74 74)⟩,⟨Z628,Z1977,Z3498,(R (R Z7485 u55 55) u119 119)⟩,⟨Z1037,(R Z2240 u75 75),Z5235,(R (R Z7845 u55 55) u119 119)⟩,⟨(R Z1354 u74 74),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z6903 u10 10) u74 74),(R Z1354 u74 74)⟩⟩,⟨⟨(R Z193 u66 66),Z1797,(R Z3104 u128 128),(R (R Z7239 u10 10) u74 74)⟩,⟨(R (R Z723 u74 74) u80 80),(R Z2029 u119 119),Z3663,(R (R Z7584 u55 55) u119 119)⟩,⟨(R u85 Z1127 85),Z2314,Z6725,(R u85 Z1127 85)⟩,⟨(R Z1409 u75 75),Z2674,Z6986,(R Z1409 u75 75)⟩⟩,⟨⟨Z346,Z1854,Z3189,(R (R Z7265 u10 10) u74 74)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z2113,Z3769,(R (R Z7719 u55 55) u119 119)⟩,⟨(R u96 Z1229 96),Z2342,(R (R Z6759 u10 10) u74 74),(R u96 Z1229 96)⟩,⟨Z1499,(R (R Z2785 u114 114) u117 117),(R (R Z7045 u10 10) u74 74),Z1499⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z1920 u69 69) u97 97) u117 117),Z3320,(R (R Z7284 u10 10) u74 74)⟩,⟨Z992,(R u98 Z2179 98),Z3869,Z7794⟩,⟨Z1290,(R u112 Z2430 112),Z6854,Z1290⟩,⟨(R u96 Z1556 96),(R (R Z2971 u50 50) u57 57),Z7147,(R u96 Z1556 96)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u96 Z1649 96),Z3049,(R (R Z7213 u10 10) u74 74)⟩,⟨Z651,Z2004,Z3505,Z7500⟩,⟨Z1041,(R u112 Z2273 112),Z5287,Z1041⟩,⟨(R Z1359 u74 74),(R u113 Z2604 113),(R (R Z6909 u10 10) u74 74),(R Z1359 u74 74)⟩⟩,⟨⟨Z293,(R Z1812 u97 97),(R Z3130 u57 57),(R (R Z7243 u10 10) u74 74)⟩,⟨Z766,(R u112 Z2065 112),Z3670,Z7616⟩,⟨(R u85 Z1131 85),Z2327,(R (R Z6731 u10 10) u74 74),(R u85 Z1131 85)⟩,⟨(R u96 Z1440 96),(R Z2678 u114 114),(R (R Z7012 u55 55) u119 119),(R u96 Z1440 96)⟩⟩,⟨⟨(R Z352 u69 69),(R u98 Z1859 98),(R Z3205 u128 128),(R (R Z7269 u10 10) u74 74)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z2133 u97 97),Z3794,Z7769⟩,⟨(R u96 Z1238 96),(R u112 Z2375 112),(R (R Z6763 u10 10) u74 74),(R u96 Z1238 96)⟩,⟨Z1505,(R (R Z2891 u119 119) u128 128),(R (R (R (R Z7049 u10 10) u55 55) u74 74) u119 119),Z1505⟩⟩,⟨⟨(R u11 Z522 11),Z1934,Z3339,(R (R Z7291 u10 10) u74 74)⟩,⟨Z1016,(R u11 Z2204 11),Z3886,Z7803⟩,⟨(R Z1304 u81 81),(R u112 Z2434 112),Z6861,(R Z1304 u81 81)⟩,⟨(R u96 Z1560 96),(R Z2993 u114 114),(R (R Z7169 u55 55) u119 119),(R u96 Z1560 96)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z3080,(R (R Z7219 u10 10) u74 74)⟩,⟨(R Z665 u69 69),Z2016,Z3560,Z7540⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R u112 Z2280 112),Z5459,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u11 Z1376 11),(R u113 Z2617 113),(R (R (R (R Z6913 u10 10) u55 55) u74 74) u119 119),(R u11 Z1376 11)⟩⟩,⟨⟨(R Z297 u69 69),(R Z1817 u97 97),Z3147,(R (R Z7247 u10 10) u74 74)⟩,⟨(R Z774 u80 80),(R u112 Z2073 112),Z3704,(R (R Z7628 u55 55) u119 119)⟩,⟨(R u85 Z1175 85),Z2333,Z6746,(R u85 Z1175 85)⟩,⟨(R u96 Z1450 96),(R u49 Z2698 49),(R (R Z7027 u55 55) u119 119),(R u96 Z1450 96)⟩⟩,⟨⟨Z386,Z1885,(R Z3210 u128 128),(R (R Z7273 u10 10) u74 74)⟩,⟨Z980,Z2139,Z3847,Z7779⟩,⟨(R u96 Z1245 96),(R u112 Z2385 112),Z6817,(R u96 Z1245 96)⟩,⟨(R u85 Z1510 85),(R u113 Z2928 113),Z7096,(R u85 Z1510 85)⟩⟩,⟨⟨(R u11 (R (R Z538 u3 3) u9 9) 11),(R u98 Z1957 98),Z3427,Z7454⟩,⟨Z1022,Z2218,Z4985,(R (R Z7814 u55 55) u119 119)⟩,⟨Z1309,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z6877,Z1309⟩,⟨(R u96 Z1601 96),Z3006,(R (R Z7193 u10 10) u74 74),(R u96 Z1601 96)⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R (R Z1788 u3 3) u33 33) u51 51),Z3087,(R (R (R (R Z7223 u10 10) u55 55) u74 74) u119 119)⟩,⟨(R Z670 u69 69),Z2025,Z3645,(R (R Z7557 u55 55) u119 119)⟩,⟨Z1114,Z2295,Z6720,Z1114⟩,⟨Z1397,Z2661,Z6960,Z1397⟩⟩,⟨⟨Z332,(R u98 Z1847 98),(R Z3156 u117 117),(R (R Z7260 u10 10) u74 74)⟩,⟨(R (R Z905 u17 17) u50 50),(R (R (R Z2107 u9 9) u33 33) u57 57),Z3756,Z7709⟩,⟨(R u85 Z1186 85),Z2338,(R (R Z6755 u10 10) u74 74),(R u85 Z1186 85)⟩,⟨(R u96 Z1457 96),Z2780,(R (R Z7039 u10 10) u74 74),(R u96 Z1457 96)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z1897 u5 5) u33 33),(R (R Z3258 u119 119) u128 128),(R (R Z7278 u10 10) u74 74)⟩,⟨(R Z986 u81 81),(R u98 Z2167 98),Z3856,Z7789⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R u112 Z2389 112),Z6836,(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u96 Z1546 96),(R u113 Z2936 113),Z7106,(R u96 Z1546 96)⟩⟩,⟨⟨(R (R (R Z614 u74 74) u75 75) u80 80),(R u98 Z1967 98),Z3439,Z7472⟩,⟨Z1027,Z2229,Z5097,Z7824⟩,⟨Z1338,(R u112 Z2477 112),(R (R Z6884 u10 10) u74 74),Z1338⟩,⟨(R u96 Z1605 96),Z3033,(R (R Z7199 u10 10) u74 74),(R u96 Z1605 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),(R u96 Z1644 96),Z3046,(R (R Z7208 u10 10) u74 74)⟩,⟨Z634,Z1984,Z3500,Z7486⟩,⟨Z1038,(R u48 Z2253 48),Z5241,Z7848⟩,⟨(R Z1356 u74 74),(R u113 Z2512 113),(R (R Z6904 u10 10) u74 74),(R Z1356 u74 74)⟩⟩,⟨⟨Z247,Z1799,Z3105,(R (R Z7240 u10 10) u74 74)⟩,⟨Z724,(R u112 Z2058 112),Z3665,Z7599⟩,⟨(R u85 Z1128 85),Z2315,(R (R Z6727 u55 55) u119 119),(R u85 Z1128 85)⟩,⟨(R Z1410 u75 75),(R Z2675 u114 114),(R (R Z6988 u55 55) u119 119),(R Z1410 u75 75)⟩⟩,⟨⟨(R Z347 u69 69),(R u98 Z1856 98),Z3190,(R (R Z7266 u10 10) u74 74)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z2116,Z3771,(R (R Z7723 u55 55) u119 119)⟩,⟨(R u96 Z1232 96),Z2343,(R (R (R (R Z6760 u10 10) u55 55) u74 74) u119 119),(R u96 Z1232 96)⟩,⟨(R u85 Z1500 85),(R Z2786 u114 114),(R (R Z7046 u10 10) u74 74),(R u85 Z1500 85)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R (R (R Z1922 u69 69) u97 97) u117 117),Z3322,(R (R (R (R Z7287 u10 10) u55 55) u74 74) u119 119)⟩,⟨Z993,(R Z2185 u74 74),Z3870,Z7796⟩,⟨Z1292,(R u112 Z2431 112),Z6856,Z1292⟩,⟨(R u96 Z1557 96),Z2978,Z7151,(R u96 Z1557 96)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u96 Z1652 96),Z3050,(R (R Z7214 u10 10) u74 74)⟩,⟨Z654,Z2007,Z3506,Z7515⟩,⟨(R u85 Z1070 85),(R u112 Z2274 112),Z5289,(R u85 Z1070 85)⟩,⟨Z1360,(R u113 Z2605 113),(R (R Z6910 u10 10) u74 74),Z1360⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R Z1813 u97 97),(R Z3131 u57 57),(R (R (R (R Z7244 u10 10) u55 55) u74 74) u119 119)⟩,⟨(R (R Z771 u75 75) u80 80),(R u112 Z2067 112),Z3699,(R (R Z7619 u55 55) u119 119)⟩,⟨Z1134,Z2328,Z6735,Z1134⟩,⟨(R u96 Z1444 96),(R Z2680 u114 114),Z7013,(R u96 Z1444 96)⟩⟩,⟨⟨Z353,(R u98 Z1860 98),(R Z3206 u128 128),(R (R Z7270 u10 10) u74 74)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z2134 u97 97),Z3810,Z7771⟩,⟨(R u96 Z1241 96),(R u112 Z2376 112),Z6793,(R u96 Z1241 96)⟩,⟨(R u85 Z1506 85),(R u113 Z2921 113),(R (R Z7050 u10 10) u74 74),(R u85 Z1506 85)⟩⟩,⟨⟨(R u11 Z531 11),(R u98 Z1951 98),Z3385,(R (R Z7292 u10 10) u74 74)⟩,⟨Z1017,(R u11 Z2205 11),Z4778,(R (R Z7808 u55 55) u119 119)⟩,⟨(R Z1305 u81 81),(R u112 Z2435 112),Z6869,(R Z1305 u81 81)⟩,⟨(R u32 Z1582 32),(R Z2994 u114 114),Z7172,(R u32 Z1582 32)⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z3081,(R (R Z7220 u10 10) u74 74)⟩,⟨(R Z666 u69 69),Z2018,Z3561,(R (R Z7542 u55 55) u119 119)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R u112 Z2281 112),Z5592,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u11 Z1380 11),(R Z2626 u119 119),(R (R Z6914 u10 10) u74 74),(R u11 Z1380 11)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1818,(R Z3152 u117 117),(R (R Z7257 u10 10) u74 74)⟩,⟨(R (R Z775 u75 75) u80 80),(R u112 Z2074 112),Z3706,(R (R Z7629 u55 55) u119 119)⟩,⟨(R u85 Z1177 85),Z2334,(R (R Z6750 u10 10) u74 74),(R u85 Z1177 85)⟩,⟨(R u96 Z1451 96),Z2734,(R (R Z7032 u55 55) u119 119),(R u96 Z1451 96)⟩⟩,⟨⟨Z392,(R (R Z1893 u5 5) u33 33),Z3211,(R (R (R (R Z7274 u10 10) u55 55) u74 74) u119 119)⟩,⟨(R Z983 u81 81),(R (R Z2162 u10 10) u34 34),Z3852,Z7781⟩,⟨(R u96 Z1247 96),(R u112 Z2386 112),Z6830,(R u96 Z1247 96)⟩,⟨Z1511,(R u113 Z2930 113),Z7102,Z1511⟩⟩,⟨⟨Z565,Z1960,Z3428,Z7460⟩,⟨Z1023,Z2223,Z5058,Z7817⟩,⟨Z1316,(R u112 Z2472 112),(R (R Z6879 u55 55) u119 119),Z1316⟩,⟨(R u96 Z1602 96),(R (R Z3023 u51 51) u57 57),(R (R Z7194 u10 10) u74 74),(R u96 Z1602 96)⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z3099 u128 128),(R (R Z7224 u10 10) u74 74)⟩,⟨Z671,(R Z2026 u119 119),Z3647,(R (R Z7562 u55 55) u119 119)⟩,⟨(R u85 Z1122 85),Z2300,Z6722,(R u85 Z1122 85)⟩,⟨Z1399,Z2663,Z6963,Z1399⟩⟩,⟨⟨Z335,(R u98 Z1848 98),(R Z3157 u117 117),(R (R (R (R Z7261 u10 10) u55 55) u74 74) u119 119)⟩,⟨Z920,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3759,Z7712⟩,⟨(R u85 Z1188 85),Z2339,(R (R Z6756 u10 10) u74 74),(R u85 Z1188 85)⟩,⟨Z1466,(R (R Z2781 u114 114) u117 117),(R (R Z7040 u10 10) u74 74),Z1466⟩⟩,⟨⟨(R Z405 u80 80),Z1899,(R Z3260 u128 128),(R (R (R (R Z7279 u10 10) u55 55) u74 74) u119 119)⟩,⟨(R Z988 u81 81),Z2168,Z3857,Z7790⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R u48 Z2411 48),Z6837,(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u96 Z1547 96),(R u113 Z2937 113),Z7122,(R u96 Z1547 96)⟩⟩,⟨⟨Z618,(R u98 Z1968 98),Z3446,Z7473⟩,⟨Z1029,Z2232,Z5196,(R (R Z7829 u55 55) u119 119)⟩,⟨Z1340,(R u112 Z2478 112),Z6888,Z1340⟩,⟨(R u96 Z1606 96),Z3035,(R (R Z7200 u10 10) u74 74),(R u96 Z1606 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14565 ok14565)
