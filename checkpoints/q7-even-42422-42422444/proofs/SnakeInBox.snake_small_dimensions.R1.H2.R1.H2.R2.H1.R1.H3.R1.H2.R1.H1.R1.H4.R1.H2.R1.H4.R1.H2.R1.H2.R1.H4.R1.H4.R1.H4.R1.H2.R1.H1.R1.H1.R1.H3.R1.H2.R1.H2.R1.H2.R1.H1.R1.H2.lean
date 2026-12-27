import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s25598 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 9150422816960100646942) (lf 1138821) (lf 1138821)) (node (lf 8781505959783715651726) (lf 130852689133590) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 50033618231379) (lf 891794094777614356) (lf 50033618231379) (lf 50033618231379)) (lf 140204310192311)) (node (node (lf 2080514063) (lf 9298086850338686091310) (lf 2080514063) (lf 2080514063)) (node (lf 16711622809) (lf 141300398063666) (lf 16711622809) (lf 16711622809)) (node (lf 1108007568621101254) (lf 909817289648668694) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3522841)) (node (node (lf 14563877013) (lf 9150512912042392404040) (lf 14563877013) (lf 14563877013)) (node (lf 2105533) (lf 1098955282677153804) (lf 2105533) (lf 2105533)) (node (lf 17114587351) (lf 1044928579017981978) (lf 17114587351) (lf 17114587351)) (lf 3539325)) (node (node (lf 12215238824) (lf 891801246301208588) (lf 12215238824) (lf 12215238824)) (node (lf 129206375243915) (lf 765690004797341710) (lf 129206375243915) (lf 129206375243915)) (node (lf 69826572574799) (lf 9076707901557701165092) (lf 69826572574799) (lf 69826572574799)) (lf 6198817663272125448220))) (node (node (node (lf 13221798021) (lf 9150368779262130241576) (lf 13221798021) (lf 13221798021)) (node (lf 32439284441139) (lf 10804936730) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206032956583854226) (lf 1107966880112656404) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 9445854496202495295672)) (node (node (lf 783713206245908618) (lf 8043618184630142189620) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12617998506) (lf 1157540566109143108) (lf 12617998506) (lf 12617998506)) (node (lf 16711885001) (lf 108856349179926) (lf 16711885001) (lf 16711885001)) (lf 3506477)) (node (node (lf 85837127537679366701088780) (lf 9371927886321861476428) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 5637734469) (lf 9076563773175485513740) (lf 5637734469) (lf 5637734469)) (node (lf 1810641) (lf 1098986069003108378) (lf 1810641) (lf 1810641)) (lf 1144052856904466556)) (node (node (lf 1908905) (lf 88520215904270) (lf 1908905) (lf 1908905)) (node (lf 112713566560397) (lf 8781388847497343172622) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144045712696787118) (lf 7748524317148222898218) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 6862972507520915324956))) (node (node (node (lf 109962438312080) (lf 9150548923247225389096) (lf 109962438312080) (lf 109962438312080)) (node (lf 101716973625493) (lf 141303216979994) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470319301) (lf 945837291111596052) (lf 134704470319301) (lf 134704470319301)) (lf 1153060609204125884)) (node (node (lf 46731190542357) (lf 9371909859828724056118) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980091061) (lf 1157560357721391178) (lf 16980091061) (lf 16980091061)) (node (lf 122060556427466) (lf 1098987168514752534) (lf 122060556427466) (lf 122060556427466)) (lf 3391821)) (node (node (lf 34636696838159) (lf 9298140915524447191126) (lf 34636696838159) (lf 34636696838159)) (node (lf 117661167575234) (lf 8781559983183671934988) (lf 117661167575234) (lf 117661167575234)) (node (lf 66527500509225) (lf 1071984262045827098) (lf 66527500509225) (lf 66527500509225)) (lf 6863008529720864587792)) (node (node (lf 33538124898341) (lf 88520618360852) (lf 33538124898341) (lf 33538124898341)) (node (lf 131405666967751) (lf 1044913185855258638) (lf 131405666967751) (lf 131405666967751)) (node (lf 66528305913909) (lf 1071964470836232242) (lf 66528305913909) (lf 66528305913909)) (lf 9150422815860589019164))) (node (node (node (lf 112709673787531) (lf 9372080991117006307372) (lf 112709673787531) (lf 112709673787531)) (node (lf 135252682408119) (lf 93469293297706) (lf 135252682408119) (lf 135252682408119)) (node (lf 47834326425623) (lf 9076843000750429503508) (lf 47834326425623) (lf 47834326425623)) (lf 2105585)) (node (node (lf 7822230218758660702340) (lf 9298086856935755857978) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 17114325167) (lf 7748272099076415275020) (lf 17114325167) (lf 17114325167)) (node (lf 14832804045) (lf 1108019656671526934) (lf 14832804045) (lf 14832804045)) (lf 3441009)) (node (node (lf 1319065) (lf 141302814277665) (lf 1319065) (lf 1319065)) (node (lf 128107132035269) (lf 8781316789903305113614) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943787) (lf 1071946878650040356) (lf 16040943787) (lf 16040943787)) (lf 5829873772398985314328)) (node (node (lf 6936768500368374268044) (lf 1157559254585868308) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465229) (lf 9002920913168100835342) (lf 5436465229) (lf 5436465229)) (node (lf 2023543) (lf 7748542345840383574084) (lf 2023543) (lf 2023543)) (lf 6862963501421172195358)))) (node (node (node (node (lf 1597579) (lf 8043699237328807100446) (lf 1597579) (lf 1597579)) (node (lf 3288702993) (lf 141303619682326) (lf 3288702993) (lf 3288702993)) (node (lf 6040502355) (lf 1071938082556788756) (lf 6040502355) (lf 6040502355)) (lf 1144050661371592886)) (node (node (lf 43433863553039) (lf 9150566940944269787182) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094124059) (lf 141301337702450) (lf 4094124059) (lf 4094124059)) (node (lf 5973401625) (lf 1098968476816801814) (lf 5973401625) (lf 5973401625)) (lf 3473693)) (node (node (lf 50031738724379) (lf 9150566955237920948296) (lf 50031738724379) (lf 50031738724379)) (node (lf 1450145) (lf 76969169600524) (lf 1450145) (lf 1450145)) (node (lf 17114587295) (lf 107756703334426) (lf 17114587295) (lf 17114587295)) (lf 3506559)) (node (node (lf 1384489) (lf 1098966829160628236) (lf 1384489) (lf 1384489)) (node (lf 8634004080183119200394) (lf 909805195020681230) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69276749652014) (lf 891806189405749290) (lf 69276749652014) (lf 69276749652014)) (lf 7379409283991684235292))) (node (node (node (lf 10268844165) (lf 8855274917277769089064) (lf 10268844165) (lf 10268844165)) (node (lf 3892756531) (lf 141300532297754) (lf 3892756531) (lf 3892756531)) (node (lf 51132995625029) (lf 7748371182666264117268) (lf 51132995625029) (lf 51132995625029)) (lf 8523571259)) (node (node (lf 927837191354310794) (lf 8043735278220454035508) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8389107771) (lf 1157559257807093828) (lf 8389107771) (lf 8389107771)) (node (lf 6241869899) (lf 130849266090006) (lf 6241869899) (lf 6241869899)) (lf 3375425)) (node (node (lf 103914386137229) (lf 8043744299713359953998) (lf 103914386137229) (lf 103914386137229)) (node (lf 117111747289221) (lf 1071933684510507020) (lf 117111747289221) (lf 117111747289221)) (node (lf 2105561) (lf 1071965570347876378) (lf 2105561) (lf 2105561)) (lf 6641530507245635469328)) (node (node (lf 31888924573739) (lf 1157533965415399438) (lf 31888924573739) (lf 31888924573739)) (node (lf 13758931085) (lf 7231889366900686536718) (lf 13758931085) (lf 13758931085)) (node (lf 13577380161132323012656) (lf 7748542331546732412970) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 7822230220953321111580))) (node (node (node (lf 11476787339) (lf 9372026945722454507560) (lf 11476787339) (lf 11476787339)) (node (lf 846777897163456660) (lf 141303753916442) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 119311307415701) (lf 7453376399873705295892) (lf 119311307415701) (lf 119311307415701)) (lf 8523735103)) (node (node (lf 99516071190675) (lf 9372062982216054931510) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228341807) (lf 1157555961688080488) (lf 4228341807) (lf 4228341807)) (node (lf 6241869901) (lf 1071967769371164694) (lf 6241869901) (lf 6241869901)) (lf 3424597)) (node (node (lf 86441664369572614550765582) (lf 9150666044325327929434) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 57729796874309) (lf 8781596011980690964492) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905372803241) (lf 1108016358136594458) (lf 136905372803241) (lf 136905372803241)) (lf 7896044212248988041232)) (node (node (lf 11068316686594672459788) (lf 1157518572655034388) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 113813078204559) (lf 7305793436785970806798) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104664576213) (lf 1071965570347876402) (lf 139104664576213) (lf 139104664576213)) (lf 9371864809538799108124))) (node (node (node (lf 95118293082253) (lf 8855274920576303972398) (lf 95118293082253) (lf 95118293082253)) (node (lf 8120639541) (lf 891806195512819754) (lf 8120639541) (lf 8120639541)) (node (lf 103367511432038939215052822) (lf 107756703137814) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3514795)) (node (node (lf 30238650343447) (lf 9371909862027747311674) (lf 30238650343447) (lf 30238650343447)) (node (lf 499761) (lf 666609712141336588) (lf 499761) (lf 499761)) (node (lf 16980353181) (lf 891802890870751258) (lf 16980353181) (lf 16980353181)) (lf 3539313)) (node (node (lf 2953117733) (lf 1157503178955145228) (lf 2953117733) (lf 2953117733)) (node (lf 15638077641) (lf 738668406630432782) (lf 15638077641) (lf 15638077641)) (node (lf 16980467917) (lf 7748515306650433257508) (lf 16980467917) (lf 16980467917)) (lf 8043492068447412797464)) (node (node (lf 61026049810447) (lf 90170758299670) (lf 61026049810447) (lf 61026049810447)) (node (lf 7583965257) (lf 9076743918260092289038) (lf 7583965257) (lf 7583965257)) (node (lf 69277286588502) (lf 9076870048736472842308) (lf 69277286588502) (lf 69277286588502)) (lf 6862999530218191224862)))) (node (node (node (node (lf 1220741) (lf 8855419026968287068190) (lf 1220741) (lf 1220741)) (node (lf 7583703057) (lf 141303753916438) (lf 7583703057) (lf 7583703057)) (node (lf 120410819158163) (lf 81367216111636) (lf 120410819158163) (lf 120410819158163)) (lf 113643749955258445950943288)) (node (node (lf 43433863667727) (lf 9298239972726016966702) (lf 43433863667727) (lf 43433863667727)) (node (lf 32439015923739) (lf 141303619682354) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973286937) (lf 891806189405683734) (lf 5973286937) (lf 5973286937)) (lf 3490079)) (node (node (lf 49481915809819) (lf 9372026963314640552008) (lf 49481915809819) (lf 49481915809819)) (node (lf 1614019) (lf 945832893064888332) (lf 1614019) (lf 1614019)) (node (lf 729169) (lf 127550328553498) (lf 729169) (lf 729169)) (lf 981891931620196380)) (node (node (lf 11879653541) (lf 725160913396727822) (lf 11879653541) (lf 11879653541)) (node (lf 44535388921925) (lf 1098956382188814350) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203907735727) (lf 1071950177184923690) (lf 140203907735727) (lf 140203907735727)) (lf 9297870667660967264284))) (node (node (node (lf 11342651537) (lf 7600959370658021179432) (lf 11342651537) (lf 11342651537)) (node (lf 29140480991253) (lf 141301337702426) (lf 29140480991253) (lf 29140480991253)) (node (lf 51132995510293) (lf 7305676346494193844244) (lf 51132995510293) (lf 51132995510293)) (lf 8456454202)) (node (node (lf 10035389090458612408332) (lf 9372026952319524274228) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 4094009373) (lf 1157552660871446598) (lf 4094009373) (lf 4094009373)) (node (lf 50033349713947) (lf 909834881834975254) (lf 50033349713947) (lf 50033349713947)) (lf 3506497)) (node (node (lf 8117414157133615890572) (lf 9371927887421373104206) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 954875284410613892) (lf 7748515293456293724172) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9445732885817342951584) (lf 1044946171204288538) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 9371648630159615164432)) (node (node (lf 102816082665643) (lf 1157555955648282638) (lf 102816082665643) (lf 102816082665643)) (node (lf 52232104534087) (lf 8560054940210190172174) (lf 52232104534087) (lf 52232104534087)) (node (lf 9445818464106941382832) (lf 8781596028473365381162) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 9371765730346996776988))) (node (node (node (lf 1155085) (lf 9371765739143089799212) (lf 1155085) (lf 1155085)) (node (lf 1098981675319459988) (lf 1157533966891794468) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9003002018649834406084) (lf 9076689878363098628116) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2105473)) (node (node (lf 117110136283283) (lf 9150485882748046737466) (lf 117110136283283) (lf 117110136283283)) (node (lf 8523341871) (lf 1157560360137310318) (lf 8523341871) (lf 8523341871)) (node (lf 6241820701) (lf 1071972167417741334) (lf 6241820701) (lf 6241820701)) (lf 3408225)) (node (node (lf 999903581619609742) (lf 9372063002007264231514) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 114912455614661) (lf 666610811921399822) (lf 114912455614661) (lf 114912455614661)) (node (lf 136355549880488) (lf 7305676355290286866468) (lf 136355549880488) (lf 136355549880488)) (lf 9371783738148436525072)) (node (node (lf 11611234469) (lf 1157532866306408468) (lf 11611234469) (lf 11611234469)) (node (lf 122609439662223) (lf 9076680867865308987406) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104933028021) (lf 1071967769371164722) (lf 139104933028021) (lf 139104933028021)) (lf 8855419025868775440412))) (node (node (node (lf 112711552966797) (lf 7600959373956556062766) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416639157) (lf 945849391041364010) (lf 12416639157) (lf 12416639157)) (node (lf 122609976631495) (lf 127550328356886) (lf 122609976631495) (lf 122609976631495)) (lf 3440913)) (node (node (lf 5838725143) (lf 9371927876426256826426) (lf 5838725143) (lf 5838725143)) (node (lf 96718788214909369626001440) (lf 9076464693983683182604) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604055) (lf 1071946878649925658) (lf 8523604055) (lf 8523604055)) (lf 3473785)) (node (node (lf 95119098552453) (lf 88520081489932) (lf 95119098552453) (lf 95119098552453)) (node (lf 49483258363979) (lf 891790796242731022) (lf 49483258363979) (lf 49483258363979)) (node (lf 16174915757) (lf 7748524313849688014884) (lf 16174915757) (lf 16174915757)) (lf 7527109335172172431384)) (node (node (lf 16040468655) (lf 93467145748502) (lf 16040468655) (lf 16040468655)) (node (lf 14027448521) (lf 9003083042754686468110) (lf 14027448521) (lf 14027448521)) (node (lf 140204444672243) (lf 9076870052035007725642) (lf 140204444672243) (lf 140204444672243)) (lf 9371765731446508404766)))) (node (node (node (node (lf 11074117765) (lf 9372026940224896368670) (lf 11074117765) (lf 11074117765)) (node (lf 16174686383) (lf 141298250317850) (lf 16174686383) (lf 16174686383)) (node (lf 133605361344659) (lf 945837291111399444) (lf 133605361344659) (lf 133605361344659)) (lf 136905775554793)) (node (node (lf 96217938911371) (lf 9371765743541136310324) (lf 96217938911371) (lf 96217938911371)) (node (lf 104466222637226) (lf 1157533969039278148) (lf 104466222637226) (lf 104466222637226)) (node (lf 16711885015) (lf 1071950177184858134) (lf 16711885015) (lf 16711885015)) (lf 3506473)) (node (node (lf 51129237069845) (lf 8043708269816829296716) (lf 51129237069845) (lf 51129237069845)) (node (lf 1613893) (lf 7305649320498383061004) (lf 1613893) (lf 1613893)) (node (lf 1827025) (lf 891820483057057818) (lf 1827025) (lf 1827025)) (lf 1144021519950659638)) (node (node (lf 1450153) (lf 141296773840910) (lf 1450153) (lf 1450153)) (node (lf 12249052440094493409292) (lf 7231862345302922264590) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1144046262788374734) (lf 7748515309948968140842) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 6862963500321660567580))) (node (node (node (lf 92369178460292) (lf 8855364989270316662824) (lf 92369178460292) (lf 92369178460292)) (node (lf 64325524299813) (lf 141302814277658) (lf 64325524299813) (lf 64325524299813)) (node (lf 102762974726248130400518164) (lf 9002776801278559600660) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 14020102025498824769596)) (node (node (lf 14161191059) (lf 9297996782744185028662) (lf 14161191059) (lf 14161191059)) (node (lf 12685107373) (lf 1157540566511796298) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066955) (lf 1107993268392067094) (lf 122610245066955) (lf 122610245066955)) (lf 3424585)) (node (node (lf 52228882915351) (lf 9372062995410194464846) (lf 52228882915351) (lf 52228882915351)) (node (lf 5839118407) (lf 7453376395475658784780) (lf 5839118407) (lf 5839118407)) (node (lf 1908841) (lf 1044950569250865178) (lf 1908841) (lf 1908841)) (lf 9371720687753653223440)) (node (node (lf 1053937981860438154) (lf 1107974028549603342) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 61028197523471) (lf 882783596854001678) (lf 61028197523471) (lf 61028197523471)) (node (lf 135256306770130) (lf 9076870034442821681194) (lf 135256306770130) (lf 135256306770130)) (lf 7822257242551085383708))) (node (node (node (lf 42334217805837) (lf 8855364991469339918380) (lf 42334217805837) (lf 42334217805837)) (node (lf 65425170161715) (lf 1157555957124677668) (lf 65425170161715) (lf 65425170161715)) (node (lf 1761367) (lf 8781596016378737475604) (lf 1761367) (lf 1761367)) (lf 1056881)) (node (node (lf 117110136348821) (lf 8043699252721969889338) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819292335) (lf 6272532573176966791180) (lf 12819292335) (lf 12819292335)) (node (lf 14832853205) (lf 1099005860212703254) (lf 14832853205) (lf 14832853205)) (lf 3514795)) (node (node (lf 270361) (lf 9372081028500401651824) (lf 270361) (lf 270361)) (node (lf 128107132035271) (lf 7305577264003856629774) (lf 128107132035271) (lf 128107132035271)) (node (lf 1958123) (lf 882795691481907236) (lf 1958123) (lf 1958123)) (lf 9298140877041540218896)) (node (node (lf 11879686285) (lf 1157540562887917588) (lf 11879686285) (lf 11879686285)) (node (lf 8781587041621250719886) (lf 9002902898769591320590) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1135043461982863540) (lf 1098993765584617522) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 9372026939125384740892))) (node (node (node (lf 7527046286980976582794) (lf 8855355985369596788782) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12416622761) (lf 1098971778372239402) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571270) (lf 765702099425329174) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3408153)) (node (node (lf 84628054252200188107210772) (lf 9372062984415078187066) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 2105535) (lf 891789696731103244) (lf 2105535) (lf 2105535)) (node (lf 14967070935) (lf 882798990016725018) (lf 14967070935) (lf 14967070935)) (lf 3391869)) (node (node (lf 94569275629700) (lf 765700456734605324) (lf 94569275629700) (lf 94569275629700)) (node (lf 120410416455883) (lf 1071934784021905422) (lf 120410416455883) (lf 120410416455883)) (node (lf 131957100478636) (lf 7748542328248197529636) (lf 131957100478636) (lf 131957100478636)) (lf 9371864807339775852568)) (node (node (lf 131403384971407) (lf 108862456250390) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027432081) (lf 738671705165316116) (lf 14027432081) (lf 14027432081)) (lf 136905775308983) (lf 7822257243650597011486))))) (node (node (node (node (node (lf 1204357) (lf 9297996769550045495326) (lf 1204357) (lf 1204357)) (node (lf 3288719377) (lf 141303216979990) (lf 3288719377) (lf 3288719377)) (node (lf 49483795300435) (lf 909808493555531796) (lf 49483795300435) (lf 49483795300435)) (lf 1144050661371822294)) (node (node (lf 3154255887) (lf 9371873826633658515502) (lf 3154255887) (lf 3154255887)) (node (lf 1531963) (lf 108862456250418) (lf 1531963) (lf 1531963)) (node (lf 1108007568553951430) (lf 945846087204503574) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3375389)) (node (node (lf 972878685320454292) (lf 9371873840927309676616) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1515697) (lf 1107962482066112524) (lf 1515697) (lf 1515697)) (node (lf 14967038111) (lf 1071950177184858138) (lf 14967038111) (lf 14967038111)) (lf 3359103)) (node (node (lf 1425576) (lf 1157533965281181708) (lf 1425576) (lf 1425576)) (node (lf 129207314800843) (lf 78068681228302) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826572574767) (lf 8781596025174830497828) (lf 69826572574767) (lf 69826572574767)) (lf 6346391615862070296604))) (node (node (node (lf 188431) (lf 9371765736944066543656) (lf 188431) (lf 188431)) (node (lf 31889461510195) (lf 17247387674) (lf 31889461510195) (lf 31889461510195)) (node (lf 8929206034056095482002) (lf 6272631656766815633428) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 8523849819)) (node (node (lf 927828394321764490) (lf 9150485879449511854132) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12752216234) (lf 1157552660737228868) (lf 12752216234) (lf 12752216234)) (node (lf 14564270233) (lf 111055640870934) (lf 14564270233) (lf 14564270233)) (lf 3359023)) (node (node (lf 85837127663781805736280084) (lf 9372026965513663807564) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5637767237) (lf 891789696731332620) (lf 5637767237) (lf 5637767237)) (node (lf 2105565) (lf 1107993268392067098) (lf 2105565) (lf 2105565)) (lf 6862873421732043227152)) (node (node (lf 15637749925) (lf 882794047180668942) (lf 15637749925) (lf 15637749925)) (node (lf 14832738507) (lf 9002749776382260445198) (lf 14832738507) (lf 14832738507)) (node (lf 1974385) (lf 8781541985277836836906) (lf 1974385) (lf 1974385)) (lf 8043564128240474112028))) (node (node (node (lf 9597722763) (lf 9298140890235679752232) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025317) (lf 134151224066074) (lf 134702591025317) (lf 134702591025317)) (node (lf 117112149942421) (lf 1098959680723894292) (lf 117112149942421) (lf 117112149942421)) (lf 2089087)) (node (node (lf 46732801155093) (lf 9298140897932261146678) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992669) (lf 1157552661676752978) (lf 12684992669) (lf 12684992669)) (node (lf 120960977617098) (lf 1107994367903711254) (lf 120960977617098) (lf 120960977617098)) (lf 3457357)) (node (node (lf 52228882882575) (lf 9150666042126304673878) (lf 52228882882575) (lf 52228882882575)) (node (lf 117661570228418) (lf 9002920912068589207564) (lf 117661570228418) (lf 117661570228418)) (node (lf 61579698176040) (lf 1099005860212703258) (lf 61579698176040) (lf 61579698176040)) (lf 9371765723749927010320)) (node (node (lf 24741897609229) (lf 738678859507204116) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858267791) (lf 1071934784022134798) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727329169461) (lf 1107993268392067122) (lf 68727329169461) (lf 68727329169461)) (lf 9297996768450533867548))) (node (node (node (lf 95118293049483) (lf 9371756733043346669614) (lf 95118293049483) (lf 95118293049483)) (node (lf 3825655833) (lf 141298653085738) (lf 3825655833) (lf 3825655833)) (node (lf 65426781003799) (lf 90162369609750) (lf 65426781003799) (lf 65426781003799)) (lf 3416479)) (node (node (lf 7822230220957683957892) (lf 9371873833230728282170) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516157) (lf 8781289767206029213708) (lf 516157) (lf 516157)) (node (lf 16980353237) (lf 765702099425329178) (lf 16980353237) (lf 16980353237)) (lf 3457393)) (node (node (lf 1319057) (lf 141303619682337) (lf 1319057) (lf 1319057)) (node (lf 128107668906181) (lf 9002677718788222386190) (lf 128107668906181) (lf 128107668906181)) (node (lf 15772246187) (lf 1107975676205875236) (lf 15772246187) (lf 15772246187)) (lf 6862891440528599253016)) (node (node (lf 1433647) (lf 1157560354097512468) (lf 1433647) (lf 1433647)) (node (lf 5436465169) (lf 9076707889463073259534) (lf 5436465169) (lf 5436465169)) (node (lf 69827109511223) (lf 9002920942854914785348) (lf 69827109511223) (lf 69827109511223)) (lf 8043555122140730982430)))) (node (node (node (node (lf 1597587) (lf 8043708244528061857822) (lf 1597587) (lf 1597587)) (node (lf 7583703085) (lf 135247849332758) (lf 7583703085) (lf 7583703085)) (node (lf 120410953392339) (lf 1098959680723664916) (lf 120410953392339) (lf 120410953392339)) (lf 1144050111280234678)) (node (node (lf 3154370575) (lf 9298140893534214635566) (lf 3154370575) (lf 3154370575)) (node (lf 4228341811) (lf 141302814277682) (lf 4228341811) (lf 4228341811)) (node (lf 8120901717) (lf 1107975676205760534) (lf 8120901717) (lf 8120901717)) (lf 3490077)) (node (node (lf 50031738740763) (lf 9298140907827865796680) (lf 50031738740763) (lf 50031738740763)) (node (lf 2105521) (lf 882782497342177292) (lf 2105521) (lf 2105521)) (node (lf 778333) (lf 108856349179930) (lf 778333) (lf 778333)) (lf 981891930814890000)) (node (node (lf 1333096279248805924) (lf 1157559254048997388) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 8634058123378647646346) (lf 945833992576516110) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 61580100878382) (lf 909820588183666730) (lf 61580100878382) (lf 61580100878382)) (lf 8043492070646436053020))) (node (node (node (lf 11342585989) (lf 9150422822457658785832) (lf 11342585989) (lf 11342585989)) (node (lf 1482805) (lf 111061479538714) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 8781388850795878055956) (lf 64327135158341) (lf 64327135158341)) (lf 8456732762)) (node (node (lf 1187857) (lf 9150566944242804670516) (lf 1187857) (lf 1187857)) (node (lf 4094074925) (lf 1157560357318737988) (lf 4094074925) (lf 4094074925)) (node (lf 6376087635) (lf 134148203626518) (lf 6376087635) (lf 6376087635)) (lf 3408193)) (node (node (lf 846764701413179532) (lf 9298122896727891165262) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 954875284611965122) (lf 1098955282677383180) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1777825) (lf 1098987168514752538) (lf 1777825) (lf 1777825)) (lf 6862891436130552741904)) (node (node (lf 3087368235) (lf 1157536164438687758) (lf 3087368235) (lf 3087368235)) (node (lf 14832738445) (lf 7305676343195658960910) (lf 14832738445) (lf 14832738445)) (node (lf 13577380161131920359472) (lf 8781559999676346351658) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 8043591149838238384156))) (node (node (node (lf 13624270987) (lf 9298275998224501112872) (lf 13624270987) (lf 13624270987)) (node (lf 1098981675520925860) (lf 1157518573728776228) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134705007206597) (lf 7748524305053594992660) (lf 134705007206597) (lf 134705007206597)) (lf 115457138711701987074490430)) (node (node (lf 117108257235091) (lf 9372080996614564446262) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228341791) (lf 1157559260223012968) (lf 4228341791) (lf 4228341791)) (node (lf 8389369947) (lf 1098989367538040854) (lf 8389369947) (lf 8389369947)) (lf 3539285)) (node (node (lf 122056529404046) (lf 9298239996915272777818) (lf 122056529404046) (lf 122056529404046)) (node (lf 99135754527527676485877828) (lf 9076743917160580661260) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789159081) (lf 1108019656671526938) (lf 132506789159081) (lf 132506789159081)) (lf 8043618164838932889616)) (node (node (lf 97318390292645) (lf 88520618557460) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609439694991) (lf 7748515294555805351950) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104664576181) (lf 1098987168514752562) (lf 139104664576181) (lf 139104664576181)) (lf 8043708243428550230044))) (node (node (node (lf 112710479126669) (lf 9150422825756193669166) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825541145) (lf 1157533967294447658) (lf 3825541145) (lf 3825541145)) (node (lf 119311441748167) (lf 108856348983318) (lf 119311441748167) (lf 119311441748167)) (lf 3547567)) (node (node (lf 47830836387863) (lf 8855419042361449857082) (lf 47830836387863) (lf 47830836387863)) (node (lf 466993) (lf 7305577262904345001996) (lf 466993) (lf 466993)) (node (lf 6376087639) (lf 909817289648668698) (lf 6376087639) (lf 6376087639)) (lf 3408249)) (node (node (lf 3489988645) (lf 666609712879534092) (lf 3489988645) (lf 3489988645)) (node (lf 15638143177) (lf 765690004797308942) (lf 15638143177) (lf 15638143177)) (node (lf 15772262573) (lf 8781532974780047196196) (lf 15772262573) (lf 15772262573)) (lf 6862972505321892069400)) (node (node (lf 11142328850567662002190) (lf 141298250317846) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 5436416017) (lf 8781695092272004923406) (lf 5436416017) (lf 5436416017)) (node (lf 69277286588470) (lf 7748542346939895201862) (lf 69277286588470) (lf 69277286588470)) (lf 8043591150937750011934)))) (node (node (node (node (lf 1351813) (lf 9150566932148176764958) (lf 1351813) (lf 1351813)) (node (lf 11879702701) (lf 90162369667098) (lf 11879702701) (lf 11879702701)) (node (lf 133605361377491) (lf 882786895388688404) (lf 133605361377491) (lf 133605361377491)) (lf 113643749955258445950812216)) (node (node (lf 96216999387275) (lf 9372026949020989390894) (lf 96216999387275) (lf 96216999387275)) (node (lf 3959840811) (lf 141303753916466) (lf 3959840811) (lf 3959840811)) (node (lf 8120901657) (lf 909820588183601174) (lf 8120901657) (lf 8120901657)) (lf 3522847)) (node (node (lf 1286173) (lf 9298276015816687157320) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 1044912086343434252) (lf 1630403) (lf 1630403)) (node (lf 106390194915959185433296928) (lf 130849266090010) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 878304192522305566)) (node (node (lf 12416524453) (lf 88520215674894) (lf 12416524453) (lf 12416524453)) (node (lf 51132458688581) (lf 1107963581577773070) (lf 51132458688581) (lf 51132458688581)) (node (lf 132507191861423) (lf 1098971775351799850) (lf 132507191861423) (lf 132507191861423)) (lf 9371657643955939688476))) (node (node (node (lf 13490135185) (lf 7896107275837910876200) (lf 13490135185) (lf 13490135185)) (node (lf 64324987412517) (lf 127550328414234) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135043605) (lf 7453250299084138692628) (lf 64327135043605) (lf 64327135043605)) (lf 2072701)) (node (node (lf 9731956877) (lf 9372080995515052818484) (lf 9731956877) (lf 9731956877)) (node (lf 8389107757) (lf 1157555959406379078) (lf 8389107757) (lf 8389107757)) (node (lf 6107586587) (lf 945863679390810134) (lf 6107586587) (lf 6107586587)) (lf 3522881)) (node (node (lf 1302559) (lf 9150666037728258162766) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 8781532961585907662860) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 1071967769371164698) (lf 1990891) (lf 1990891)) (lf 6862900443329807499280)) (node (node (lf 96218878664843) (lf 1098966829294845966) (lf 96218878664843) (lf 96218878664843)) (node (lf 61028197556295) (lf 8781415869095107444750) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577896691) (lf 9002956957358282653738) (lf 16577896691) (lf 16577896691)) (lf 7379535384781250838556))) (node (node (node (lf 24740957921293) (lf 8043618180232095678508) (lf 24740957921293) (lf 24740957921293)) (node (lf 9002857885867424645268) (lf 1157536165915082788) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8117540287063797563540) (lf 7748542319452104507412) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1056895)) (node (node (lf 99516339658901) (lf 9298059835337991585850) (lf 99516339658901) (lf 99516339658901)) (node (lf 8523341855) (lf 1157560360539963508) (lf 8523341855) (lf 8523341855)) (node (lf 8389369933) (lf 1098993765584617494) (lf 8389369933) (lf 8389369933)) (lf 3440993)) (node (node (lf 1318945) (lf 9372081016405773746266) (lf 1318945) (lf 1318945)) (node (lf 119310502125765) (lf 6051198666989325418510) (lf 119310502125765) (lf 119310502125765)) (node (lf 131957033337000) (lf 7748398213060121411620) (lf 131957033337000) (lf 131957033337000)) (lf 9371864802941729341456)) (node (node (lf 12684992683) (lf 891794094777704468) (lf 12684992683) (lf 12684992683)) (node (lf 131405532684431) (lf 7453376396575170412558) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905641074869) (lf 1107996566926999602) (lf 136905641074869) (lf 136905641074869)) (lf 9150566931048665137180))) (node (node (node (lf 6346382602072256233604) (lf 8855337970971087274030) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416639145) (lf 1157540564364312618) (lf 12416639145) (lf 12416639145)) (node (lf 135804653068499) (lf 130849265893398) (lf 135804653068499) (lf 135804653068499)) (lf 3457297)) (node (node (lf 47832447049751) (lf 9298239979323086733370) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564861) (lf 76967558955020) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 1098968476816801818) (lf 6376054815) (lf 6376054815)) (lf 3506553)) (node (node (lf 99517413499013) (lf 141296639623180) (lf 99517413499013) (lf 99517413499013)) (node (lf 5235114059) (lf 909805195020648462) (lf 5235114059) (lf 5235114059)) (node (lf 16980222125) (lf 8781541981979301953572) (lf 16980222125) (lf 16980222125)) (lf 8043618169236979400728)) (node (node (lf 12819226795) (lf 141298653020182) (lf 12819226795) (lf 12819226795)) (node (lf 16174948559) (lf 9076870019049658892302) (lf 16174948559) (lf 16174948559)) (lf 136905775538359) (lf 7379535385880762466334)))) (node (node (node (node (lf 13221601413) (lf 9372080983420424912926) (lf 13221601413) (lf 13221601413)) (node (lf 11879686313) (lf 93461307203610) (lf 11879686313) (lf 11879686313)) (node (lf 8929206034056162730178) (lf 1044916484389945364) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 136905641238745)) (node (node (lf 113810124955787) (lf 7600896326860307644468) (lf 113810124955787) (lf 113810124955787)) (node (lf 104466222637226) (lf 909834887673495620) (lf 104466222637226) (lf 104466222637226)) (node (lf 14564368585) (lf 1098971775351734294) (lf 14564368585) (lf 14564368585)) (lf 3522857)) (node (node (lf 33537051025421) (lf 9371873843126332932172) (lf 33537051025421) (lf 33537051025421)) (node (lf 46734412161093) (lf 765688905822715916) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105567) (lf 909834881834975258) (lf 2105567) (lf 2105567)) (lf 981891933633462330)) (node (node (lf 15637815465) (lf 738678859104550926) (lf 15637815465) (lf 15637815465)) (node (lf 14027432139) (lf 7305649321597894688782) (lf 14027432139) (lf 14027432139)) (node (lf 1144046262788374702) (lf 9002893906963499352106) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 8043555121041219354652))) (node (node (node (lf 109961364504708) (lf 9150512894450206359592) (lf 109961364504708) (lf 109961364504708)) (node (lf 64324987297813) (lf 130849265950746) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530437) (lf 9076563777573532024852) (lf 119311307530437) (lf 119311307530437)) (lf 16980549853)) (node (node (lf 14094074003) (lf 9371783759039157452854) (lf 14094074003) (lf 14094074003)) (node (lf 12685107357) (lf 1157552661139882058) (lf 12685107357) (lf 12685107357)) (node (lf 999920078253867210) (lf 909835981346619414) (lf 999920078253867210) (lf 999920078253867210)) (lf 3457353)) (node (node (lf 34636696870927) (lf 9372081009808703979598) (lf 34636696870927) (lf 34636696870927)) (node (lf 47284235075655) (lf 7748524300655548481548) (lf 47284235075655) (lf 47284235075655)) (node (lf 66528037642313) (lf 1071972167417741338) (lf 66528037642313) (lf 66528037642313)) (lf 9371729694952907980816)) (node (node (lf 1053944578930204810) (lf 1107963582316724238) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 61029271330831) (lf 891790796242960398) (lf 61029271330831) (lf 61029271330831)) (node (lf 2007157) (lf 891820483057057842) (lf 2007157) (lf 2007157)) (lf 7896044218846057807900))) (node (node (node (lf 41784394874893) (lf 9371873825534146887724) (lf 41784394874893) (lf 41784394874893)) (node (lf 65424633258007) (lf 1157559255659610148) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106587159) (lf 9002956945263654748180) (lf 48934106587159) (lf 48934106587159)) (lf 2105599)) (node (node (lf 117110136283269) (lf 9371864826031473524794) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819292319) (lf 639588116256112652) (lf 12819292319) (lf 12819292319)) (node (lf 14832853197) (lf 1108013059601661974) (lf 14832853197) (lf 14832853197)) (lf 3539297)) (node (node (lf 270353) (lf 9372081032898448162936) (lf 270353) (lf 270353)) (node (lf 128107668906183) (lf 7453151216593801478158) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925323) (lf 891802890870865956) (lf 1925323) (lf 1925323)) (lf 9371927853336512643088)) (node (node (lf 12684992677) (lf 1157552657516003348) (lf 12684992677) (lf 12684992677)) (node (lf 8781650092566125297806) (lf 9076689875064563744782) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1117027414004367540) (lf 7453376426261984362564) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 9372080982320913285148))) (node (node (node (lf 7527046286980775231620) (lf 9371864819434403758126) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416622745) (lf 1157559256062263338) (lf 12416622745) (lf 12416622745)) (node (lf 999917878962176198) (lf 90163309215766) (lf 999917878962176198) (lf 999917878962176198)) (lf 3424537)) (node (node (lf 10330573028833030774806) (lf 9372080998813587701818) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1548473) (lf 909804095509020684) (lf 1548473) (lf 1548473)) (node (lf 14967070927) (lf 891806189405683738) (lf 14967070927) (lf 14967070927)) (lf 3416479)) (node (node (lf 98967322140804) (lf 88520081686540) (lf 98967322140804) (lf 98967322140804)) (node (lf 113813212455051) (lf 1098956382188781582) (lf 113813212455051) (lf 113813212455051)) (node (lf 138554170245292) (lf 8560199067492894195748) (lf 138554170245292) (lf 138554170245292)) (lf 9371873814539030609944)) (node (node (lf 12819226767) (lf 111061479538710) (lf 12819226767) (lf 12819226767)) (node (lf 16174948553) (lf 765693303332192276) (lf 16174948553) (lf 16174948553)) (lf 140204310421719) (lf 7896044219945569435678))))) (node (node (node (node (node (lf 1597573) (lf 9371783745845017919518) (lf 1597573) (lf 1597573)) (node (lf 7583703087) (lf 134151224066070) (lf 7583703087) (lf 7583703087)) (node (lf 5772050515) (lf 945837291111366676) (lf 5772050515) (lf 5772050515)) (lf 1144050661371822262)) (node (node (lf 25840603766799) (lf 9298113871936450363438) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094124083) (lf 141300532297778) (lf 4094124083) (lf 4094124083)) (node (lf 5973401685) (lf 1044925280483049494) (lf 5973401685) (lf 5973401685)) (lf 3391773)) (node (node (lf 32437673631771) (lf 8855401035659521736776) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515681) (lf 738667307118837772) (lf 1515681) (lf 1515681)) (node (lf 17114587343) (lf 1098971775351734298) (lf 17114587343) (lf 17114587343)) (lf 3383707)) (node (node (lf 1491112) (lf 1157552656979132428) (lf 1491112) (lf 1491112)) (node (lf 8634058124478226456770) (lf 882783596853805070) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 62129856700463) (lf 9076870031144286797860) (lf 62129856700463) (lf 62129856700463)) (lf 6641539521041959993372))) (node (node (node (lf 581647) (lf 7379535391378320605224) (lf 581647) (lf 581647)) (node (lf 3624304691) (lf 107762944606234) (lf 3624304691) (lf 3624304691)) (node (lf 1744981) (lf 7305649324896429572116) (lf 1744981) (lf 1744981)) (lf 8523849787)) (node (node (lf 927837190414786698) (lf 9371864822732938641460) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 4094124077) (lf 1157555959272161348) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 115454224252950) (lf 16711884953) (lf 16711884953)) (lf 3457327)) (node (node (lf 85837127663781805736280076) (lf 9372062994310682837068) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 117111747322053) (lf 909804095509250060) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810593) (lf 909835981346619418) (lf 1810593) (lf 1810593)) (lf 7822104113566684741648)) (node (node (lf 1400875) (lf 1157532865903755278) (lf 1400875) (lf 1400875)) (node (lf 13758980237) (lf 9076536752677232869390) (lf 13758980237) (lf 13758980237)) (node (lf 62129856913489) (lf 9002902914162754109482) (lf 62129856913489) (lf 62129856913489)) (lf 6862999529118679597084))) (node (node (node (lf 11476770955) (lf 9371927866530652176424) (lf 11476770955) (lf 11476770955)) (node (lf 103915996881045) (lf 141303619682330) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704470319253) (lf 1107966880112853012) (lf 134704470319253) (lf 134704470319253)) (lf 8523800687)) (node (node (lf 46732801187861) (lf 9371927874227233570870) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091053) (lf 1157555960211685458) (lf 16980091053) (lf 16980091053)) (node (lf 122060489244874) (lf 945866977925742614) (lf 122060489244874) (lf 122060489244874)) (lf 3490125)) (node (node (lf 86441664369572614550798358) (lf 9372026971011221946454) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1646665) (lf 9076707888363561631756) (lf 1646665) (lf 1646665)) (node (lf 65977744687144) (lf 1108013059601661978) (lf 65977744687144) (lf 65977744687144)) (lf 7527109330774125920272)) (node (node (lf 26941055082509) (lf 1157515274120101908) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609439695047) (lf 1098956382189010958) (lf 122609439695047) (lf 122609439695047)) (node (lf 68177774944308) (lf 909835981346619442) (lf 68177774944308) (lf 68177774944308)) (lf 9371783744745506291740))) (node (node (node (lf 112710479093899) (lf 7600896323561772761134) (lf 112710479093899) (lf 112710479093899)) (node (lf 8120639543) (lf 882798996258062378) (lf 8120639543) (lf 8120639543)) (node (lf 65427317907479) (lf 93461307146262) (lf 65427317907479) (lf 65427317907479)) (lf 3449251)) (node (node (lf 7822230220957885309060) (lf 8043735281518988918842) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 516153) (lf 9002650696090946486284) (lf 516153) (lf 516153)) (node (lf 14832803997) (lf 90163309215770) (lf 14832803997) (lf 14832803997)) (lf 3482023)) (node (node (lf 1351717) (lf 134151224172660) (lf 1351717) (lf 1351717)) (node (lf 14564270277) (lf 9076464695083194810382) (lf 14564270277) (lf 14564270277)) (node (lf 16175161549) (lf 7305793448880598712356) (lf 16175161549) (lf 16175161549)) (lf 8043483061248158040088)) (node (node (lf 61026184060971) (lf 10804740118) (lf 61026184060971) (lf 61026184060971)) (node (lf 7583965261) (lf 8781596013080202592270) (lf 7583965261) (lf 7583965261)) (node (lf 66528440148023) (lf 9076707919149887209540) (lf 66528440148023) (lf 66528440148023)) (lf 6862972508620426952734)))) (node (node (node (node (lf 106662426919044) (lf 8043735266125826129950) (lf 106662426919044) (lf 106662426919044)) (node (lf 3288670225) (lf 135250735710230) (lf 3288670225) (lf 3288670225)) (node (lf 133605092925651) (lf 1107966880112623636) (lf 133605092925651) (lf 133605092925651)) (lf 2039929)) (node (node (lf 5301854223) (lf 9371927869829187059758) (lf 5301854223) (lf 5301854223)) (node (lf 4228341803) (lf 141303216980018) (lf 4228341803) (lf 4228341803)) (node (lf 5973385241) (lf 93461844148246) (lf 5973385241) (lf 5973385241)) (lf 3359007)) (node (node (lf 31887850700827) (lf 9371927884122838220872) (lf 31887850700827) (lf 31887850700827)) (node (lf 2105505) (lf 891789696731136012) (lf 2105505) (lf 2105505)) (node (lf 761945) (lf 111055640870938) (lf 761945) (lf 761945)) (lf 878288799225069596)) (node (node (lf 1333122668064800809) (lf 1157560353560641548) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 8634058124478159274122) (lf 1044913185855062030) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69276682272814) (lf 945849385739501610) (lf 69276682272814) (lf 69276682272814)) (lf 8855148809891132719132))) (node (node (node (lf 13490069637) (lf 9297996775047603634216) (lf 13490069637) (lf 13490069637)) (node (lf 31339638579237) (lf 141300800765978) (lf 31339638579237) (lf 31339638579237)) (node (lf 46734814781461) (lf 765693303869227028) (lf 46734814781461) (lf 46734814781461)) (lf 8456732730)) (node (node (lf 82209907429036952849072140) (lf 9298140896832749518900) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094074909) (lf 1157536168196784198) (lf 4094074909) (lf 4094074909)) (node (lf 6376087579) (lf 135247849472022) (lf 6376087579) (lf 6376087579)) (lf 3440961)) (node (node (lf 990895282853224596) (lf 9371909873022863589454) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 918844288368394372) (lf 1107962482066341900) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2105553) (lf 1107994367903711258) (lf 2105553) (lf 2105553)) (lf 7822122127965194256400)) (node (node (lf 3892674603) (lf 1157540562485264398) (lf 3892674603) (lf 3892674603)) (node (lf 8117504253868195217548) (lf 7453250295785603809294) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175194345) (lf 9002920928561263624234) (lf 16175194345) (lf 16175194345)) (lf 6863008536317934354460))) (node (node (node (lf 13624500363) (lf 9372062974519473537064) (lf 13624500363) (lf 13624500363)) (node (lf 1098981675520925844) (lf 1157532867380150308) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 121510330671253) (lf 8781541973183208931348) (lf 121510330671253) (lf 121510330671253)) (lf 1153061708849987774)) (node (node (lf 99516339626131) (lf 8043681238323460374586) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228309023) (lf 1157560359734657128) (lf 4228309023) (lf 4228309023)) (node (lf 6241869853) (lf 1107996566926999574) (lf 6241869853) (lf 6241869853)) (lf 3359063)) (node (node (lf 122058542678175) (lf 9372026973210245202010) (lf 122058542678175) (lf 122058542678175)) (node (lf 12101532535098593321030) (lf 9076870017950147264524) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 136904835670185) (lf 765702099962249252) (lf 136904835670185) (lf 136904835670185)) (lf 8855274904083629555728)) (node (node (lf 103915460059301) (lf 141297176690708) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405532717199) (lf 8781532962685419290638) (lf 131405532717199) (lf 131405532717199)) (node (lf 134706483601589) (lf 1107994367903711282) (lf 134706483601589) (lf 134706483601589)) (lf 9371873816738053865500))) (node (node (node (lf 112711552868493) (lf 9297996778346138517550) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120639529) (lf 1157536166317735978) (lf 8120639529) (lf 8120639529)) (node (lf 135804250415315) (lf 111055640674326) (lf 135804250415315) (lf 135804250415315)) (lf 3375377)) (node (node (lf 47832447000599) (lf 9150566947541339553850) (lf 47832447000599) (lf 47832447000599)) (node (lf 1056825) (lf 8559955859918876213260) (lf 1056825) (lf 1056825)) (node (lf 8523604059) (lf 945846087204503578) (lf 8523604059) (lf 8523604059)) (lf 3424633)) (node (node (lf 3490021413) (lf 725160913262510092) (lf 3490021413) (lf 3490021413)) (node (lf 8560262142083443769540) (lf 78068681195534) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16980517069) (lf 9076680879959936892964) (lf 16980517069) (lf 16980517069)) (lf 6862999526919656341528)) (node (node (lf 11879702699) (lf 93461307203606) (lf 11879702699) (lf 11879702699)) (node (lf 7583965201) (lf 9003056021156922195982) (lf 7583965201) (lf 7583965201)) (node (lf 65978684325942) (lf 8781596043866528170054) (lf 65978684325942) (lf 65978684325942)) (lf 6863008537417445982238)))) (node (node (node (node (lf 1613957) (lf 9298140884738121613342) (lf 1613957) (lf 1613957)) (node (lf 11879702697) (lf 90170758299674) (lf 11879702697) (lf 11879702697)) (node (lf 120410953375891) (lf 891794094777647124) (lf 120410953375891) (lf 120410953375891)) (lf 113643749955258445145505848)) (node (node (lf 113809185431691) (lf 9372062977818008420398) (lf 113809185431691) (lf 113809185431691)) (node (lf 3959840795) (lf 891820489163980868) (lf 3959840795) (lf 3959840795)) (node (lf 14564384981) (lf 945849385739436054) (lf 14564384981) (lf 14564384981)) (lf 3424553)) (node (node (lf 15944730714125) (lf 9372062992111659581512) (lf 15944730714125) (lf 15944730714125)) (node (lf 1663171) (lf 1071933684510310412) (lf 1663171) (lf 1663171)) (node (lf 1827037) (lf 134148203626522) (lf 1827037) (lf 1827037)) (lf 981891931754414110)) (node (node (lf 1384613) (lf 141296773808142) (lf 1384613) (lf 1384613)) (node (lf 42336231399437) (lf 6272631653468280750094) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773485263) (lf 1107978974740758570) (lf 140203773485263) (lf 140203773485263)) (lf 6862945485923151052828))) (node (node (node (lf 13490266257) (lf 9371846801737359360040) (lf 13490266257) (lf 13490266257)) (node (lf 64324987412501) (lf 127554154201114) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762089264516544363790356) (lf 7748398204264028389396) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8389566557)) (node (node (lf 14026940559) (lf 7379535399074901999670) (lf 14026940559) (lf 14026940559)) (node (lf 8389107741) (lf 1157559257941311558) (lf 8389107741) (lf 8389107741)) (node (lf 6107521051) (lf 1071964470836232214) (lf 6107521051) (lf 6107521051)) (lf 3547567)) (node (node (lf 17044242358287) (lf 9298239990318203011150) (lf 17044242358287) (lf 17044242358287)) (node (lf 47834058006599) (lf 9002893890470824935436) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925315) (lf 1098989367538040858) (lf 1925315) (lf 1925315)) (lf 8043492064049366286352)) (node (node (lf 129205167038635) (lf 1157559254183215118) (lf 129205167038635) (lf 129205167038635)) (node (lf 43435743043599) (lf 9002776797980024717326) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443662547) (lf 9076743933653255077930) (lf 16443662547) (lf 16443662547)) (lf 7527109337371195686940))) (node (node (node (lf 42333143965709) (lf 9371783753541599313964) (lf 42333143965709) (lf 42333143965709)) (node (lf 1499191) (lf 1157540563961659428) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 9002920916466635718676) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1056893)) (node (node (lf 117108525703317) (lf 9371846811632964010042) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819325111) (lf 639588114377064460) (lf 12819325111) (lf 12819325111)) (node (lf 6241755165) (lf 1108000964973576214) (lf 6241755165) (lf 6241755165)) (lf 3473761)) (node (node (lf 270367) (lf 9298276037806919712880) (lf 270367) (lf 270367)) (node (lf 128106595147973) (lf 6272559595874242691086) (lf 128106595147973) (lf 128106595147973)) (node (lf 136355079848104) (lf 8781415881189735350308) (lf 136355079848104) (lf 136355079848104)) (lf 8043708236831480463376)) (node (node (lf 11611234445) (lf 891794098737430548) (lf 11611234445) (lf 11611234445)) (node (lf 8781650092566125297862) (lf 7748524301755060109326) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104664330421) (lf 1044950569250865202) (lf 139104664330421) (lf 139104664330421)) (lf 9298140883638609985564))) (node (node (node (lf 7526974222789667537028) (lf 9150485876150976970798) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416639129) (lf 1157552658992398378) (lf 12416639129) (lf 12416639129)) (node (lf 135804116164807) (lf 134148203429910) (lf 135804116164807) (lf 135804116164807)) (lf 3490065)) (node (node (lf 5838921751) (lf 9372026955618059157562) (lf 5838921751) (lf 5838921751)) (node (lf 1564849) (lf 765688905285681164) (lf 1564849) (lf 1564849)) (node (lf 6375989279) (lf 1107975676205760538) (lf 6375989279) (lf 6375989279)) (lf 3539321)) (node (node (lf 810742502202318980) (lf 738678858970333196) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 6040420427) (lf 945833992576483342) (lf 6040420427) (lf 6040420427)) (node (lf 138554573144268) (lf 9002902910864219226148) (lf 138554573144268) (lf 138554573144268)) (lf 9297996766251510611992)) (node (node (lf 11745452175) (lf 10804936726) (lf 11745452175) (lf 11745452175)) (node (lf 14027448465) (lf 9076897040647423164430) (lf 14027448465) (lf 14027448465)) (lf 140204444672215) (lf 7527109338470707314718)))) (node (node (node (node (lf 11074183301) (lf 7379481348182792060968) (lf 11074183301) (lf 11074183301)) (node (lf 16174686381) (lf 93469293232154) (lf 16174686381) (lf 16174686381)) (node (lf 8043744303020015894674) (lf 1071938082556821524) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 9445854497302812229816)) (node (node (lf 113811198697611) (lf 7822257255745224917044) (lf 113811198697611) (lf 113811198697611)) (node (lf 12752224443) (lf 1157536168062566468) (lf 12752224443) (lf 12752224443)) (node (lf 16711885013) (lf 1107978974740693014) (lf 16711885013) (lf 16711885013)) (lf 3391789)) (node (node (lf 51129237069837) (lf 9371900864724097204300) (lf 51129237069837) (lf 51129237069837)) (node (lf 46184589230149) (lf 7305676342096147333132) (lf 46184589230149) (lf 46184589230149)) (node (lf 1826977) (lf 945863679390810138) (lf 1826977) (lf 1826977)) (lf 981897981551394894)) (node (node (lf 1515689) (lf 765690010635943950) (lf 1515689) (lf 1515689)) (node (lf 121509793849541) (lf 7453223274187839537166) (lf 121509793849541) (lf 121509793849541)) (node (lf 1080995317913600174) (lf 9076680883258471776298) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 9297933718055750565916))) (node (node (node (lf 109962438246532) (lf 9371873823335123632168) (lf 109962438246532) (lf 109962438246532)) (node (lf 93091568025198314593337364) (lf 130852689133594) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330785989) (lf 882786895388885012) (lf 121510330785989) (lf 121510330785989)) (lf 16980549821)) (node (node (lf 1220629) (lf 9371846809433940754486) (lf 1220629) (lf 1220629)) (node (lf 12685058221) (lf 1157555959674814538) (lf 12685058221) (lf 12685058221)) (node (lf 999920078253867210) (lf 945864778902454294) (lf 999920078253867210) (lf 999920078253867210)) (lf 3490121)) (node (node (lf 52228882915343) (lf 9372026969911710318676) (lf 52228882915343) (lf 52228882915343)) (node (lf 118211393167559) (lf 8781541968785162420236) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642281) (lf 1098993765584617498) (lf 66528037642281) (lf 66528037642281)) (lf 6862999522521609830416)) (node (node (lf 1053944579064422538) (lf 1157560353694859278) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 114912858300615) (lf 909805195020877838) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727597867093) (lf 909834881834975282) (lf 68727597867093) (lf 68727597867093)) (lf 8043618171436002656284))) (node (node (node (lf 86321394720907) (lf 9371927868729675431980) (lf 86321394720907) (lf 86321394720907)) (node (lf 16577405111) (lf 1157560355171254308) (lf 16577405111) (lf 16577405111)) (node (lf 52232641470487) (lf 9076743921558627172372) (lf 52232641470487) (lf 52232641470487)) (lf 2105597)) (node (node (lf 6641530511650192507012) (lf 8043708259921224646714) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 17114325175) (lf 7305550241306580729868) (lf 17114325175) (lf 17114325175)) (node (lf 16980353243) (lf 1099009158747635734) (lf 16980353243) (lf 16980353243)) (lf 3375473)) (node (node (lf 1319071) (lf 88520082333708) (lf 1319071) (lf 1319071)) (node (lf 14564270279) (lf 7748299121773691174926) (lf 14564270279) (lf 14564270279)) (node (lf 1925291) (lf 909817289648783396) (lf 1925291) (lf 1925291)) (lf 9372026932528314974224)) (node (node (lf 11611185293) (lf 1157555956050935828) (lf 11611185293) (lf 11611185293)) (node (lf 8781650092566125265038) (lf 7748542316153569624078) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135041812513849524) (lf 8781541999571487998020) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 6862945487022662680606))) (node (node (node (lf 7527046286980976582788) (lf 8855364992568851546158) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16711622837) (lf 1157560355573907498) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568621101266) (lf 882795691481792534) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3473689)) (node (node (lf 10330573028833030774804) (lf 9371864833728054919240) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1548465) (lf 945832893064855564) (lf 1548465) (lf 1548465)) (node (lf 14967070879) (lf 909820588183601178) (lf 14967070879) (lf 14967070879)) (lf 3441021)) (node (node (lf 98967590576260) (lf 882794047046451212) (lf 98967590576260) (lf 98967590576260)) (node (lf 129207314784459) (lf 1107963581577740302) (lf 129207314784459) (lf 129207314784459)) (node (lf 138554572898476) (lf 8781559996377811468324) (lf 138554572898476) (lf 138554572898476)) (lf 9372026936926361485336)) (node (node (lf 16040583343) (lf 115459526115350) (lf 16040583343) (lf 16040583343)) (node (lf 14027399313) (lf 81367216078868) (lf 14027399313) (lf 14027399313)) (lf 140204310421687) (lf 8043618172535514284062))))) (node (node (node (node (node (lf 1204363) (lf 8043681222930297585694) (lf 1204363) (lf 1204363)) (node (lf 3288703017) (lf 134149076582422) (lf 3288703017) (lf 3288703017)) (node (lf 6040485971) (lf 1044916484389912596) (lf 6040485971) (lf 6040485971)) (lf 1117028513516011702)) (node (node (lf 43432789811215) (lf 9298122879135705120814) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094124075) (lf 141300800766002) (lf 4094124075) (lf 4094124075)) (node (lf 8120901719) (lf 1071946878649925654) (lf 8120901719) (lf 8120901719)) (lf 3440925)) (node (node (lf 50029859676187) (lf 9150548940839411433544) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105529) (lf 765688905285713932) (lf 2105529) (lf 2105529)) (node (lf 14966972575) (lf 1107978974740693018) (lf 14966972575) (lf 14966972575)) (lf 3473791)) (node (node (lf 1491118) (lf 1157555955514064908) (lf 1491118) (lf 1491118)) (node (lf 8043708269824413548682) (lf 891790796242763790) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438094895) (lf 882798990016790570) (lf 69826438094895) (lf 69826438094895)) (lf 6862900449926877265948))) (node (node (node (lf 581655) (lf 8043618178033072422952) (lf 581655) (lf 581655)) (node (lf 3892740147) (lf 141300398063642) (lf 3892740147) (lf 3892740147)) (node (lf 48933972369477) (lf 7453223277486374420500) (lf 48933972369477) (lf 48933972369477)) (lf 8389353531)) (node (node (lf 927837191354318991) (lf 9371873829932193398836) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4094124061) (lf 1098986072023400516) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 127550328553494) (lf 1794139) (lf 1794139)) (lf 3391797)) (node (node (lf 85837127663781805736230924) (lf 9372081008709192351820) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 117111478853765) (lf 945832893065084940) (lf 117111478853765) (lf 117111478853765)) (node (lf 1777873) (lf 945864778902454298) (lf 1777873) (lf 1777873)) (lf 5829873768000938803216)) (node (node (lf 32438747504683) (lf 891801246435426318) (lf 32438747504683) (lf 32438747504683)) (node (lf 121509793800333) (lf 765690005334343694) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856913457) (lf 9076689890457726533674) (lf 62129856913457) (lf 62129856913457)) (lf 7527082315773431414812))) (node (node (node (lf 13624254603) (lf 9298239969427482083368) (lf 13624254603) (lf 13624254603)) (node (lf 134702322458773) (lf 135250735710234) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771141) (lf 7305793440084505690132) (lf 134704738771141) (lf 134704738771141)) (lf 8523735135)) (node (node (lf 86321931657363) (lf 9372026953419035902006) (lf 86321931657363) (lf 86321931657363)) (node (lf 16980091037) (lf 1157559258746617938) (lf 16980091037) (lf 16980091037)) (node (lf 6241869909) (lf 1044946171204288534) (lf 6241869909) (lf 6241869909)) (lf 3391829)) (node (node (lf 86441664369572614550798350) (lf 9372081014206750490710) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 57729259987013) (lf 8560235083095773691916) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803273) (lf 1099009158747635738) (lf 136905372803273) (lf 136905372803273)) (lf 7822257235954015617040)) (node (node (lf 11068316686594672508940) (lf 765700457271476244) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 131405532717255) (lf 1107963581577969678) (lf 131405532717255) (lf 131405532717255)) (node (lf 65978550091828) (lf 945864778902454322) (lf 65978550091828) (lf 65978550091828)) (lf 8043699236229295472668))) (node (node (node (lf 112711552835723) (lf 8043618181331607306286) (lf 112711552835723) (lf 112711552835723)) (node (lf 3825639449) (lf 1157532867782803498) (lf 3825639449) (lf 3825639449)) (node (lf 65426780905495) (lf 3355656214) (lf 65426780905495) (lf 65426780905495)) (lf 3482023)) (node (node (lf 2080579607) (lf 8043744288718243676218) (lf 2080579607) (lf 2080579607)) (node (lf 499769) (lf 9076437672385918910476) (lf 499769) (lf 499769)) (node (lf 16980353229) (lf 882795691481792538) (lf 16980353229) (lf 16980353229)) (lf 3506545)) (node (node (lf 28590255439909) (lf 725157614727577612) (lf 28590255439909) (lf 28590255439909)) (node (lf 15638012101) (lf 78067070582798) (lf 15638012101) (lf 15638012101)) (node (lf 16175161517) (lf 7453367401470543560740) (lf 16175161517) (lf 16175161517)) (lf 6862900447727854010392)) (node (node (lf 61027123585067) (lf 17247191062) (lf 61027123585067) (lf 61027123585067)) (node (lf 5436448785) (lf 9002956941965119864846) (lf 5436448785) (lf 5436448785)) (node (lf 69826975031351) (lf 8781596042767016542276) (lf 69826975031351) (lf 69826975031351)) (lf 8043564129339985739806)))) (node (node (node (node (lf 1155205) (lf 8043744273325080887326) (lf 1155205) (lf 1155205)) (node (lf 7583703081) (lf 135248588226582) (lf 7583703081) (lf 7583703081)) (node (lf 118211795902611) (lf 765693303332225044) (lf 118211795902611) (lf 118211795902611)) (lf 66528440393833)) (node (node (lf 5301985295) (lf 9150666020136072118318) (lf 5301985295) (lf 5301985295)) (node (lf 4228341787) (lf 134151224066098) (lf 4228341787) (lf 4228341787)) (node (lf 8120901705) (lf 882798990016725014) (lf 8120901705) (lf 8120901705)) (lf 3408159)) (node (node (lf 49481915793435) (lf 9298239987019668127816) (lf 49481915793435) (lf 49481915793435)) (node (lf 9445588753034933305504) (lf 909804095509053452) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 761937) (lf 115454224252954) (lf 761937) (lf 761937)) (lf 878304192388087836)) (node (node (lf 10920940896786848227364) (lf 666610812391161870) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1679437) (lf 1071934784021938190) (lf 1679437) (lf 1679437)) (node (lf 140203907735759) (lf 1044928579018047530) (lf 140203907735759) (lf 140203907735759)) (lf 9150296715071022415900))) (node (node (node (lf 13490266245) (lf 9371783751342576058408) (lf 13490266245) (lf 13490266245)) (node (lf 33538661834789) (lf 115459526115354) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327135158293) (lf 7231889370199221420052) (lf 64327135158293) (lf 64327135158293)) (lf 8322236474)) (node (node (lf 10035389090458612408334) (lf 9371927873127721943092) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 8389107765) (lf 1157540566243360838) (lf 8389107765) (lf 8389107765)) (node (lf 6107586635) (lf 891820483057057814) (lf 6107586635) (lf 6107586635)) (lf 3473729)) (node (node (lf 990895282853224588) (lf 9298140911126400680014) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 954873085387358340) (lf 7305793435686459179020) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1712289) (lf 945866977925742618) (lf 1712289) (lf 1712289)) (lf 8043483056850111528976)) (node (node (lf 3892690987) (lf 1157552657113350158) (lf 3892690987) (lf 3892690987)) (node (lf 1695823) (lf 7748398200965493506062) (lf 1695823) (lf 1695823)) (node (lf 16175194289) (lf 9076707904856236048426) (lf 16175194289) (lf 16175194289)) (lf 8043600157037493141532))) (node (node (node (lf 909820592747806859) (lf 9372080988917983051816) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1098979476296204436) (lf 891802896977936420) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 134704470204565) (lf 9002902902068126203924) (lf 134704470204565) (lf 134704470204565)) (lf 1153061708313116862)) (node (node (lf 117108525670547) (lf 8855337977568157040698) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243487) (lf 1157559260625666158) (lf 4228243487) (lf 4228243487)) (node (lf 8389369941) (lf 1044950569250865174) (lf 8389369941) (lf 8389369941)) (lf 3375457)) (node (node (lf 999903581619609742) (lf 9298276025712291807322) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12101532535098593321028) (lf 666610811652964366) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 136355549880520) (lf 7231889378995314442276) (lf 136355549880520) (lf 136355549880520)) (lf 9297996761853464100880)) (node (node (lf 95119232770189) (lf 882794047583322132) (lf 95119232770189) (lf 95119232770189)) (node (lf 131406606491847) (lf 9002893891570336563214) (lf 131406606491847) (lf 131406606491847)) (node (lf 139104933028053) (lf 945866977925742642) (lf 139104933028053) (lf 139104933028053)) (lf 8043735265026314502172))) (node (node (node (lf 112711552835717) (lf 9371783754641110941742) (lf 112711552835717) (lf 112711552835717)) (node (lf 8120639513) (lf 945849385739436065) (lf 8120639513) (lf 8120639513)) (node (lf 135804250415303) (lf 115454224056342) (lf 135804250415303) (lf 135804250415303)) (lf 3408145)) (node (node (lf 3691241495) (lf 9298140900131284402234) (lf 3691241495) (lf 3691241495)) (node (lf 1056817) (lf 8781316788803793485836) (lf 1056817) (lf 1056817)) (node (lf 6376087583) (lf 1044925280483049498) (lf 6376087583) (lf 6376087583)) (lf 3449251)) (node (node (lf 99517413531813) (lf 88520081457164) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663051) (lf 882783596853772302) (lf 1663051) (lf 1663051)) (node (lf 16980517037) (lf 7453376408669798318116) (lf 16980517037) (lf 16980517037)) (lf 9371765728147973521432)) (node (node (lf 11879702671) (lf 93469293232150) (lf 11879702671) (lf 11879702671)) (node (lf 14027448525) (lf 9076842997451894620174) (lf 14027448525) (lf 14027448525)) (node (lf 69277219209270) (lf 9076743949046417866822) (lf 69277219209270) (lf 69277219209270)) (lf 8043600158137004769310)))) (node (node (node (node (lf 10000375941) (lf 9371927861033094037534) (lf 10000375941) (lf 10000375941)) (node (lf 11879702673) (lf 90168610816026) (lf 11879702673) (lf 11879702673)) (node (lf 133605092909203) (lf 909808493555564564) (lf 133605092909203) (lf 133605092909203)) (lf 113643749955257345633878072)) (node (node (lf 113811198713999) (lf 9372080992216517935150) (lf 113811198713999) (lf 113811198713999)) (node (lf 3959775259) (lf 891820487016497220) (lf 3959775259) (lf 3959775259)) (node (lf 14564384969) (lf 1044928579017981974) (lf 14564384969) (lf 14564384969)) (lf 3457321)) (node (node (lf 33537051025429) (lf 9372081006510169096264) (lf 33537051025429) (lf 33537051025429)) (node (lf 1728707) (lf 1098955282677186572) (lf 1728707) (lf 1728707)) (node (lf 1827033) (lf 135247849472026) (lf 1827033) (lf 1827033)) (lf 981891932828155950)) (node (node (lf 15637749925) (lf 88520215707662) (lf 15637749925) (lf 15637749925)) (node (lf 12249052440094493458444) (lf 738668407570071566) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 131407411798191) (lf 7305793452179133595690) (lf 131407411798191) (lf 131407411798191)) (lf 8043537106642709839900))) (node (node (node (lf 13490266265) (lf 9371864816135868874792) (lf 13490266265) (lf 13490266265)) (node (lf 33538661720085) (lf 127552006717466) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726248130400632852) (lf 8781415872393642328084) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8389566525)) (node (node (lf 7674638256168252850316) (lf 8043618185729653817398) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685107381) (lf 1157560357452955718) (lf 12685107381) (lf 12685107381)) (node (lf 121510733439179) (lf 1098986069003108374) (lf 121510733439179) (lf 121510733439179)) (lf 3408201)) (node (node (lf 34636696870935) (lf 9372026966613175435342) (lf 34636696870935) (lf 34636696870935)) (node (lf 5839069255) (lf 9076680866765797359628) (lf 5839069255) (lf 5839069255)) (node (lf 16242262210) (lf 1107996566926999578) (lf 16242262210) (lf 16242262210)) (lf 6862963493724590800912)) (node (node (lf 1053944579064430763) (lf 1107963581577830414) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 61028197556239) (lf 9076563774274997141518) (lf 61028197556239) (lf 61028197556239)) (node (lf 16577880275) (lf 9076843012845057409066) (lf 16577880275) (lf 16577880275)) (lf 7600896313666168111132))) (node (node (node (lf 42334217707533) (lf 8043708252224643252268) (lf 42334217707533) (lf 42334217707533)) (node (lf 65424767508531) (lf 1157552658589745188) (lf 65424767508531) (lf 65424767508531)) (node (lf 9003002018649834291348) (lf 9076707892761608142868) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1056889)) (node (node (lf 117110136316053) (lf 7822338323837052616762) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819325103) (lf 639588114645499916) (lf 12819325103) (lf 12819325103)) (node (lf 8389369885) (lf 1071984262045827094) (lf 8389369885) (lf 8389369885)) (lf 3490145)) (node (node (lf 270365) (lf 9372063014101892137072) (lf 270365) (lf 270365)) (node (lf 13490512069) (lf 666610813532012558) (lf 13490512069) (lf 13490512069)) (node (lf 1117024664621220008) (lf 9076563786369625047076) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 9371873810140984098832)) (node (node (lf 11879686309) (lf 1157533965818052628) (lf 11879686309) (lf 11879686309)) (node (lf 8191291231262545068174) (lf 8781541969884674048014) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135043461982863572) (lf 1071972167417741362) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 9371927859933582409756))) (node (node (node (lf 7527046280383705464964) (lf 9371846805035894243374) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16711622839) (lf 1157555957527330858) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068487) (lf 135247849275414) (lf 135804653068487) (lf 135804653068487)) (lf 3522833)) (node (node (lf 10330428900450345598996) (lf 9298276008120105762874) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564833) (lf 76969169567756) (lf 1564833) (lf 1564833)) (node (lf 8523603999) (lf 93461844148250) (lf 8523603999) (lf 8523603999)) (lf 3375485)) (node (node (lf 98967590600869) (lf 1157515273583230988) (lf 98967590600869) (lf 98967590600869)) (node (lf 6040436811) (lf 1044913185855029262) (lf 6040436811) (lf 6040436811)) (node (lf 138554573144236) (lf 9076689887159191650340) (lf 138554573144236) (lf 138554573144236)) (lf 9371783742546483036184)) (node (node (lf 16040452267) (lf 107762944606230) (lf 16040452267) (lf 16040452267)) (node (lf 14027432137) (lf 81365605466132) (lf 14027432137) (lf 14027432137)) (lf 140204444672183) (lf 7600896314765679738910)))) (node (node (node (node (lf 13221666949) (lf 8855220874082240544808) (lf 13221666949) (lf 13221666949)) (node (lf 16174686377) (lf 141298653020186) (lf 16174686377) (lf 16174686377)) (node (lf 8929188018558074372242) (lf 1098959680723697684) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 9445854497302006923448)) (node (node (lf 113811198828687) (lf 7896044232040197341236) (lf 113811198828687) (lf 113811198828687)) (node (lf 104466222637226) (lf 945863684692525124) (lf 104466222637226) (lf 104466222637226)) (node (lf 14564368537) (lf 107756703334422) (lf 14564368537) (lf 14564368537)) (lf 3457325)) (node (node (lf 51131384569877) (lf 9298140910026889052236) (lf 51131384569877) (lf 51131384569877)) (node (lf 5100863557) (lf 7748398199865981878284) (lf 5100863557) (lf 5100863557)) (node (lf 1810649) (lf 1071964470836232218) (lf 1810649) (lf 1810649)) (lf 1144046259834699888)) (node (node (lf 15637881001) (lf 1157518572252381198) (lf 15637881001) (lf 15637881001)) (node (lf 13758980293) (lf 7748371179367729233934) (lf 13758980293) (lf 13758980293)) (node (lf 1144046262788145326) (lf 7453376411968333201450) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 9371720694350722990108))) (node (node (node (lf 109962438312068) (lf 8855401018067335692328) (lf 109962438312068) (lf 109962438312068)) (node (lf 93091568025198314593222676) (lf 130850541649946) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134705007206611) (lf 891794094777843732) (lf 134705007206611) (lf 134705007206611)) (lf 16980353213)) (node (node (lf 29139004497941) (lf 9371900852629469298742) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685058205) (lf 1157559258209747018) (lf 12685058205) (lf 12685058205)) (node (lf 122060556427474) (lf 1071965570347876374) (lf 122060556427474) (lf 122060556427474)) (lf 3539273)) (node (node (lf 52231030431771) (lf 9372081013107238862932) (lf 52231030431771) (lf 52231030431771)) (node (lf 113263121064130) (lf 7748542315054057996300) (lf 113263121064130) (lf 113263121064130)) (node (lf 62129453998121) (lf 1108000964973576218) (lf 62129453998121) (lf 62129453998121)) (lf 7822230214356251344912)) (node (node (lf 1417261) (lf 88520618328084) (lf 1417261) (lf 1417261)) (node (lf 114912858300559) (lf 945833992576712718) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727597867061) (lf 945863679390810162) (lf 68727597867061) (lf 68727597867061)) (lf 8855274910680699322396))) (node (node (node (lf 95117487743115) (lf 9372026947921477763116) (lf 95117487743115) (lf 95117487743115)) (node (lf 16577454263) (lf 93461844148257) (lf 16577454263) (lf 16577454263)) (node (lf 65426781003847) (lf 9003056024455457079316) (lf 65426781003847) (lf 65426781003847)) (lf 2105593)) (node (node (lf 7822230220957885309074) (lf 8855364999165921312826) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12819226783) (lf 7453124193896525578252) (lf 12819226783) (lf 12819226783)) (node (lf 14832853149) (lf 1108016358136594454) (lf 14832853149) (lf 14832853149)) (lf 3408241)) (node (node (lf 1319069) (lf 10805583898) (lf 1319069) (lf 1319069)) (node (lf 15638012103) (lf 8559955861018387841038) (lf 15638012103) (lf 15638012103)) (node (lf 16040943819) (lf 945846087204618276) (lf 16040943819) (lf 16040943819)) (lf 9372080975723843518480)) (node (node (lf 12684992653) (lf 1098966829697499156) (lf 12684992653) (lf 12684992653)) (node (lf 8781650092016033906830) (lf 8781559984283183562766) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135043461982617780) (lf 9076689904751377694788) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 8043537107742221467678))) (node (node (node (lf 1171471) (lf 9150512897748741242926) (lf 1171471) (lf 1171471)) (node (lf 16711622825) (lf 107762944606258) (lf 16711622825) (lf 16711622825)) (node (lf 1108004270019068102) (lf 891802890870751254) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3490073)) (node (node (lf 12416393365) (lf 8855365006862502707272) (lf 12416393365) (lf 12416393365)) (node (lf 1548449) (lf 1071933684510277644) (lf 1548449) (lf 1548449)) (node (lf 14967038159) (lf 945849385739436058) (lf 14967038159) (lf 14967038159)) (lf 3506557)) (node (node (lf 12282355881) (lf 1157532865769537548) (lf 12282355881) (lf 12282355881)) (node (lf 120410282221707) (lf 738668406630465550) (lf 120410282221707) (lf 120410282221707)) (node (lf 1957999) (lf 9002920925262728740900) (lf 1957999) (lf 1957999)) (lf 9372080980121890029592)) (node (node (lf 16040452239) (lf 141302814277654) (lf 16040452239) (lf 16040452239)) (node (lf 1728595) (lf 882786895388655636) (lf 1728595) (lf 1728595)) (lf 135805995245751) (lf 8855274911780210950174))))))
set_option maxRecDepth 524288 in
private def p25598 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x198432e85290a46146c2ba868101aa121c245848f0926230445f88bd0ede0c94228845301ae17642d9847c81ab1a04330865d1cee15d421a865b0cbe232446585290a46146c3f880bd01aa16ec2de85bf117e226422880d701b20c641cf83250ede1ec445e815909ae0ad41a586630d0a048c25e88c5096612d455c434b8cb6198446383e90cbe232413781590ca214a428d86790d6e1bac07c834b0c2a119c2f0847d1181035621a865b0cbe232433088c70cba232c32880d50dbe1ec206ac7f1017a10d432d865f1192194441186170dd61bcc33186690df219fc06a876f1523056407e48bb84220fb42d540d58cba196c465865101aa034c45f8899099e21461578638904709bc134876f01a622623f8c6810cc2197473b85750aee196c291830d06021fc441187b100e204c2411c4350cb6197c4648661118e197446586510dbf135c15a86390e861be4175826d04de198c411876f0dbe16ac01b83e911791fc632d865f1192197446585290a4616ec2de8455117d1d0e15a84d70c2e18e438cc6eb0dfb1bec37c46818cc2197473b85750aee10d432d865f1192231c46586510a460c341808681104609b410786fd017a1c643f886170dd61bb433186650df21b842d5850f07da18e43a182b500da39b23f8c6fd017a196c32f88c90a520c34183849302061dba38cc6fd017a197432d865f1192232c18383010b7616fc12688988dfb196c32f88c90d02208c13683ff0cba10d446586510dfa16f424584cf0c2e10dc72186ea8dfb1a04330865d1cee15d41c784350cb622fc36489db08860c8c55146c98cbe19842a846818cc2197473b85770cb6197c46488cb0e320c1c18082f90d8e38e444c85bf0fe239d445d44359cee196c38c84350d021b1e2da85368d03196c32f88c90cba232c33088c70a7a208c1838e770aee38e444c85bf152210d429d88bd005e00dc0ca865b0cbe232432e88cb113216fc38c8a5b0462278405c80dd001a018c3f88850887319ac3404435886a196c33088c70cbe232429d88bd0a7a208c73b865d11961944291830d060e0c042bb85751c7222642df82af0d8e0c641d48325117e122c26786390dfa19943648439017a0314736c1310f611b1e32d865f1192197446588990b7e2b1c33088c70a7622f429e88230a52148c2288aa9117e10b4017803713c203940388e6e886b196c3308e770e3219742bb8575071e10d429b865b0cbe232433088c70a7622f429e88230a5200dc3b7849304de00d43a183ed0422056c2dd865d11961944291830d06021b1c2e68453113202f415780fd0cf219ec33186650df219c431c80b109ae014473646c78cb6197c464849304de1984463815b0b7614f4411853b0cba232c18383010bbe22fc0b784cf049202f407e86790cc61b1c18f8438886b198432e8e770aea15dc32d88c70cbe232429d88bd0a7a208c32885290a46146c183830106320e7c19285d70bbe22fc2d9816f09760924462803506ae02f43a1847902b60fb421a88c09cfb0ea403a49e393c6183c4ed4e7b86020c1c1264e7995160a4c53a48bb853622ea73bc55b0aba197432d88cb0a46146c18082f9053e130445d8627118939d653d8293152139ce330865d0a5a148c01085770afa156c1d64e7180220032737c523061a0c040974e6d825e1ec23f8c65b0a360c3417c8a45141205343f88135030e07d44da485194f6262c32d830b0602214452d4e6b824639a634586690dfe18e2428c1e103862142733c6610cba15642ba4e65872a0dd2731c23b02d939860df81aa9cbf198432e855d0ae91e762a48620854b397c15482a50f39397e3cc82b30f8513ae32b848709d6144a723c2f10c2a391c3564e5d86260d0a72dce45024d396617c851b029d0afe15f815f019a04b2725c31107e213ec72a8e4b0a620de424d833092ff25f44bf830e9caf0c9427083ac9cab136426d83309ca715842cd4e518d560bc2725c3f11c9614c2727c311065d1aa635482f09c9b16cc3024e4b86a60f5a724c66b0db5391e33286ec9c8b144c34286fb0da110d626384348d3b1bec34e443589d612142008513086a1b44721c6fb0d8d1b5e33486d70a251b1615984d303920e6435086d90d891aa635487038e0a1c0a720c6fb0d4d38fe250861e9c7b0a546c34977889e092a2a6c54d0c4125d64bb8975061d38ee10d82bd02de078271cc16f057a092a71bca6314c20c3a71ac2d5053109061208e33832605ea4e4c9c713920c3a717c2b51c5d38c618a85630719116e22e845b0a25192e329864a9c5f195426b82f1024e1aac716c6fb0d0938ae17886e30dca1aba366c7050d9938a6123817c9057198432e865b1276160c49a48298a5a0c34185806d016d2096330865f1056209429d88289c4f0ebc1bb49438cc2197c4a14e25802a00324a1c53f0a82250a711c6610cb61662710c23302d9383e330865d1c1d387e21584069c3b007c0064e138cc2197470940db81b6386e068800c9c3304540874e1788b2102270ac5bf044d384e0e885769c230a441144e0f873e15d2706cad107662ada705c0b90019382611982269c0f197c32e84450bad38161c783749c070ecc1bb4e01803637da6ffc65f0cb611d43014dfd808602cc052405b822a016a6fdc00f0a6a37da6fcc00f1bef010c0064df58cc2196c0fb859a9be714b4294833d06d9) (q (ReplayFast.packedGroup 6 0x198c35382af001e1c7c291830d060204b405e823d00c600340668a45052a3a92031c65d0cc2018a2cbca390c1e2922229c9e313c1062e330865f13d6154422989eb001e032401c818b016623f475989eb001e196c330871f02f2073c03488290fb2036435b85cd0cba196c3308959056a135c73c88190cbe255c064877d0926014438f86510a46146c18582f9030614dc100855f0b2e12ec7468e451299114e4f58eb90cb61984007865f12ae03243be826f0926014432e89590e3e14b4294852306160c1c18082f906da00e405981850306062c2dd8667049205e40e7805f00d2080400687d909ae0ad40b380c1127a17342298537081e165c72e416782b2059a333c65b0cbe19844ab80c90efa124c0ac8651060e0be405e8e9c8317196c33089eb1092197c4ab80c90efa09bc2498159060e0c04126824b017a059407e867d03ba199c42f8697040e062a75cc00f019200fa4f5c30713d60c040ca824a9d6f11d413049eb9d6a02f40c4822b0cb6198473c88190cbe255c064877d09260564328830705f216ec12389eb01d2035474ec2610bc23a724f5c16b13d523f632d86611cf22064064877d0cbe197418382f911fa3acc2eb85b304c2035407489249d6b0c1c18081950491393632f865b1c99249632d865f0cc2255c294851b142211f44924eb38cbe197422085b50bad3ac62f082609d5f0bc407d86ad1d5b1bbc33d4eab8fb2135c05f8e8f10f603e2754c6ad05e13a9e18680431cb13a9614e88f49d3f189c4a64e538cc2196c7294e3582b203f405889118cf61bbc33846ab8cba196c33089590cbe255c2de85bf127a035c45840c9801e198432d871f0d56003418683070a52040c32e865b0cc2256432f89570a46146c17c80b901960324063814d127a177c3ec88190b7a291408384bf12991aae18683070a52040c05e865d0cb6198428d82f90086054440c86ab0fb2018e03280630af91aae0aa804500a2197432d866112b2197c4ab86510602135c15a8e8f0d0a198c3558ea510be2444424826d040e0bc416682cb01aa38d447a49118cb6198401b803112221d741048e9e9d4b197432d866112b2135c0aa80511d1e1a14331866f0086011418582f900be019c3ae80d907ce02c410188931cce080274fc3eb02ae3a7a751c6f91d43198c74fc66f016139160ab810709de391409249378cc2196c2968523061a0c2c18083ad06fe012c1bd894d016e04bc72c89370eba1f6440c8087020e266274ec26f0c2603f43798e9b8db219fa74cc2050b553a5e025800c9d2b0f5c1ea85590cc2196c0ff859a9d2715642cc4e9195622aec1d98ac89d1f0ad40934e8d8cc2196c1f283e1126d3a2e05c841e90a316fc4284e89868e0c7a743c91b030d258e330865f0cba175c2998576906b198432d88350a76258a41ac6610cb620d44884e858cc2197c2a74e838d1a1b3a740c5131cff19ec37786d29cf3146c73bc30d05f2053273ac6670ce51a36382868c9c7714a428d80b908f5248e2ac859a92430c4400f833082cf03f443d812681a3034432e865f0cc224842eb40d18cc2197406885350ae9034622280110cc21974296851b06160c04491857d1cda15d47338e5f0ab606fc115824701ae03440f0800d0086017c1ed80391cba06240b34ab9852a08a2529c4590809248e491852d0a52294c463836c866f0cdc1904a538022198432e857d1cda091c06b80d10cca2ae401d49238622248a0b3c45902ce294c52a8df5895e10224bbc4b30811258e2a08848906b14f441a49258bca2512067c65f0cba196c4ad85e5128d033632f865d019e03342ef4923889e1ada48dc30705f2098247ec307060225dc12448db86ce0cb2463c6610cbe06842a848c58cd619da452c135135d20de32f865d0a52148c2ec85df0b6a114a3e4c5611be91de6330865f032e154206cc65f0cb6249433089230cba0c0417c857d01b21de472f8e3b0aa220dc14d853d1cf2236a3bcc0d9118e1994334c19502f5199632e8661118a15f206cc65d0cc215f432d865f124a249c49186510a460c34180805103ba246c33480d9114a0abc1348e6d1596258c29d853d11fa20dc01a80370ea61de410883ed092602c433786710cc6199437c867b0c7203f426b80bd025a1f22736c6610cbe19742ec89218a6615d206cc0510cba19842be81dd1236075432d865f060e0c0473685750a66156c2eb89210f9203641244e6d8cba19842be81dd123b0c1c180824a9237197c32d89250cba249c18383010b7616fc2de88a5123a094c05e80d901ae1f243bc815709ae0ad4093849304de03f443dc6850df619e2334c65d0cc215f40ea80510cb6248c328852d0a360c2c17c85390aea399c2ad89210f9201a43a9815b04220fb42d586e70cd219d4056807f04020f6c43d80891235248632d865d124e1944291851b06020be40ab84d7056a18e437f86690d16049414f84c111b604244904e438cce1b8a55cc05f0019232646d86271241231e32e86610afa003c00988c586160c04460ce5f03c122fe330865f0aa200dc2a748bd8cc2197c5658a5b1133068c2ab48238cbe196c30247f18c2e0d3c37886e50d751ec6007800c8edf011400646df863202f422b469b8cd61a6a35bc65f0cba0c1c18085df0662007c01082488d0302e421ac01700190d2e023800c81ab39dc32d865f1192) (ReplayFast.packedGroup 6 0x1cc410582b302b60fb475188288dd702f42dd86510d4f055c15a86648d170c4c34545e58cba196c32f895b0a52146c18382f908fa09844a380d50bca03cc508468b8cbe19744b1837b01b619ae29985d88ccb135c7348e8e8aaf06540bc40cf862600541ab832c8133197432d80cf0132251a132c6ff0db21a2a0b9c5b30a6d02660768a10809f0c0417c829d0a460c04186812f009e196c04c817304ca14cc0dd81bf0aae0e3c73c859f03a219922cfc59f0fae1f1408587928ccb198432f8a190cca28e42a7834506aa0c7c513466580c6197c32e865b02d2062429e87d912b6189c4a8459f8efa201408388f08aaf198432e857484cb02642ae809a82e70264291851b0982158c25f80c98b6a026e18985368133148c02783130cbe197428d8099098212fc2da80c90bb2175c208800d02e6026c06640c986020c2c0f0826501370df41bd40998a460c04186812f0626196c296830b05f219ac04a88f1013202dc72c8751100a041c4b9899900a60154043808510aa036447186eb03c215ac10080130cd20f1c2ab86a68133196c04a88f10a460c04186812f0cd6013c294851b060e0be404c809b019228b42578a31020605344f38777100a03a407580d51d6e23a204dc3130792156c1c640998cb623c428d830d05f2041c0a68804812b217414a829714c5013e2dd865b0a460c3418082f9025e013c02580490192025414c869301361ce42cf86eb013219943eb87c50f26042c42e466586020be414c86930cb6217c47888051092041c7598a390cca1f622cfc30105f20a64291830d025e018c330865b03c6167c33588f511c616144c388b1148123d62918301061a04bc17c82990cd6198432d81e30b3e018c42e8109126216144c388b1822a2772335c65b0cba22c204dc30100920be414c804b0d2601fc32e865b01360274375866b11631f6c3eb86270f891a4e291851b098119ae18082f90532217c0ab865d0cb6194447d88f1100a135c15a863909de0b3c0838701028e19ac349485f8cb61df442eca1f0526288a424c65b11e220140838a2d095e28c204ac04f0096012406480010626198432f865d0a5a0dec29985d70afa395c19f80951091215632e865b10c221743138854909314a41868381860e040c01d437b8cc219742bb404f8cc219741bd804f019a0e042bb404f809e20be330865d0aba15da414c65d0cb61f6c32885230a3618e426584c10fad206671585aa8fb3018c32f865b11f214f4417477d8212041440b47398626198432f8551067e0d54332437b86f6013428d852d0366394c1ed8313067e060c1ab86658a5a148c1d680d10cca05bc41b437b8cc21974185830105f2013c0f0855b0aea0dec71182010e3f06540c146f9852e06b2375c65d0cb6225c446862710dd1aae355873100b21ce2355c05500ae1e7a353c5230a5a0eb41898357065d032632f865d0a5a148c185830101a20eb422785df12c6091c0f040638cc2196c291830d0602018c064812f0fb119e61ab803a8ccf09840c24663817a39ea2abc5cd0a6d0326330865b0192253432e865b0cc2256418082f90c4e3a92064c65d0cb619844ac82b509ae055c3288529061a0c1c33380c90efa040c05e86ab1cd50326333865b0cc20be428d80c9061a053440c865d12b2197c4ab852301d603a44a280d50cc6155c49e466384de124c15a84d702ae194418382f90b7a030409186850cc60982333c65b0cc20be428d830d029a206408288f506020a72331c6630bc21bac3094557881612fa132c30106160784066c6610cba15f2064c65d0cb619844ac84d70192198c06686510cbe255c37c885111620ad431c85bb1239033632e8661019a15d472f855b0cba196c33089590a46146c18082f9053623d42608e9e819b198432d865d12b2197c4ab82b50192198c37c84d70ca218e42de893d0b76214445880cd0026018c38f85290a460c9449b8e1b08ad08fe026800c8317012400640cd8192198c37c865d0cb619844ac82b509ae197c4ab86510316033449e418b8cb619840c5823f116202fc3be830d060e02f42948102847f062c05e80c90cc61be432e865b0cc2256415a84d70ca239ec2dd86388317004c0b280c90cc61a9c32e865b0cc2256415a865f12ae062c45881950cc2197c01f88350aae035c4ed418b8b7e09a411f40cd8b7a18e2064c65b0cc2055c32f89570cf203243be849304de03ea064c65b0cc2032445886eb0cbe255c32e8529061a0c1c17c81030d56035c504893d0916033413280d504c216cc2eb40cd861a0c1c29481030d56282417c865b0cbe19844ab86510c26178413080d5124a16d470340c98cb6197c33089570cf203243be8529061a0c1c081865d0cb619844ac865f12ae16fc11580630e3e282400885df01a2113c0658937001903261348157092602fc07c40638cba196c33089590cbe255c02880c90efa0564249826f031622c43338eab0a460c34180812d0cce197432d866112b2197c4ab818b116216fc007871f00c600340668a088ccf197432d866112b2197c4ab818b116216fc73c881901921df4137849300a2194418382f901d2035413085e10c261bac33186850d6e199c3ec46b782b2135c05f8e8e8ccf196c32f866112ae03243be826f0926194432e8959031622c42df8e79103203a406a830705f209842f086130dd6))) (q (ReplayFast.packedGroup 6 0x14c459884f02de2182055c30d002602ac294838081a3018c1f6821102b600cc199865d0cb6197c4ad8051016219dc33986b50dca1b6c35f867d01a2245c29d848f0699034601980650cba196c32f895b00c6194418685290a46146c17c835706be115c49f848b08a611944da8acb155214f4218884f0a2600dc3bf826f01a203ea232c65d0cb6197c4ad80650a52148c22b893f060e0c04136445393c22744229842b00d62762136c5c1023f0934459406b8b6e37fa034c3a1008e01d202fc30d1cb100ce32e865b0cbe256c031830d0a5a14a42918301006614e429d853d122e213c107836d006e00d4017877f0ebe0564137849307da017c0588e350cea19dc33980bd0db21ad437286b10db619f407d8069025a02f4032865d0cb60c1c18087db018202fc49f88b3064a094c0b7807c80d3197432d851b05f20c340a8881b017a1944291830112d204c40a081430fb60bc408f851280bf196c32e80630cbe256c019853d109e065402880630cb6197432f895b006614ec48b853d109e00d43af80370efe00bc29685290a720db4032805d00be01a448e8e6f01c901a6028865d0cb60c342918301064a249c02a812f0fb5017e032865d0cb60c1c18089e104a62714459823313990176032865d0cb60c342918307060202f409882530fb602fc45940338cba196c32f895b0d161194345820f0d0a0d9c287865b0cba00cc3af815b00ba1b6403486e30dca1bc433f865f12b6194402f884f006e068c3bf849301fa185c05e869680d3018c32885aa80bf0624364405d8cb619743458685041e197c4ad86990342213c136818c80671a2c3428367041e019432e865b0cbe256c186852d061600b405b803500660144427877f04da0564249806b00ba24fc02f886100d21f6c060851101fa0ab433f88b30db2247434c8165031d017e32e8661037e15f202ec65b0cba01ac493865f12b6124c02880650e4214a4291845708a202f405c800d00ba017c3ed886109aa0ac40b3406b8cba196c32f895b0926014403287210a52148c030806d00d6003443087db0562144449f845701721142288c0c109a2059a287c0650cba196c32f895b00c60c3429685290a460c2c288850f07da0f943af8927016e00d4019806d00d60144427877f10c21f6c13682b102ce030430846a393b6094c11d88b2841f018c32e865b041e084442780350ebd1a5e032865d0cb6197c4ad85290a460c1c180825308ae22cc2e0893e8d17198432f854f0d0b197432d851b05f20c340a8881b135e27fc336c1351471184605e8457127d11ee36c8674841708441f680ac81a305440a1881a80cb019429c85bb0cba196c32f895b0cc21944068847b0efe09bc24986170dda1bbc370820b0a72018c32e865b0ca222ec3af447b917e0192105c0350aa1034632f80650cc2153a032c30100ca148c186812d0416196c32e80d111661f6c0ab80650cbe256c39080630a5a14a423d826f0926184429d853d122e213c1b6802f006a013c3af805104220fb4058866d0ce61c1437286a30cfa03ec342800d1d4e206c07580e9128e232c6f9817f1276225c04382cf0b0a07aa342c3070602001c039816f0491184e32e865b1d4e010c40d88a514711846308865d0cb601940688eb51165184632e865b0cbe256c2dd847b04de124c32886170de21b9434b806501a222cc03183070602213c107818f02ca092223dc65d0cb6019422dc30d0a520c1c23d420b8cb6197403285bb0cbe256c0318651061a14a4183831908b6245c105826f08f7040c3bf445b8cb619743ed865d0cb6197c4ad845b08cb09b4137884f006e1dfa22dc3571d6601942dd865d0cb6197c4ad80630ca214a428d86110efe124c22d853d109e00d43af821107da11ec30985e108f2251c2328927064a24fc06089d90d0a275a232c15709aa015405886770ce61ad437286db0cfa144c23280fa88f7018c1f682110cba196c32f895b0926055c37686f30dde1b64338867f016203f402a80c1124e0c9449f445b8cba196c32f895b0c221dfc24983571d66055c03285bb00c61944294851b13b62b0c30b80c10dda1bcc49f86ef0db20c94369867f124e03ec1f284d508b611ec4a3461186ae3acc0ab85bb0cba196c32f895b00c6194401980370ebe213c10883ed0a7a2b0c5588685159a18442d986ed0bae1bbc1928671124e015405846858cba196c294851b0bc2117c23c894681a3197432d80650b76197c4ad80630ca208ac13488370bbe0c64068820b87d214ec24787f081a3245c1928e6c80e32b0c4ff8461128d0196463865d0cb601c4068820b00ca0e3c32f895b00c614b4294836d122e14ec5518963097b1094191420b80e2113c4b140999196182404c407180e2034432e865b0e42197c186852d0a46146c17c8685088a113c1d6868b041616cc25e468b8cba196c18685230a360c0417c804d00960dfc14c814f025e23ec42f87da8d0b197c32e85d70a3616d42d9865d0cb60c3417c84bd8bca053440d407181a20e94038420b8bb2036c2eb40718cb61974068806d0ebe01c43ed8067002e014403183ed0422056c05e865d0cb61c8418685230a360be400680b9097a05344a9881b099a041c0908ea10d090196068804f00a21a2c022804700ca018410586eb8cba196c18082f90532025447d420b8b76018c32d86eb0f3e) (q (ReplayFast.packedGroup 6 0x196c495892d0c4624a235fc6450c611aee25a83768d470a0c1144699957228a233bc6610cbe19da34bc53d11a11a2e0e181ac8cfb198433e468583c606ba2c4c6610cbe19742c4467f9562009c4ff467d907e250c48246138cbe196c03188350c2614fc48a467b8a7a14fc43a4677911e207c2a088728ceb1194330865b11be160c471467384aa08a2336c65d0cb6220c44086638c460dda30ac839107614ec41846138cbe196c41a884c8c2319142c645e78cc2197c43f887d0a7621c22f2c53b108117062f386308b1325544238541121d161632e80d5116e188c45c450f8c52189c01844eb861a24c4312892e899f0a5c0d744539cc215da186c65d0cb62374471862311c10246185807f05f208041b785230a360c0414f84c108a6024443288dd03d2116a048c36f0a46146c260830d00fe39641db845b0ffa024443344538cba196c22981e9076e220c312888089170e3c1b944658b0e1614031445b896a2902229c297148110c604380890fcd0ff625a8374870321c4481858311fd03f60ab80c104d603f2193c5c90a6d09b62c4853d0bd508e61fb84db0a61083e1fe80b6840b08142d441518baa138c320413182be04c20a1c68d0ded039600a88da81bf039400180de8283125c27f83f10a6104b62ac85a0823f144c741814881b7036c39d82050eb9036e1088203112503360ad805509aa049a055c1570562014c09340998caa133c2e1863880cb08cc11d8c3e80bb16d418b80b9088a1082019c26f0926144c73f80f88063196c32e805d0efe00cc3758049061a146c17c814d03ea060c01880a080bb00cc375804900fe197432d865f12b61c840318651061a146c17c815904de124c02e80fd0cfe19ec36c86ef0de619c404c8011001a02e40a6881b0bca178430a853b0a7a245c427820f006a1d7c1f680ae80bb02f432e865b061a148c180805d025a1f6a02ec05d00ca197432d85290a46115c49f80990182116a04cc65d0cb60194294805d0a46115c49f865f12b60c1c180826d13c101c61b3854e80bb01741b38e8500bb00cc03f80650cba196c32f895b00c60c1c1808099127e122c02e853b0a7a245c4278035006e083c3af877f02b60fb4057826f0ce61b9433e80fd017a030c08f405d80ba036c32e865b0e422ac405589db003e01c400640ab8cb6197404c893f0cbe256c0328acb0b82198c459409980ba036c32e865b0e42026405580cd0862008400640cd81b60264055805d0cba196c3908e1c81572ac432e865b0156276c038c0b91c7601c2055c0651596197432d8307060202f4055409980ba00cc03f80650cba196c32f895b0e42018c29485230a7614f448b884f064a0c9c01a820f006e249c006875f0efe0f940ad826f092602bc33b86730d6a1b9436d867d01fa02f422a840f0822251c4a984c909d50176019807f0cba196c32f895b00c60c342918301008604bc3ed8157013214ec29e8917109e00d410780370ebe1dfc1f6826f092602bc33986e50cfa03f406080bf00ba24fc459832502de033206dc35700c6197432d865f12b6245c29d830105f20a7451c8a8b0cba196c14a88fa81af07d40de4099951600cc32e865b06020be402480988157093454582351165026614c8a3914ea0a4447d40338cba196c32f895b00c600cc04c80ab01ae26bc29d8357122d035e330865f06aa153a055c0990066019432e865b0cbe256c06b806b01560e0206bc099134a01944da865d0cb614a429180db135902ae330865f06be153a04cc03301560d7c04c40c5802e1dba04cc0ab0066197432d865f12b6018c186851b05f2031429e884f006a00dc3af877f02a2206c0428087112e24ec0bf833d0131034e0f083ad0af902ae05580330666197432d865f12b6018c48b83e90a76123c1a686bb0dca19f47428961086202f4069877f04de03f2069c65b0cba050445980ab00c6197c4ad89170a763a14218896107d2123c0198333069a1ae437786d30ca20c3428d82f901ae034c0a889ff127e1f6c40d814309a2144a0a0c0630cba196c32f895b122e14ec74280ab0862004405e896100ca2b2c52b83e9091e00cc199834d0d761b9433e86bd0db21ac43908651061a14b428d830b05f209a42e0823901fa24fc3bf80cb001a05444ff86131036050405b82f104221d7a218c0651596295c32e865b060e0c043514381936a26bc30789bc81b71144215893e81a3157470940ab8cba196c32f895b00c602ac29e8195109d02ae01980ab06be1a12062c65d0cb60c3428d82f902a227fc336881a815702ac00e816500ca197432d865f12b6018c48b853b117a03140ca803c818b031432e865b122e02ac00e8721061a14b418580b70702034400e832f065a018403680db02f90346031865d0cb6197c4ad853b00ca14a42918aa308a2034449f4381818a018c32e865b0cbe256c48b853b0156007439080b9001a184c4ff40d180c6197432d865f12b614ec390831b0856249c56180611c150316330865f113102ae0b2803300ca197432d865f12b61c84031830d0a5a0c2c183830101561d7c05b8013018a245c29d88bd08ca0cb4036824d02f90316032865d0cb6197c4ad806306ae0d7c01a8465109e14f456540ab8066019432e865b0cbe256c031830d0a52148c18080d102621f6c055835706be115c232893f159627844c580c50a7a) (ReplayFast.packedGroup 6 0xe0423288730b0221da4edc6990356299c372831e93b3156c34c86610cbe197418583010aee15d42a883a5034607824ebc1c302d1274618086990cc219742ad8577061615d41d289cd8e3e07824e2c2930451262e1c785749247198432d892291830c4c0b286610cba0e3c2be852906160c1c1808189030623044c5809d012e07d40f0800f001a01d401c80c70205262e0c181e30cc219741c7898b157e26b62ad85749317198432e838f0afa06fc296851b06de0f6c3e481ab14f523060c481650306198432e838f0afa196c18582f9135a23044c581d51d2608020d9c6610cba15f418582f90ab6388c1c481b3040126d62ad8388935b059428d82f91182262c02189a58166053405148c18cc219741c7857d06160c0402888c0933300841964995833e06124b9c201042a06124b4c2df029d25864d189a50a6125660f188609257078c0d3892a92af0d141a0495584aa06124a9c197030925360138ca8928f19cc0c24945857a084c1874943946228bc187493f8c1e151249ec1bf03590ed61da837292770fcc19f4937832e060a42ec4b110b924d622c8e5c92671014496c34508b20d02495c673030d24a66b88925804e320a45ec367117901f663e8023173101e603e800100f1247616c82009093096c424491784ee18721e0c3c106b20cfa487c357068112f625384bd0841242612d8228920f096c708490588820cc2438c34510e1240e47e84209203110447fc41f11fb000c19848f5804e31f2474c3b306e5238e0cd818291c3096c41f48df84de1aca46dc351067d232e1aa833e917f07a40d548bd802a393a19dc3b3067522ee34882f091730e3c212833091670954458c189030905d60ca81748b8f183c2e348a584e6098244cc4b106e9090e1218e32912708d41124245848a05f20f8c1f10322060a1d3c3a7066121fe6b9887d804e321a43ac45f08c631fa438c833067d218612a818690bf06240b4485d906221561bb885188b220d2427c189030521360ff8182909308c41124847830e21160f181aa908309540d781e3030d20fe1198224907b05a40d5818903c6060a41dc291044e06b41158839837e05f241bc345067d20d61d78e5c90670ebc1b9483189621022415c5a90f3b390c369474389b612fa37dc1571cb502460d2809080670564019466582ae199237bc6550e851bbe2bf86f68a23123428846ed82ae38ba372c6990dd919f634c867c81fb123407e42058cb2081236dc65710a11b6632c8e988dab197c3ce454d8cbe153230bc6570c2d04960ab81248247055c091412182ae0482093c157024d02c60ad80b0815b056c05645ab8cb216aa07cc15901f103de0ac80f681f7056407d46398caa18e22d4c6590b511af636c86bc8d231b6434846c38dca1b0a352c6e50d491a7e372869e8d731bbc35c46c18df61b02289c6db0a251b4e36a85128da31b4c28946cf8da2144a358c6cf0a250bc635882f08d5f1abc1784829862238020a2c1550289051e0aa8146815f056c057414982aa05220a8c65d02a10cbe32f8e3e841f058c1074069803601a2157c021065d02661578098904b0074714420b82b6082a410c659117519a60098668903f0064739481d862e3a2a3f8c3111ca91f6e13c8e3884830074120479f88ca20aa196c311065902de0b180b68257057c095412f82be04ba1c4c315071105360ae814c8b6319842d8433186220cc220fc317083d107618b841c88370c5c20d432b86220caa1a0c31306810cfe189833e88430c5c2104423862e108a1c2c31507090e3618a838c820705840814387862a0e1a1c5c31507151df62ad8e0e8c43197c310461f8cbe187a30ec65f0c39052e0ae814a829f05740a7464f8cb6193a326c65b0c99190632e86408e0b011438240e5862203923b7c4df057d1ad60268e308d5b1a645354695831a0bc435686ef0d291ace17885131c921aca2e0c2f10d6a1aca28cc043016601da1a1c31307a60d0a1efc2290b8210221ecc3df0a320f623aec1a103051a66463855d0eba1df432f865b0ede16dc542860504aa1a623b7c75d0ede26a428d852d0f920f74559877d062e2ac42948ab70c8a384c528879f077201341c4838d073e129c1b68613031218c40b487d7850606fc0dd479f9562197c32d852d0a5224e4398860f06da3acc55a477d8aba1d743be89a90a3614b43e483dd155e148c3cf8315009a12fc1c6479f955a0ee43c9c4af06ed1df62ae876f8eba13ac12a8a850d46035a3aec55d0eba009c01289948ebb0c0417c829d01af012406b473b802a0db239cc4b106ed1cc632f865b00c624e429d89028e430c0417c829c8e0b15740ea81ba8def0ee41d989aa89d707d40c3430d861a143c27546f380c6198432e86f289d7197432d84ea8de7237c31289348de3008c50846ed94d629d41a38a668dd7197c32e89130c46242230ac60f0bd9150633086150dd6150429e88fe8dd7198432f89330a7e240234bc063127214f441e46778cbe19da30ac6610cbe185233dc65f0d2e20921dcc3b90dda2aca33bc6770cf6208429d881c8cfb29cc22f8a6a8bcb197c2f286ea87730edc1dc8aac8bcb197c33e89430bc91bb61da8abc8dd719f4483853d10651b8e32f865b00c6254429e88448b0b1614287865d01aa161431288c28dc3198432e80631296189447543818cc2196c1c046c98cba)))) (q (q (ReplayFast.packedGroup 6 0xc418582f90d2e0f1c1e482008d2f156c32e86610aea0dec1c781bf0efa00c40f189d913b519d62ad866f862a14da06ac77d1552018e1c7831e806303542ad80310136018a201c42b064224b420140d58062018c18980d50cdb157429b44658aba075402281b88263198432e837706ea11940984651872a0dca247c48f0cc219741ba8131826206aa247c50f035d04c60df813087731bf436740d5830e035443083b914fa271454943b980c600c432f865b00d6180c22c83b914da37d453943b98062208c12a83b9138a2a1a1dcc03100c6208c32d865f0c06116412a806b1bea27145444091925a1512036c6610cba0dcc1bb838f0a1e24f42be403180c600c40c38357091d00c6036803108ca1944330865d0a6615d41c7809106e62a72048c06303060624018865100da198432e85330aee06fc29685290a46146c1dc896103d2299c0e88169149900c60318187091e00c41ab80628063018c0c3865100da198432e85330aea00c433a866d15521974294852300d617fc55084511502397433783790122188c4438401110919d62d9866d8c8a2aaa018c183030e1944330865d0a6615dc18382f904c2197c32d8895006216cc3ed866d155119be55085230a362a7425d84af012119b62df88628ca3197433085330aea0e3c031818707d2179e1a08541868a0c7a247c34107d317fc48d43b980960f240528381806a0cfa186c64514f9081623e8e5c83cb09840c3406d9246018c32e86610a6615d40368abd0efa2a941c7818701aa2b4403585b3158a2b3c06cc42b0645035618382f91d6101b6430836f00c6248c330865f0a46146c74385e100d616cc56284bb151a2b3c257809100da035416881e5010610244a484f107da036432541e585a21784330865d1186252c2ff83ed1282081427886dd0e06192a06ac65f0cb600c44a885bf044901b649180631d0e01ac56284af0a460dbc28d84bb0cc2197429985770aea196c29681e50eb601b406a41e580c6197433085330aea15dc1b78e87124601ac56284af03ca2a34312822883cb148c035851b097619742968759118601b603685ff121e0eb2048c65f0cba196c44688891116020e3128e1480c7231c34c86610cba0c2c180808300c627342bb40638d32018c4e88923157a29b4296851b07aa0c0417c80910ad60c3442c81a703c90c364e8869900c629b4164c4cf1459024634c808303060c0418586610cba21cc2be40839246274434c8063157a29b4556852d0a360f546fe89ab0dde07a42f340639246018c34c8a770a5a146c4e883d5010602444d841e794b2036e0e1883c8107020c003892300c61a642a08829030606240ca80da82630e3c2be40db930e29dc4eb8a5881b3081472187068107248c03189d1010626c41dc86990a5a146c1ea830105f21a4c14d830c810714b4491851b13a20f5473b80a880c7018c23283b30d5a274434c85230a360c0417c8a2909820a7c25a829710cd018e247852d1246146c4e883d507d21a6432f865b00c629d404180d90d2d020e1c0865b006a00dc06c87570106198432d80db0f3e0c0417c899f1bfa04c416481e5853e19d206cc30105f2160c3794063891e14b4491851b13a20f541f483810a82060c0f481e503ce14b4491851b13a20f543cf83190cb600d401b866300c61d5c09883ed00a20ea405780d90cde134c36083988263197c32d86510a460c0403189390eae1dec0ad83ed015e09bc249867108f63ab41788a91056a02f409887cc8cd70c0417c829a8bcf1974440865b11060c0417c8625053e2192247c52d1246146c4e883d50cd90fa64e8852d1246146c1ea85e7076619b42f383b30a820c6429689230a3627441ea86990cd6216c32f865b07d2160c36c89390dce123c35e834e8cd714b4491851b13a20f543cf85e707660d1433187308bcf0d1429689230a3627441ea8ab10cd6179c39885830d32216e18082f90de70a6c379466b8d5a198432e84650cd614ec03188910c4a06ba335c4650cc2197c32d888f0b0222522a0c52d1246146c4e883d50a520db433583810a822aec55683471539150633585290a5a0db4491851b13a20f541c086e50cc2197443b838f0afa06fc4c183b30a822a8c1ca885b1bfa25fc0d545418a5214b41b689230a3627441ea866b0d3215042f388e912fd260e294852d06da248c28d89d107aa19ac1c08ab11532260c2f38395076e216c6fe89a892ff14a4296836d1246146c4e883d50cd60e04372852303d2260c4b08347135d21e61d6857490ef14b4491851b13a20f5433586610a4621dc4bf89830cda0edc4d48dfd075a03642c08878930714a4296836d1246146c4e883d50cd62ac42a083810dca1a640f489a911d30654474497f8a5214b41b689230a3627441ea866b07021b9434c83b3068e19b40c181e9032a26bc474cdfd01a521de4748a988cd727444918aa5157a2acc56483470cd6296418f86610cba0e3c1ca857d03ba261a335c923154a2acc1a389d110ee2b3c42786610cbe19740b4816b037e08ac335857690ef198432e85230a360c7c190838f084a10cc215857513ba2b1429980b909821082069c6610cba14b4291830b0602034a42dc30b060e0c0417c898513060d1c4bf485988ca198432d88590b06216a33bc55b008e0e941c445418cee11942a04873832a07821c0c6610cb6) (q (ReplayFast.packedGroup 6 0x5a452541a980d6198432e852d0a4615742bb8575010707541d6404f80d6198432e852d0a46013c2ae87210e0a020c43c4095872a0c7a041c04f00bf1a6403580310a5a146c3e4840e809f01ac229845b009e29b4149803103c6198432e8577037e06a2027c04f08a6116c23c80950ce619ac20586610cbe197432d86050c1216dc22c857700be1f6c0418df5158d020e04181b314e5020e32f865d095e020c47685bf11dd020e32f865d0cb622ac4568083115d11e6035869288b701ac185830706020be454381b31c6d114e027806b0062197c32d830105f214cc302817f05361a4c02f440b80d600c432f865d0cb60c0417c85b31c9a180c2eb817f0536017c291851b081612ea207c35703ea0f6c19f43e98cc2196c7494371933e008c4f94205837e06c6422803081b32554112404f81b2013c0d8820505061a14018430d8ab214da102c06b0062078c330865d061a06cc560860f040a191455e855908a50c36035803103c606cc55f8e610cc219742be832512c50816035865f0cb623e414981b3150d06c602781a500d600c4349866b00be05fc2c281b100d60c341028370861b01ac32f865d0a1e188c47b82058bc606cc56041b180d6013c34981a50cd60fa40d982050c1e2b0202fc40f0fb2143c371404f8e4201ac34981b10d3214e401887051cde017c027830d081e05fc3e4858515a22af42f1845b06e1103e330865f0cba103c287862311e623dc29e882c881f197437083710a7a210c312882686e3197c32e831d929e1894476430d80d619145608a49096a1b84157c58106ed013e02782af07d1017e0fa805e855f196c2cf8597148906c606c853900d600c40f1830b05f229b453e81b114f60abc1008a77061a0c74189804f001e010c00683711cba10361d7861087d3197c32d89510a1e23e21b8c65f0cba19ec2da840f0bad0c7629685290a46146c1b686ad07aa3acc1d984bb08f219f436442af9cce0e3c32d85590cc216641d7806b06e629b20d8c6610cb606c43228a770ab216641d7806b14da198432e898b06e506c630785eb1166151206cc2af0bce01ac01886610cbe197432d80d9063a2a745608a6d0c1e244c48a862511a206c4031857c863b036415785e70cbe196c18e8a671556183c48a86450f922a9218ec0d90bce01ac32f865b0a46146c18e837114f90c762f385bb0062198432f865d0cb60c1c18080d107d2183c48989150c4a23440d8857d04960e3c45185c306390fa6330865d063e0e3c1ca857d03aa263206cc0d9067e0ebc03685e700d6197c32d85230a362b041b8c60f122a130437542af8bce036418986610cba0fa41a083710ab20abc2bb437180d6179c06c83e906820cfc1d783710cbe196c0368ac1157a183c3228914855f104c1d485bb06160c042b581e10a6e0abc20685b88827198432e830b060215f44cc832d003607821b8c65f0cba196c291851b14da29f43078913122a1bac31183710976102c1c7832a87d300c4330865d0aba104c2bb81b107d1104e189806b0062198432e85230a36157429b85770362123c25d84130681179e03585e7157e06cc53d86ef1c0a397a377c06b157e12d452245e781b20c4c18082f90bce1bbc14d83e88ddf036418986ef0b6a14dc2ac85e70682197c32e85d708163acc32d890d040a0c3453b46ef81b20d0433dc5290a3611f21f4c50f0cba196c1f445e780d600c432e865b0a46146c2ae882f0a6e06c42da84bb091e143c1f4448f8cba196c466890d0c4a242a1f4c8d50c46234a06cc69900620c0417c80d905360254330865f0cb6234446a88cf0bc619ec0bf88b4840b01ac01881e303662a7455f8e610cc219742be8963071e109418e41b38062078c24740d98d3201ac5608a7d00da01ac56086610cb60ebc7498e0c81ab06fc0b6406b8efa01ac4ec855b0062078c330865d0aea15dc1c781bf13b501ae3be855b0062078c330865d00d6035406885771cc2299a06ac06b01aa1df4526855b0cc219742bb81bf1c422a02035c0310ab606cc18a85290a360c2c17c806b01b2034429b8201079239740ca81850bfe11f206cc0d500d6198432e855b0aee06fc2ba838f064610ac52a8e21151101ae06c86610cba156c2bb8575074a0e3c018831503c60c2c180820503c214dc37783af0bce01ac0df83e9030a06240b4861114b91bbe72e84130d690366330865d0ab615dc0df80d5036603641028a591c422a32102c0310ab606cc18a830b05f2034429b820100960f2472e8413071903662ad81b30cba19842ba838f01aa036456241b38cc2196c1e3859881ab081401881b30dde0f1c56783af03c61844569806b158e03541a2834108b210242598a4481ab1df41028aa900620c2c17c81b30dde0f1c1e4820101a2296c330865d01aa0c7c2be81bf118205a2377c77d040a2aa434c89d9156a29ec565834701aa00c40f186610cba19d6730857c836708142ad8e230efa2aa4018830b05f219d410081b30d320e3c34b46d9837e05a233ac2050ab61df4554804b07120e3c33a86978a820cfa33ac2050efa2aa44ec8ab51d122b2a102c55b0062148c28d830b05f219d42da86971c46081434c8201009612fc1c642058d2e19d42d985b50a52146c10246978ab619743308575074a19d42d986970d320f1c1e4804f0db2191437889bc8db326c40118a028d2f) (ReplayFast.packedGroup 6 0x14623fbc16302ba1ccc1f683e30ffe163c3fb487b82ba057c0b08763020e1d9a3eac20b022a03e23e9c16302a6057c0b087bd0faa1f4c39787650fa20a24147865504de08441f685c10dd216a2409c7d3020a204a3b4c15d02be05843b481050ec921e607482631176052243bc15d02be18a4312837090e705740af86230a331464401486f8a3a14bc024804d07b5032e065810290db1d6c179486394a6397242dc1f503051a762b1869c889709f42e98620888f111c22582f290b30e7c1c5484b86820fc472e4843857a09223f0c559078e013434e87e10b3920de1c583ef07191b1e18b86c6874f006c1d3483384621f5e0b687d7044d20be23a8e5c905b157c1c648238b1213ec1c540ff81fe00e240fc00300e91fee14182268fc7078c30847e18ae206e23edc42d080d1cee29581630a5e058401c873b00811a0e0b1815d0792028a2abc231044d048e09181450d1a1a0a172cead1d510b8e17182e50aae049a3ecc4f705a6051a3e6c16302c2062402043f581820c8204bc3f5012d1f2613c827103091e7e29982bd058215ea3c1c01903ba05f23bec35f067d120e137849301f62444057447f8906145c23f477b86220c4c297852b06d91de625984068eb7126c24a834083b7130c26084fb08e239720ebc1db03ae0a8a3acc2c102a11d5e02181fb01420b6c0c3473180960f241c447218dc224ec2d8421984321814370833e8e0f157c1e6838883e3118420240318026065402f871f03e205ec0fe806b0061073e0bd805f030a0b64138803080d7004c0e78039041e01aa0e7c275030907360dd81bd039a072c0f982a28263073c098453d8c0a07440dc4131837206ec29e8130812f085c04b80b68e071414379c2dd0c991bae2b1869d0d6a1b8e19f8e5d047313e411c41318032073c09886e30dd605f2378c4af080d1bbe0dd81b902f205f437282b70ddd1bae15b86ea8ddf0b5c375c21505451b960be827902f11b8e0e78019026209e40be46e187f616c2351c013032a1a8a364c1ff030d1ab627082f28d4705e415e817a8d3b01341c44175802605d234cc5050c9d1a4e1a383208cff01240fa85610cd719ac06b42b9837a0ae40dc467d8ac2168211cc497047119ee1db83768ceb074c31e85768437060c10d81bc8ce701342b181a90cd7060c10dc1b905aa09cc10d4663837a086c0dc45098a0e14242d041b38ac606ca10dc21b05720a8a330c4b50c61197e21983208cbb27a432dc16302c2004c0ca80388c27058c0ae860983ea0282302c3f30b2608642d8460183ee061a1b2c0b90022110c4908e4f083e10841b284f9047117fe281814a8bf313fc17945978bf2245a2a6c4990c3d09fe13f854c838f135c716869d024a0a5c0e345018a02165a2f4c0a70bcf140c2f2c2db0299165e16e86010c9916261cf89b48b0b129408145818ace14da2abc87b01f114fe0fb84648a7b01140dc82d7037514c62d6859c8a5b136c27084208a5315641d585238b5a15e228dc19f04ba0612018c031128908e60188238828300c40a0430f8062392a179c0310a610a8e018830e85430a4c14b8c1084a30a8417982a2849f094417d824e86e30dc440a4519820e1f0a287c5630a6d123e436886f0c46219a245c293044d11e6217840688b71f1c404810511b1114e3c187e302121f82209c1890a89103e25a88a0881700840bc43e99c2e39721bdc6a303790dc647781050fa90cd60078518861716fc0b543078962101a180c04b01510b262318408840b07a40d740ed8ff61fb4076876683cf188c40241b3809a06ea0d4c04d037905c622f84048263073c00c817881a70954275409d84b617b2038c01f065901ae0098195007d017e0098556809f19142f440318cc21974296852300d600c42ae85750aee075402f83ac806301ac0278a6d0062078c164406d852606ba027c06d01a601c402783d303660dc2027c09d009e0d140698413071e01b4419807081a701b40388e5f018f0e3c419409d8a5a01b4038806b0a360f6c01881f5006201b4038852d00d6146c1ed809d0626031c0068131001e034a098c8c7103e05c4098820514e904c60368071075e013c1a286130cc60d1432f865d0b1214fc29d884a818f000c0368031009e0d14038852d00d6146c1ed8097013a0ebc2948307007a00ec0ca810301a6031c245807480e320dc027406d80da06cc356406d8d3201c41f488c7009e0d14035806d1d220cd41d9834714ee2a941888413075200544c381310ad6155c0f3413186161a6402783450cc21974294851b060215dc29b81e1032a06142f285ff090101b60368699118e013c1a286e50916104a038c06b0a5a146c74a404f809e06a4330865f00e1034611d816a809f06a4027806b157603447598ac3081629d41bd8559159212bc098437b809e102c53a803103c639841bd440b809e06a40688eb3158601ac55d8e5f071e0be6257837481a3013c565804f0cfe013c330865d05f21574068857714ae06fc0b6823315150be617c83af009e102a17cc1a903630d5c19f41a9809e00c418582f9035206c453a840f075e0fa4100845b0086114a22dc06b0062078c330865d0a5a148c1d6867488a7146c17c89a4881f013c0d881a9081729d4035806d157506c60d8838f035201ac18f8a9d0366299a0d8c65f0cc215440d48779031219742be81bf0362))) (q (q (ReplayFast.packedGroup 6 0x28f409080d50c22291a090c3af076e1ad451540d58112287409081f7011228742ae851d05ee28f432780d5024621bc0dd81d1024a28ac18a8859144a28542ae852b060a0bfc292830905ee05cc29b8a430b6e250c2288a21049610ac11988a8824b28f428e82f70c9e0354713812382ba022450e870512e2058c35a8a2b02460edc456412382c6057c3aa893111ba1f2c312805300aa24bc42b8573123103560448a1d0aba035406b899681ab1a7c28e82f70c9e28f40448a1d0aba0c1417f81731442290c32d8a15049608cc0918a2b01aa06ca091c07f0a3a14bc1b783b707b6229c314889a8243022450e855d01db06f4024899700462792044c51d05ee0514044855901da048c0908147024904860a280ed011214ac28e830505fe149417b864114860484523864d0c3a054451a860f063a25420a8c55903c9048e0b1815d00121c5438b870b01420542090c0890bc2290c17f85250c8203b40a285590afe257c295830502460994090859b040616b431086ab02ba054c0b087fd0ee623bc47888ed05a613dc31b864b04de1aa2132c64314420a4c31841238d56219a076c2ff0a4a048c32080ec82471a7c04485590a3a0bdc091814782e61932076c15d0d3e02242ac851d02c60bdc07681210c9a288414987330a6e17ec2fe87490e8203cc4f240ed811205140ae851d060a058c17f830905ee051c32680ed050e265c05383cd04ca28ac2db88aa850f257c13285f114420a4c2bf815d02a6057c0b087e50ed61e842778087099a21942c7866e81db03b4132c69f061903b6182815d05fe0c2417b81610b6e17ec2fe8943144212bc14989e5145603b44478151810a265a0a3c57f02a2290c2ac895f0a560c1413281470c4207962d6859a828f080c0ae815302c20abc14682870c4e1dfc40d895b09de02140f28146855f080c0ae815302c220143bb88fb11f213bc04282cf028e18dc0f2c26f117505460ae8a430a560c14321862909da188c247880305a202140a386910e12192c2f0861d02a102260a2851d05fe149417b864f02420494320808903ca0abc247862904c90abe51e851d060a058c0ae82ff0a5e0c2417b81e9132e029c4478a2b07aa02842578007128616dc23a842284cb123c313889683cb0c1417b81e4811328f41328a470c8a223404481e906ee265c4478a2a84cb290c51e895f0a560c140a9852f061205842f08a210526123c3b988ef11e20b4410185830c6e23ac2d885390306205c36a88ec82a3057c51e895f02a6058447787c30eea23dc266860f092628d42f785ad11e5051651082930d090496090815d02c216ec09182af0b66288452382930ffa1dcc478812505a613dc32288eb07da091c36e868d02a20512123c2110b5104960af87bd048e214c2b7857111de236426b82b500aa0492123c15f0f7a091c15880530ada23bc26b81258c72099409242af82460484355871b055e14dc2b28567048e214a157c8f111d61c6c29b855b0ab228ac1578a3c8247048c510469f860a0bfc18482f7062a0c5c448466f90d221ac24985ef84220fb441545cb8926237a2e4c6450bdd048e0918569852606b21f2c55b008e0e941c541238526048418282ff06120bdc0df8209048e048c4b883a5145612a4257894300ba27041f282b1024a1a2434f855703910f960af89c1060a0bfc3e286230f86172c50a824904621e92091c15f048e048c02987c50e1e188c3e185690a6d091e0df816302be01e44b8805700a61ed2091c5b31442291c4e2825b13c904863a281211442058c0ae815f02c20a4c39987230e561d4439e84ef099a0b4c05f82ad02460546074822882430bfc292815d02be058c3a2874f0c8217240d2895f02a60c240b0815114420a4c39987370e461cac3a384ef0ae615bc266848d018219bc3a689c107ca091c36781e11c5a0144090474582c61d2c355c293144117260df815f060a058c17f852506120bdc3a786410b9228540e1897100f20e9451584af128601744e08a2104920a4c118873c8b930bfc292815f02c61d3c32081bf0b9625c42e4866f00b21aac314872a8cdf1d1431487528b9320944e081630e9e0c1417f830905ee15a43af8a2b073e289433785c90b6a28844a18293085a1d1a3afc30505fe0c2417b84af0d8e250a2e5c2ff0a4a19040af830502c60c2417b80790f0600641d281510b9601cc5158007095e10844a1474f8e9e189c31187508e9f1d3c314875e911f012c0b1815d111d068e0d18178915b265c02480a2915712bc4a148a39146247c314892691472324311862511b122560fb8182902f09bc2498e4683cf079c3138625102d079e0f387fc9123250c2578a2a8113078c0b1815d075e029c044488f83c60282044c089132d221e21c88c5110d1f563ea83ed04221acc1788119023a11ec74d820b026a03e23eac2110fa900ce108849304de0ad401987d5827e04f409c82f108f63a6c3ea4033856a135c1f68211092609bc3598513027604dc462820b022a00ca445c15d0ffa057c16982cd0b3e17dc45b48899d3611ec24888888beb147417b85f50c9922162fb859e85cb09ac10682f105ca11ec44245f78a3a0bdc2fb864c91130fac443ca91110b045405842e5841a0b94548479182ba057c08581090c4e1e42441c16302ba1ccc10887fe910305740af8801020e1f0228cc15d02be) (ReplayFast.packedGroup 6 0xcc082876902be0214131826f04ce1fbc09187eb0bee167c43b82ff0a4a1744320408582c605740448033020a1cd4153876902a61abc72882f10d86390c7168e9b1112021417280ad01561acc08c8a9081570224019810502ba1f7c40381630e6a14bc184850b018216a4168854b0b6202ac0a281e70b1e1644218880a8157058c0ae80890066041439a876902be15bc2b684531012014c05583f50731030603f815d011200cc082851d02be14bc17b857f0776202c1ee833d101e13c4327859e815b054c01982a71ca202143578e431cea058c0ae8089020a1cd428e815f05ee02b4029805508a6116c2b98571028a0b4412381e70afe193a042c16302ba022401981050e6a0a9c0af83e707da116c168856d0ae205142298053038d00ce044816302ba054c0af852f0612058438d87fd0ee61d2c08b80f9006603040918657092603340f2859f05a61f5447581270a7216c42bf811d11ba18144338203010a1abc35281ea823b054c044815d0ffa058c3a581610ee603040918657092600cc08b815f019a1c6c0f2859f05a61f5447584f701f20f8c043811d0412214c2b7814509ae1b5c37f8638823b1abc3598e75023a02b2066c1610ee6030409184930cae00cc08b81630e9605743fe808902a60334475821107da1f5409d8137090503360ae87fd011214740af82f7019a0b4c167859f10ce046e2c8864e819b05843b980c10246124c32b803301f2045c0b1874b02a6057c2978309024e14e42d8811b0b820334380885300a6262403c856d028a04e626b8638823705843b980c10246124c32b80f9022e058c3a5815d0ffa02240a9815f0412080c4298867023615c42c8814511b2167c26b863907ce13dc1dc41278cae1bdc30b88ef0dea15bc2e0820910a5030601980f9022e058c3a58161011214ac1828153111603044b286210a72160c47586d5050d0306044888b006603e408b81630e9605843b9815d0ffa1c6c0a9815f03ca167c32980c111d608443ea85c10a1a123438088e50c72173c47740c18e360a32019c0f9022e058c3a581610ee605743fe808902a6057c176826304de099c0908123114217dc2cf84f7006617442e9814511ca135c24680c10c72199437f805300aa1b5c429845b07da15c4475403382c21dcc137812304d6209c175852b060a0bfc29286d511d61904019814481f30bfc29285bb01f2190447740f982c61d2c07c885300a608240b0877302ba1ff404484d70272048c249826f024e02f4376813705c5049e09c81230b7a23942df88a102c21dcc137812702c61d2c07c885300a608242dd8117011214ac18282ff0a4a094c22b8165064a072446688890d4104e62dd81630e9603e44298209006623ac32a811702c21dcc044852b060a054c310888b0daa151c41388cd04d6222417841278b76058c3a580f910a6082401988eb0a560c1446c81270246188436a85470f9a209a093c1630e960f9c07c885300a608242dd811702c21dcc0ae87fd011214ac18282ff0a4a16fc2de849304de22844728127017a094c22b816506321b12093c4d70caa1bb409f86fa81f316ec08b81630e9605843b9815d0ffa0224295830505fe046c0a2865509ae0334175820d0422209c47586d50ae2048c46c85bf09260f9c02a88a102de094c05e81270df61a1c09c8ead01f1033608d814509ae058c3a5815d0ffa1474297803311d615c446c83e700aa033473a86c3015a0e5c03f8085010e0dbc43388dd0b260f6a066c1630e96046c0a2803311d615c446c8055022e05843b9830505fe1a2406686b7017a0934450403389ae195408b81630e9605843b9815d0ffa0224295830502a6057c01983ed02461884445853910421b9c3748e4308f617041578263104e048413f85f7119a167c24884f70da5046e08b81630e9605843b9856f0ae623ac46c805509aa046c3448127017a082c05f88a084170c1417f824c8237058c3a583ed042214742978e750d86390c10583970b5201fc1db836f0afe0f6c46e411781120b9c17482b102360ab408b82b510a62284477856f11d6058c3a583ed02c21dcc29580b11c6a11ec24684930dce239409185ab0a72112a2cdc63907ce0ee22c1c21107da20622b3c15f02c61cbc3de8089041208443cd856f05a1123e2b68872886f0fb43ce882087af0f9c02a86cf0d820e5a1b8c15d01120c741ea8107099a21ec2dd85cf0ba21fe43f4848d0182099c1b843d581120c7443d85bb02ba057c38781e50b3e21cc2e785d10f721e94263848d04ce030c1b8c4b3086e1b2c21c8a90863b02240ae815f0212042c38681e50c52167a11ec15d02be022438881e50b3e1e2c16587690b76054c1448877052a173c2e887cf0f56099c0618e511c8208f2168c15d02be1f440828810851b099414642af84d602c408d85c0851b14ac182861f02c605842a482878a8e0102132c52f061216cc30c830d0b61079628e82f70c9e19340a3c55902e5048e044812311d90516044815d02be0dc2092c1050f55048e0ae815f10250486044815d02be22dc3f681070f5903b60e1816c81af0db401d40d585ee0c141304089811228742ae80d503c603b206ac089143a157406b851d05ee0354326870512e2058c2978161024207dc33e81a9036e06f42cd83d7145600042b78571091e228c1ca8679144904864cb8089143a)) (q (ReplayFast.packedGroup 6 0x14c25a83d680a700cc0448085020e05740af80570e2607942cf84ed02c61ccc266808710f609bc24986570fea029c2b8856508a60ac40298167017e1fa428885370b9a1fe2053c15d02c61ccc0a987ff110603da042c15d02be022402b870f03ca167c019878709de058c39585bb010e21ec13784930cae054c04280a70f7e02ac17482090f3215c42b787b50b361462055c15f02a621ec0b1872b02ba1e1c27780a70f7e02b41f3848f0f69029e10883ed015902160ae815f0f0e022402b870f03ca167c169803302c61cac43d80870cae054c26584c9098e03e428c87b50f721efc2b985d504221e643d282ab01ce029a02bc08900660214055810702be13243da84c70f72058c39580570f7e021c43d808102c6057c39583ed042209bc249852b0a4a02bc338847b1d5a1b9c5488821017a14ec22b83250f6502160b1815f0066022405581070e56015c3df83ed042213bc043887b04de124c32b81530159015e0b1815f0066022405581070e5613bc043887b04de124c32b851d02ba054c17b80f9010a1e5406085130dae231421c86ff01621e6410480570f6a15b428c82a50c461acc2cf82cf0c9e16443d040b181f2057c43d826f09260c1417f856f0a321b6c3d2816f04a602f4548405782c6057c395820900ae02c2060c033011202ac083815f010a1e540b1872b02ba0f8c1f587b70f66152c06080e8810b0224019810701f2058c0af872b09de021c43d826f0926195c28e815d02a60bdc06683e707c61ed43db856d0a32188c04240f982be132c26485190ada1ed2066c20d015b02b428988c5015d02ae0ae81630e6614bc18480cd1106080c3f280f9015616442d840cd806605740af8089019a03a207cc089006605740af80e98b3e0bfc292864110e50336019815d02be1e1c26681630e66021c044887b04de124c32b8153019a03a429c80ab086e1ffa055c51d05ee02aa074c15d02be1e1c0b1873302a614bc18480f90ffe16c43fb80e881f3054c07bc3ed01d3221c28940cd811212b401940c18a5e0c242c785b0815716b4327408780660224295830502c605740a9815f02c2021c08384cd02121ccc3b388010182033413f86210daa1fcc29c80ab0ffe220c248865910421b9c44486d704c613b44428120819b00cc0448087020e057408488010e26057c06640c180660224043810702ba0424400871302be1f7406080cd83ca0dc4439859e8183022401980870212057408381630e66083440087130a560c140af861d0c4202ac06080b100a6015422987f50ae615ac29b85190be2079a060c15d02c61ccc182852b0c4202ac29c81610ece083413585250ce211ec75686b90dce03f42d587f90ffe151c3f98491069e1b7c54840ab87da0fac3ff85470fe5021e01980890a560c140b1815f01560f543108087018221ec39580e9019a0fb41f587bf0a8e1eca066c16302be1cac3ca820d019a02ba074c16302be1cac3ca820d04d605743c383050a56188429c815305fe04d409d80e90f7e196441085830dce1ba474d869b01ee063c05e8165046e094c3d240e982c6058414340cd82c6057c3958795041a0c1429586210a72058423d86e70b560a1c3df40c1860a14ac01983d50c4214e4044816302ba057c0b0810b0f020304143878c818305740b0815f011200cc085876102c61c9c106826b10421ba434d818c810f022401980ab060a14ac1ea86210a72021c13f80c102c605740af872b0f0e1efc10883ed10421b9c23d8081015d0306182852b00660f5431085390112058c0ae815f02c2042c39387610f1a1e2410883ed10421244373847b0d7a02bc012834c815705740af888102161e3a043c0330a560c140af80870f820f5436a408780660224295830502ba057c085878f063a1b52019c0890a560c140b1815f00661c443de872f010e0834108879705a202ac09186d50a92099430f40ab8066021c0af81630e5e08343cb82030f460bac0ae878b02c21d9424980ab01f603a40bf87ae815700cc0438567028a057c0b1872f04121e6c04487bd04220b442b887c709a60f9c177815d0f16054c75686d109ea02ac3e540ad826a04f474080fa814f124c1378eae810f057c0b180330e5e05743c58081010e02b40af80330f7a02240ae878b059605843b281630e5e1c440a982ff0a4a0a2432081e50b3e194c11e80a6810f021c06040a7824609bc3578e75015d021e0a2815d02be00cc3c581630e5e1ef438880890a3a0bdc14b86250c6a02ac2cf87cb0c9e1934043855902e626cc53c81f9014d03060af80330f7a05141548655015a05743c582cb02c21d940b1872f0112054c312859f01561f2c04384f510f2172c3d785f7024502ae28e82f702ba057c044814500661ef4312859f0c9a193c2bf8711015616543e985f10a6d02b60af80330f7a05740b1872f01120f9c1f683e308b60b443e5856d028a02ae044851d02ba057c17b8625010b167c2c7864e8067022401980ab015a0a3c04240ad82c605740448033020a1cd40af86590caa0b4440a856d0ade202403c805512b902ae0b1815d011200cc08287350a3a0bdc10182110fce0b4408d816302ba022401981050e6a0844168815f0412114c2b781e7028902160ae8089006604143b4815f05fe14940428489091a124c407880d024617d42cf88770b9e1902042c15d0112) (ReplayFast.packedGroup 6 0x1ae235ec42b0ef11ae642e8ccb0966100a35bc0bb0ab61adc2ae82ad19291ade15686b70aba324c1838c9a8d6f02f42dd855d192627c42588899052a1a9e31783950d4e043a35ac0030426318a357c4af1c3d1aae2ae8c650d530a4c155456d8ada328a352c02319191a862d58c948b3710b4203859b06451a7e00387d684d705b4135822687af000c1eb43c9879224d44bb469b89660b22342c00703f21a12348cca9058616cc656868989661a1e14b86be8d0b008c5d3468389660a5c33fc97701e2044233ec42b024519ce0118b8a8ce333fc05c8c0e8cdf34fc05c8c208cd70f2472e466799aa02e460642eb800e0baa06ac0070ac20354300466582c2057c32bc0df137d195609b811d0ca70ebc3f1464d8a9a192e0118b928c6f001c64d81f900462ed231ac0230c49189e0118bb68a2f145c301462588562e42311c429084e1aca309c023190d16f625985bc8b37129c2cd4609804631e2303c003107508060018007039e24dc17b83090182135c10045f985ee0bfc2fbc29d0065084e32d82128beb008c5bf456183ee158408e45ef8b6617ba2f8c00709ae32622f7c6190bb5135e1e3855f05d70bac72e42e78006135c4fe81ce84271a8c38f819500be06140bd821305b20b9a2f4c9c518c9175620b8536839f24dc0cb81ce85bb181c30182dd1cb90dee00385610c0207dc12a837a8a9b001c1cbc0f7072d09f62ee85d704fa15322e9cc830ba3008c5cf413f8abe04fa2e7c0231749172e31985ca8b9b096c4e245cb845617722e0c4b50b7b0a5435f45ab80462eba2d4ccbd017230022cfc2351ae916760f484ce8b370e3c05345998e5202043c2459399a202e4604412980aa1ea207fc003000e02cc3ab80ff0b2607640f7807302520a8a2cbc433186916561c782ec8b2702cc0038dfd01420f440a64591872a0bb22c7c2910aad16160fb87e08b070b943e4824887870f441e182f288ef11dc1e88e5c8ae7008c5c845038a06028a1e7c3cf1cb90a3e0f6828e81ff000c0ce80fe8ae3058417f815f060a092c06f428f83e60a3a2b7c00703f115b60118bbc8acf008c5e1446f80462e0a1e9c02317890e061a183d303fe1b2442683810bd10b2e23782ca8acb008c5c641f9818207e22a2c3c901821baa264c42d12661322091c007024514ee0118b9c8a6318cc2ef451980462e3a28bc60705bb0b7434c451386f21b8a288c25b0b91143e1ad846f068107e639883c903f11436284814c8a1702e460844f1855a354a277c92b035d13b664a80b917f5135e66780b9180d134e05e80ba899b0ebc05444cb868e13262168320898f129c20d44c597ee02e463744c3980602e466244ad982e02e469744a397f202e4641430788560c1a24fcc1b017234e2249c02718d912460138c92891f009c63d448d95fa02e457444898a0e0532161c42b195507c621581f0825704ac15d82c30375120e0138c78887310b421c40d9846203641f5447b846608c461c445b84aa1802229c02516cd112e0138c64824304843ed4439885630e221bc027194910c60138c6e87eb008c65943ed804e323a1f5c23102d50f9e0138c8c87c718342a243d7816600e21eac19510990bd617a838a87770a440d6439984ba061a1cbc1f50cd613aa1b8c1f508c90d3e2a0803a869b009c64a4339804e327a177c2ef00710c7616f814c85eb0e3c74442f1804e2dba177c103094600f2176c871063d0bae1c6838909f21d0a174c15f02c601ca173c7c90545044e089810e85cb0af415b81b2849f02e4127407b8ede01ea171c4b105a30ddc19c8408859f2f642158bd483370bd4181819b0ccd0a9e0c388a5030504960d0818482170b5415341098c1e0272083c10702161e1408487ea8217042c09241078f4a228408387e885970d741a042b183c6213c0b542af972a2dfc156c2910557210411442a9871a20dc2fc42a785ae061a0fec59d0b3207f432642a58a2a145c22b428f854609740ce8184851b009c5b64289831205aa143c89f0fd203ac3b6427f87661aea06ec16102be0372133c26716c608c45e2426f88d60d6c1a041df83ee0ae20ecc1df03b20a8a135c1bf050606ca133c23304762d5a132c2330479098e0138b7484a7009c5bd42478522089a11ec16b01b3062406c4237916205aa10dc1a1007d08462358340841b1364270838a84170f1c72e420981722d3a101c1e308c9079e52981e683f31b8c1c641eb86be0d020f3c9570641079605c80c48393095411141c7804e2dca0d4c28303c606f20c7c2911c11063612a86430c1505be230897682cf12fc01941538466051614a8226827f0f1c09bc33f1cba0e2411c838c824f009c5b44123880e048619184a7071e0e2a035c19500d500c632d8030823b086c0c340878b6a021a08dc39f104504660f98182822f19cc0c340cb893e032a082c55b10b103f62ac853081f709d408140f98cfe1b2207bc0490c2503a60248608819b07dc33e40a78ac6029a060c04b0d0502c624c8596815f0a042c240ad8ac606a2055c3150a1d029e026838a811316b42a840878882107c042c0031c9d015e26285150985014e26e8640806705740af80890066014c02b859f02ba057c084810b0e1a0bfc292879103ca190202bc0330c52014e019815d02be022402b8085020e1c4c0f2859f09da058c39984cd010e21ec249865702a6))))) (q (q (q (ReplayFast.packedGroup 6 0x135c0de42cf8d7a1574259812300160b3c6e58ca1059205cc6e642cf8ef2048c167855d0016001c0b9839709dd0b3e14a812307fe0b3c069c0d30451143e5dd8023194113be25984ef197e16f466144ef8592008c5ed44d785aa0a72269c18910b511765cd802318fd0b3e16780231981100e14a82971b110fa62ae80070a1e07442774337866e10121e9c02516d50ee60138ca2860f009c69642e587661ce2147c45f12ed048e1ff812283531914315413b8aba169a091c13b0aba048c04c828f05ca06a418385450966008c1648bc6860f008c2a68bbc83530b94147813b0aba048c04c8007195a27d465186eb027e0ebc65484b30c2206a435f42e590ba0a3e09d8099051e319c686854508dd0a3e091809905ca319a091c123027602641f489f5051e328a091c099001604ec2ae8173024615341dc830707a50fa62ae854d00462ef44d0828e824704ec04c8122877332ac25784028247002c2ae81731a2a10ac36281231a1904ee09d809907721a9c6c5855b0d090ee609d8683077101ee1f283a503ba01ec3c143b98d4e04ec04c8d0d0ab615bc23742eb8b66186416e42e58be2345a09dc09902760b946468ca30ab6002c29b8c670d22048a172c09910ba319a09dc09918ce0fa442e8ca281ab16b42a9409989a6026205dc3a50af50266172813b01aa157409e854d013202ec0118be885cb026409d80d50aba1534339413b81aa02ec04c813b055a36d409ec25b157104ee04c8671013202ec33785cd01ab026409d855d0176199c06a8593027a130c2628007052a1afc32a84a70bf104f62e084c48277026427686370133135c09d82eb05ca157434d800b0a6e02ec2dc802309660a542a680d5000e26e44dd89b717e604740f1885d17c604dc1d783bd078a04f45f78407047a10a421389770c5e162c22e80990b4a0ee2172c0bb01aa0b9412d84630aba15342e485188b4f075429ec3a50af10b9605d855d0c9904f62ae800705ca04f40c286c305e609dc3e4820d0c76177a1adc5a50b4e192432386b2827b001c2ae8137078a0ef409e42eb8d6e02ec175869b0aba15342e742eb8aba15342fa413b899204ea09ec2e50c360d6c2aa413b89ae04ec05d86b70a7a16f405d86b70a7a002c2ae85370b7203540038a01023a07b40f985ab05d60ef41e28ab904aa06141728219033a19d4151413b817617441328ce10d6e14f42ae854d16fa03540038cdf141a282c507811d052a12cc0f1867b199a0bac1d783bd078a2ae412a818505ca336c203823d0852109c088858b045a08bc09d813d0b4a169c35942e5800e157408e81f303da067c36182a30c361d6c172863d0bbd174605d86b70a7a322c06a85bd190d14f60038c7718c6157406a8c730d3e08ac3538c6d02461954212866489af14f426b80bb055a1a6c42e8daf0ab615bc31344d78a7a02ec26b85d11a06341c12d84630b91174631285d10ade173432546258ab617462e686a71a6d135e05d84d70c4a174226bc00709ad18961c085f100462e222f8c4631be917461c0864a8a7b14f42e880bb0c4a0ab42de85f08c4b0ab464e45d187d2001c6328c730ab607e45b3857183d201b21f4c007078e20b425383e88a7b14f42b845ab90ba33222b8c6a718d913be17b82ff053a06ea135c23104d508062ae81728177134c05d40ff895e1f6a05dc62501fe19f410080bb0ab615bc005817306321adc16584ef051e16aa277c52508a215c2147c2cb0dd60f141de8007051d03fe27782950d6e03fc2ae854d0c4a08042e880230aba153400581731c122f9a07fc6250cfa36a453882010176008c5d780ff0b222c7a287c55d0a1d19f615684ef8c4a002c27786710aba05cc5178d3d0a1e1b2c67644ef8c4a0a4c35b8ced09de20f2147c1170d860bec1474635846609aa312c2010c4a03be2598295045203bc088462584021b0405d8625001614dc2d9856f0c6a048a312c00b0a6e16cc011867d17121894362467d8d9a10ac43183af0f2628ac33e46cd801614dc2d98a430cfb153433e46cb84661a7a362c4af1c4e218a360c2010176156c2ae805704a200cc33e46b98342251a35ac35f03d606842aa81850c3202c233ec67d0d4e33f233ec0030d4e084c67589c5004609545c4818501fe06244eb8b0e87c708ac1f185da8b0f10ac0f342e78b0e18c2100c20105ce002c33e817304ca334a355c2930aad19f62ae8c950526155c31bc2ad09890b9e33e80bb017a002c35585370b66080414a815305ce0bac1de83c5055a1ad431b44698d9a11a235aca05000e08a412a81850596067436142e7852a0b9a33ec00b0d5614dc2d986b50cfa31d235acc6d0d5e31d2355c6ab0ab6157429ec4b3055a14f464946a7895e14f642a8df48a1f000c00381d10ddd0b9e2598e1f1996281c3538898840314f435a80bb017a08041738c828403001c35c855b05d60ef41e286c10a1e146c10086c302cf0bdc29282ff053a059a361c55b05e604741d181ed03e6029c15184dd03a615ea100c201055a31e2360c0030426321235cc00b00ae1ae429b85b30d8617e400186c08d87331c1838cd88d73000c35c855d04a200cc360c1cf10ba320235cc85d198d14f629e8c830d6f000c109453d8d6a1adc35c82eb0a72002c29b85b3000e0ab4091842b1912326c14a84b30c5e074429e86330aed1ae600585370b66) (q (ReplayFast.packedGroup 6 0x280401281d513f214340178185028e09820d5c129132606ac0f489ef036a075614c834f13ed06ae094899301ba27ec18a80bf140a14ac28e802502e627e4506809b0b6a184423e8834825304a44b780dd13f6058c0ae804b01d227bc05081e30cba070c0d541b581ba27ec094896f060a0bfc0098015002227a44fb89bf13ea092411889e502be0bfc17b81150f4e016c14e81b2825303744fd816302be01a402389f701bf003c22640dd86ea12d44f240bf8ad602fc2dd830505fe092a05fc56b036a16ec295815f0a4a05844f480dd03aa25bc06f84b1036a16ec295815f0a4a26fc22b823b025202fa0eac1b501be07541c789f70b76058c0af8665008e01e44df8325037e398c4f441d5871e27dc0b1815f13f60e544b780790f06019e0ea806681bf12c40da832313ed037606f84510172004406e44b1836a27dc0af8161084a10cc32b4325803211320dac16302be0a644c981b512de006c0218e7c836b0a644c981b5137e0c9401984a713ca12c470c4325836a0c944df46678532264a258c0f713ea27bc14889e4864b27d411a87fa853305840b185a5004a27e205fc16302be058439f872d017e1c920dac15f05fe0bdc0b0801f01be03742128443000e27944fe866702fa101c25384b1006627ec14c81b50716058c0b083250075199e00f89f513d208cc0b5816302c2062401c46658a56057c292816101be005c22880b901b9166608a85988cc707440bc444d82c6057c174844d00e919560e186f88c97092c06e4641873e0cb2194c3290841059e28e81668c730edc0f486108ad7059432e45418cb6019a25dc51d05fe149417b829b097600ca20cc16302be001c40f436d800a14da033c06706120bfc0f0816302be0db40df830905fe078400080430832058c0b0885f007110664cd802313d10db6007807480df147429284c10c71019e02d830905fe07841d48a9b00ce01bc2b5852b02c614bc0b0803b007206843bd836d001a026c20c8a9f10ba289202dc38f00b6000c1a7405b8c8207443258315009a003400885411386003c17b82ff06120c144ba81bf071e016c50a4541871e06fc0b1816110be1504020464d934e008c4fc464b8c820c64041c52f0a4a020a320c44d0c8119260b181610075190618482ff0cb6078231cc03305fe0bdc14d444d80de0e3c1a7441985fe0bdc20c829900650d3e0b18161069d1126224844d05e518de27f847c8c57129c02e46278942245a312c015066116c631081470b61185e14b829319c90b5616a8d25096637aa16ac4af096a349a0dec19903de060a0adc41b0b6e09820acc7190c2d055e16c82d5037900a60ac815702b605543b080290e4d186e5c584b517b917d62fa85f9896612d46f045f59a3a12bc68d45d18ba233b42578cea8ba312d42598d7887bb21b41ee45cf809a158c0e642a9841a0aa21bcc4db06f213022e5c04d0ac606e2274c4db098112260508489014906f62ae81bc825f13a409745ad8b6a1082271c5790aea0b1427186408b5716d4220841e8553125415445a789b2125427c82f28b2f176c2eb82c1049108e67278331047210822a7ce4f065a1254356435986b224ec2a743038856165a035c30300d50e5e02483968237156c08d45a5802a19e22b7c5b5120108fe18a823e8a9b0c4c6fb450d878e0cfa1ccc04b03fe0f3428680a8872f07d407b8399072d14c61af855489331df40f5835f034213fc2aa849908f914665d2826517e904760fa80f70092157408e446384aa3842098c045026110161898e70872f216c0fa81530cc507e62ad81f886f70c5474b433b80920e5a0fcc04b03f10c6e1d9840506760c6c1b9407b8006001c03d40f981ee03e20e5c6a30cb6065402f81cb06f50f7e216833682a7097c0fd8186824715742ad8d9e81eb03d40a981230d52319a07ac15301ea048c2ae8c6486f7046415140f581ea054c1bd802718ca0fa4631437b86f6054c0918c6686f703d40a9812318ca118c1bd81df18e50dee34f822b06f631dc22f85c90c8a013c20282210c5a1834212853086f7002c0b94123804e03d6091815301ea1adc67440f58246054c1bd83df1a1631ac2ad8d251bea03d44e243df8246342c63583df0b9a34b21bdc12302a633ec6358d0b06f60fa467444638d9631d21bdc12302a633ec0a981230aba0f7c696825b08c617241bd8d2887bf048c005817304ca34aa161c4a707c9054e0a983df02de12cc005840712ee0b0c22f8cad02e60b8c26bc55b19450f7e15684d70ade054c14a84b307be14642a68c9c89af12cc70f84d702a515be01381528a3312cc14a83df080e08a421284ef004a09542d984eb16f9135e14a816f193608a4012825509d62dea201c68f0dfa18e2167c55b02e5054e0a9812309ad054e20182cf02a60ab428c41538966048c0018153080e10ac1098d748a3312cc091800b19220b240a38da68807048c20184d7859e36243418ca088070b3c28c812308061af425981230006135c2b785a50d0620ec63f45a59b4e15362d9854d080d15be6ba883b1b49146616781230a32154e1568c908a33048c16784030966135c28c86831b4d14661678123080612cc0a985b30a32101a0a9c15302460ab46d2454d884a13be27782268a33109411e84ef8b9618ba26bc6bf059232fa22dc45b04510b3e16781df8aba001c30081df03ee) (ReplayFast.packedGroup 6 0xc3222bc007000200ca228c451181632dc2168cd288a311446028433196508d66448c7b046a2fe2228c42f08562ffa226c4bf070911265e084478046329a21cc231047632aa140c4a50502187a125c2330b8908e612582391b6510666208c43085630f220acc2918b608cc6204411895e18c21fcc63d0bae1e7c2ef43f7888216b208bc3bd11b500ee01d804b022e0efc2c443998abe0e621eec5330bb50f3e1a08637067d016e22085b50656016c72741d983b20cfa1e1c9ed14be03bc50d43c188c606121d6c4f909810e1e013845286cf008c647403d834200f204fc4fd06ce12fc02b804b013e136c1c4436789fa25a21b2c00306c311d415bc423083e086e72e884b09f613643ad808283ab13ec1f7808281cb128430e40b789fe0752030c01500b307ac45e80cf0efa125427084ff0436020a01ec18306220d9c00a88bd01ca016401e83f9001a024c03080b68277119409d86050ced08562db8421083e12dc236808283730edc328417d8a6a06ec0dc817d0dca085415b434f873e32ca037c2a9073e01ba05bc217016d0ca627d83da864b16d44814323843a2c1a187c43d06560c3c28f8515067a240c2db8480861f23f420e4309870e000419842b58b6a111440e4139856a04e2182c21f0a961b82181c547065d0bfe1498d9685ef0c942eb42d787ee020a15bc2b705ae01a2179c227080e170c31742e9878209bc0418471079d0aa62c4810501421902151c631035e190c0f1812c853712841f880828533332c6408233194509d66568c8b04663382134c027193909361d4833084970c0c6cc842f185d08e621c8d9a82b309a436d85bf02b1087614b8293161106660cc819d00d1086e1f783610659076627f832d07de0752019c5b5088200ca0ebc2931a1d00ce20f803304710756019854e839f00cc22441cd80660aa20d1c0330b9d059e01985a682c700cc1ee41618066073a0afc0330ac104c6019813082bb00cc2894137806604da0a0c033078504fe019813e825300cc0ec41178066111a07bc0330399039e01981d681bf00cc1b240d780661baa065c033022d030e0198140814300cc187408380660bca034c0330545019e019839f06620cac000835506a60d4408d813f020a0bcc26e85750af608743704059824a086c13a80ca8077012c08d40338a3a0bfc29282f70076020c02c803302be058c034898100ce057401189a701d2196c0258a69149e02840e1884481830e7c2c48001065902fe00a837a8107058401981630b4901e61cf89ac80b7000c194405580061044198403b898217da019c079068a192403c834500ce058c0b08041002600440c48023007600cc060899113360fac4d0403381060154019805b0a56058c2978161017e004c06b408380b2293c02c8083007600cc1d280c303120c1417b873b04c20492061c9810186275c53440c382c60574074864c817f004c0d140838076156c18a85370b6e059a01dc5250a5e00cc1d68163001e058401d834500f30154031803280ab00cc041897d0646268c021805500f2003c17440838a4a14bc019805100aa0eb203cc0830a8101be025870680b3009c033405580ce0d3c03380c1089900ce02a806702c60574019802301d2268a019c05500ce058c0ae8033004603a44d0403385ee0bfc14e80550a3a149401984c102ce01642da80aa80b30bdc17f829d00aa147429280330982016402680f701be0a6202cc06702c6057402c802301d226ca02cc06705ee0bfc14e851d0a4a00cc260816700b203dc011899680b3019c18b802300b201bc05c804d1ce101be0b1815d01d2264202cc52b060a057c17f8525017a045411a8433049a115c3d440558a560c140af82ff0a4a0c2417b829b025202fc02a824d08ae01bc03c8059143a272453c829501cd01660af81610526016452189df022a1ee43b180c30f490166149805908a22702073c11508661ee203cc15f154e299451289cf046a0a4c08a87a480df02fc0b1815f00de25f4532824b144901be03781290a56149402a845705fe0c1412680bf05ee0a6c03c81d50096037c073898880f3058c0af89c112da271c03c83bb837e1be20eac06f03aa0a62073c47d12f1015602a812901cd06d60e183ba81cf0c1417f865b0022192a02cc0670066129c0b086f9021e044407380590ee102fe03381b500dd015609482ff05ee0a6c0198305000610640b380b9082a104412684b1017e2a3c530897b1442272c219829700aa235a05fc06702ba058405f829309760a1c4ef89c104661be441c89c2817f02fc4bc44bb8066129c033815d02c20a4c1438235148638644c444b185fe0c140b380b9049a0bdc14d8033082a019c0ae816114fe2a9c53289cf052608d4143447d852611462198235113904a60948166889b009c54a434f8046268a192c5330af50c8e01180668533019c0118966849701e40df83ba83ab011c06f41b5804626840608027150504a603780dd8ab61b1a02ac16302be1d1c02a87b8817f019c182815d02be0bfc18482f702c2272450e8295022a1d8c3c380eb0f75019e03380bf0ccd019e09489fb01ba0e3c0b1815f13ee0e544b7807903ba019a05fc12901ee02fc50280dd071e12ec0d5c4410c4904a62ad83150a6e02fc50285b502cd037609480dd0ab627ea094c0dd13f60c5405f8a05060a0bdc09489930356))) (q (q (ReplayFast.packedGroup 6 0x2740f882c11a6a10ac16c8d250d26068469842c1858234942d981f103120d7c698834707470c8421283e302d50d7e0d081f0858316cc0f88189013a03d41898201061a33f46998d0d0526275c58783eb182e081400b854d171107c604e8c6d058234d416c81f11a490b662c3809c85830844189820107b903560d0835f01a9040667582d9020234cc2ac82c11a6205a40df83a31a4a3a241a3838f0a86168c2bc43a387022e240118c6c858306841d1410182d608ac68683eb182e08440088d37013a03d41ff83f9058210940708101006e0f3a1fcc183030a078c12a861110a217221f9c0d50c4e022216ccd3703120b64699889507bb060c67e81e3035e0a4c68643a3909a2e2406a835f004a349216cc64505b234c4136c189030606140f1825504d90b6604e812504aa172422c845f03d63492160c1e70139092616082490bdd027604e8211892634920bbc5b504fa0fcc210409d813a346c487809d1a3605dc6988d2f08b211d415e8c6d1a6e34d40848d0c83ab0c0c2b7821103aa397215ec47508e211ac22082fd057a020a04ec4f71a1a33ac697809d06820d1416c8d3518da238469b83f906c10b6615a80d9182d0276675845908ea31b469b83fb19d631b404e80c8832f0e8c19f41779a1a0f746758d2f062e065c4a9893702c2095416c801d06ca098460b827104ee05dc2a885810b6a224c69a43dd9a5e07ac23a8d3718da11641ee85b507f7238469a43dd8136027612d8225013a08ac11882330c1a305c69a844507b90fe632f84ac85630ac430843f389ba13021b0c5b706c10fbe18a82ce878f2dfc0118c62877f009c62443a7876619421d1c46b02810e6e69684b31bdd0e161188233181e111468242a1852a2e0211dc297054208ec68a41638b6e10840e68162826b141409a42c78bea076416a412f858e04ba10ac5b7042a12e421040c187e60fec06040c3888215bc061832a80a7156c03c810500a615e2187c55b09c50c261df854680a70b1402940a7896e0c3c18440a18d3a0284053437f803e110c727435189b6138420e434f8876085a19ecc15052a30fa192c3251b120a5467d4325852e0a4c6854303888216d420d429b8b6e0a6c28b42fd8b6a09f427384dd06490b5e00d8441120a0bf416b8e4e85fb10f41d342bd86a20cac1f788da8417044c07141fd86aa016a0d8c20f0ab6153c0d88388839f1a7405381b1877a085a0b3c083087e18ec2eb41178ab6019c1cf811702ce04141c28001067a19020c8c5b50619040e2db80de807f040c01f83c7039e082c22c81b112ee04fe6348023170904d62fe86f2820700fc10584590206102208dc57318e9040e1e3855f094e0e141c783c70d2d00fe1e3803f067e157c1c28345071e0c7c09a40478046329201fc4f703fa04fc023820b09f212fc26e837f009a157c01f85750af616bc0f0403f827e07f410584f9097e13741bf855f0af6157c18a8537027e07f410584f9097e137c08d819109b20af407181bf05f60bf402383c7067e125c2af81cf0b7217ec08185a1007e06240b485d285fb04fc0fe820b09f212fc26e84d90a420f1c19f849706fe0134023855f062a15d42bd85af03c20bf41fc413583fa04d210bc4b9060504d609a83c70abe085c1c2820b09f2113426c80671965085e1a78135839e07f409a839f09fd04d60fe83c70abe073c34e8385094e082c27c844d09b2019c68e8bcb1b3204d414b811083fb0f1c2af833f0416125c23a8471041e0e1425b81fd0105083e1d1839b010507f61fd81fc8327064c14b82931a11064e71e8cf88323001c09f411b800204fa072c191032601a201dc04b073e046c08283310fe200ec22a40b1816209dc0728340841b083424d8082812309540484093804e2bda01fc001007e00e40498217041d140628087031cb9159e21583368a47003c1a540c781fa031c2ac852286970c541a540759c0a01d22b0c60f0bd5033e1d080ce8a9f20dc1c583a30105151e1e5808286a7009c631421186a608422a0c0231979141e0118ca8829717fc0a585071cb914be2b38ca88a57008c6514525896612d46e7451f8046324228ec023196914561568d988a2702e468e450d891202cc3ab450381660c8a18ec035063913fe0118bca8647001c72e850306390c0e25b80828123183c0488614843b0874191829516350bf617d82fd0606151c2d841d9802a243c1ab81d8885f16ec217417d801205f2018c3d5006112c616984b080330c5400c432588820c92109c015042513ee005853680cf156c03344f78026084a1b2c5b706c9075626d81d487870f0c53742c18c3216cc2eb82c10bdd00861d481dd00421e0a10cc2190305102e1f4800c8043102c010833113321d642be857b0ab20c1225dc3111c3902a600381ff01510de627d8378896313dc0a444a581de3022217c419085e10cc6df406588d2372c0328d5a89430c1c63b443988722ff2234c469046208cc62744698b3e309212fc4690d61097612f825d00d10fc6007854c82370e7c320849b066101c61cf8589023601c205bc003016e0d0214dc475078a0a6c1a041cf809604fa0b1c5b7084501c6490807107e2073a03dc545009a156c08b810502361624033858509b2058a00cc047003201ec0064489808602cc24444958626026400644818c52163218ec0a3063a029223ec3170b6e) (ReplayFast.packedGroup 6 0x8f411886a90ce1031e05c85b71a22342c67b8d1308ea031c1a082dd01b62e0c1a2860d015e2c2420983d682b302742db831706c233ec18683171a52084406381f081a3338c3548ce48193018c1d6806301a205640bb83fb019205fa0bbc17702ce0c9435c417f81b219c20bbcd0b02cf11d40f5415999c6339430b86b881a3018c068802718ca032463340d186c20c9435c8d0a812331a4684809119ce144c06c8c1281230d842184063813a018c0488d3f19da108463780d119fe03a608e867281a3347469c8c6f01b60bb4588838f00462e2c1c080d11a7502460318091094233d468b823d046608c46a58c210b6a111402e82b503b609f2063c1e9040a19ec1db8480818b03a4024885b00560032048c063013a02440628d0902ce031c4708c68818f0c5c1ee8d20818b02740318091018e05dc2ae8317013a03140ef80b90cda107419e833b0b6a096c0bf40c5813a03142ae833b036e04242da819708a605640e48d2a836f342c7448025072a2e0c1b88b08818b344451b8a330aba0c5c33685b51a8608cc1038893036e306c0fb81f5018a35045c681b9162505de0bb841d047a080c10ec231083d05de04e831702ee10741018e89004e00941ca83e2840731ac192890882ef34446808293121231c2063c063018e02740488177023a04242da819718ea05fc0e4c2330269065e470857282ff2d9c639820318e905de08e817f1a2614fc1da82ec82130c5c33640c780c602740488109018e02e40cb85b5082e05dc1a081c9068a345432f8c10832f0c5c18682c101b60bb41c781c91a26065c1ac41c98526072448482310989065e5848d1301a3191413686d90669031e04e80630122031c2da80d1070205dc0cb819f85260724484823318e9065e2378c6682ef319467b88e11a090346068819f043a271411040d18926340a063c09d062e018c04882b708b2031c18682c1033e0d642888442818f0adc22c809d070205dc06880c682ef11c40bb8425087e0c841a281968213344411d81c91a020474084423b846608c46a1849f18360ad4222847102ed08de02287b08123339c6778353062e069c671811d16fe112c6788191112a180467981890121069e67286171212318a09ac289112904262b28c70818f35046398d130212351a031c0630842018c06381019a32009c63440c780c6031c2508101062e027433685b50aba14e409a815908aa344c51d8a3f1a8e08cc1038223036e0a0c0fa8705171e092c58a41599a1634a4695823305620edc0b584d3170d040604e831703aa05640928255034e0644080830c834f271468941598a72191411b81e3030e060c12a81890b9217ac0b58169090e069c35f862d0952056211bc06d0c220ecc68540638932031c031823b1a96345c11981c91a0e04745c9802318ed072614981c9046d0b660d0853084770c4c2da866d1a0e345c064c2930d71018e0638063062602740b3811d0aba19b45c280c9026a34846848d1f040708cc1db82b082cf31a468481931211018e063831302ce04743368063026a2e3c0118c7280c7157410183f90b92062422c8169068206fc1a2854b00c615e2101c09d023a0c4c336817f0b6a095412d818508ca31d20bfcb83076e06e430882031611059e0638539013a059c11d82d9061627141898d13061a0ba4423810187e605fc08042e9837e070c174430b84aa061c42381e3037e070c03682e99a262c2429482e885b30354681423b89260bb41c9821d0442191414985c90bd6088c316848702b108862498d150b9219141fc84590bd6062472e830b02d20ebc31681a70c21034610e849305b2173410e8d150b920fe422c8189056e0344285421d8926036c1898255030a061c0c481e302d606bc10e822106b208ec02186808927341467b83f908cb08cc1444167813a0c4c0c8819b02ce340c0cfcc730b9a344a0b3c313032216d413782c1033e0d64221825b02ce07aa221c63916cd0d6631c8b82833f0bb41c785b504de067c12a81671cba0ebc0a08377087e131a0b3c45908e217b43068166833f06140c38237108e067c0fd822b037e01a431e85d90a9215f2160cc650582096c67b41db89ba076a0b3c5b506b2059a063c09d19ea110c674845519e233940638ce303ee1d72063c617018d11561d98611089b078c3ae4135826a1802225c3b70c2206e40f184651609110e22180d519e1110e67a81a107f10bf6203842505f90bae23a82ea887b0c4c100443b804e33ea1a9c35319d110c60138d1888570a0c1fbc70516190ed61ca8b08875b0c5c2db866c86ab2e1c0118c6a85fb381419842f985f222e4378405b8882016c043832b09f213a20fec355088207f4465837906550af61d987928567009c674428586220c3212cc4410b560fdc17e83ac83ab112c67d4151857a075207ec0fd0e06054212bc45f1be9092e1ca83b4840f08cc0b6816b040e095c12c869505660a1412585e30c5910862188d26867b1074112822904620cf420fc0270989107668583fb804e319a0dbc22302da0a0c0df81b687c72d9c6fc8af287bb16d43364385872a3a22063c06d035a078c0df80c686bf37ec58a42d9938a319a160ccf718ca340c112851104620e1422c8671083d08461ca84bd06e907c65c38df91619065e0cb8340826b07dc080c151026a03f204ec4f7042207646758d1b0202)) (q (ReplayFast.packedGroup 6 0x52c06c8208829708fc3548b6a820f02bc0a58c87029602bc08483ff020e001c05c84a318fa156c09b809b078a16dc2da81b11916322411a826f0866171c6424107829602bc0848361047e09446318295040a041c6ab414b815e04240a58155047e066e3548c98829702bc084814b02ab001c2ad8155026e0d041e2835d0361052e1b0823f0696094409f8c77052a32741148255108e070c581413f820e15c463241078c8a0a541148255030e078c4b9861105be0b840468804815f042401180af1732041c05c8b530ab6055404d83410b6a0d1432f8ba2820f0d8411f813f174902be011810903ca02e40a581fd08ea16dc16e882f033602ac04d80af0706094420d843f09ca093c1338287020e0a4c5c041fd8212008c0f280b903fa03645b241fd84b60364114829516a107961b0823f069604fc5738bb70373070c2b4415184aa271209fc25b0d520a841144109827e013c084413f809e04fc2b680b9009e0ffc0a880d90985054601180d916b504fe027856d001204fc1b0804f199a00240278cc9052a099406c86bf199618ac601413f86c2013c011813d17c5042629d8c8081ab2c9406d8d8a819b1aa45d6408f81b62eb2031c2ad1925018614b82a2809f0dbc027882f09ee018a027c061011e0354084804f02a22ee427b8bc70b6a0dbc5cb81671786191413683a3068a00240d3833e809f13dc0848bc7178a013c5e180cd174e0dbc00480d1896a1aec14b80d0809f183c322804f04da11644ab893e821313dc084813f03ca1aa45db413f83ca0dbc354813f16d5042628c836f021204fe4848295001104265b4826516f5035627b8108811f04fc27b8023011e076464f408f80460dbc176839515ee002425a86bb01aa023c29f84cf191904fe03081b909ee008c0fe815118fa03643548bff191e0174066813e83fb076465b826518f906e601184f7037207943548c7902ce036464c8bfb0c5619ea0f2c31307b906e60dc86a91936099463c41b9862603340dc8265190e0edc35d8c628373322466e80d90372302c0f28b0080c70ebc03141ef84ea08f20d3c3af0d75066e01f829a83230c640d340a181420cb2029c39f00a505f62ad854e82cf0c5c0c84155862e1752053c39d014d0016002817c823f055408f410982120184224819b08ea11640b38b7719ae336c0fe83b712b218420b3c02317de14445f5410980c2059c0cd84750402033608486010a0203320cdce5d02130ebc1b780638d760022030c06100c609bc08485b703dd035633d8ca880c7018c2db80d480c70dbc18b82030172066c23a882f10960c34175832900c60f6a0cdc317061a066a101c36101a907be2da81ef05b108065d88023192d07f666b85c919b507de25a868683e30c1410c41678d52059a0f7c61d122e265206ac0d50335076e5cb802318f5059e0d2836f0012076c2bf81e91782059c0cd41e9876e1aea0edc1db178203545e141db8046111c06a8ca88337066c092891d0eb9075e6fc8b228393000c17e41b793ae2c8a0d3c419085e10b46ec419f9b8e0fc4593419d9b120fc458d417f964a0fc46e24177963e0fc46d041579bf22bd20a6c4a71c05051e1888e24827f129c33d8cb482370c4c3d84101884a100410540f1802e0d2a038c04b00e200ea063c0150551018e23982a5083500260048063023a0e1c1aa405b90b613ac024827302ae0982004c0090d52018c20e403d88c237d2004c09d001200f402d81d519ee031c25780d9181e007c17e40c799fe05fc1b0405b98c6018c159403d801200f463b81d9060d00f6128809d007a0ffc02b805b018e11fc20e820308be0a4c25788e6818f00f400483ff002a0d5c1e7875b1c9d016e2f88c64807b031c0d38063083a067c063803d00c6107402d8c6f03ae242202dc009083a09642da844100b602e41498947033a0cbc2cb403d807a0022063c00919fe33dc632843b04b6338c063883f1a09032606c8c0e818f07f40a8406383b200260048063023a04fa031c0090202018c004809d01920ffc02b85f504a2064c09f8c6902a611dc0a680f10ff900260638009023a0e1a063c09d00c60ffc02b800901920e1c06386c904aa0fec01385e8818f094407a80c701d2340c68984af05261c6c732835f02e5031e07485671a8d002603180c907fe015c0bb809d018e047408d84af1a16051c69580090401051e1ba8e09072a10aa004cb87013a00240af8d2907b20edc38e411b813a0c4c100811b0d5e3452063c3ff00ae027406384af04a2342c192871b1cca2c347048d2b028e34a407a86f10cf610b45c38c15032f010c21a40f181e237d208dc265023505de03180c907fe027467480570ba20c4c0bb82010d5e33ca0bbcce50626338c30b817716fe19ec678814705e633ca0bbcce30c2e094450b8a1300fe054c23b8381029a193c67887fd11e21bc43ec8647084e10a434686b107220dd2064c0630192027425782d082b307bc47140e987660c6c19b840106ed0326031809d019234b468c84af01d20564694853f1cca2c320acc6bf050639941fb40e9895e34b467d83250d7e1e4c69480d1875e0a8a064c063018f1a9c04e40918aba0e5a031c063012233fc3548d0e812303a4637406380c6024403183ad00c6032404e80d1018e05641fd821d047905662db83170422009c01283e2818f02740ac847d018e) (ReplayFast.packedGroup 6 0xb94640418b98fa06c40f781e5031609fc6bc418b8622009400a818b03d507be0f2800883d70af45ce41e58362005411f41dd804e03d464141cf8a3609220e6cd691ada1a2467341b18362120a0dec4670a2106c6354848e833f0734211419d85760a7a0cdc12504ee06842aa417f87be309a0bbc025024d0306188815b1c49014e053839f0b12041402980c1042e0d3c1958363060a18140c140df8b6a037a0adc003000e01c41544101804a2e82061c28f19c5029e1cf844108ae029c061858881ab156c0258309041e0e2202cc00100b103161328be681170ab4004407781b62c92031c6b502b500be01780d480c309945e7402f83b2022c03b806100c636f407a80c5005e2ef2062c06100c614aa045c06100c6022c27b8d5c811701840318dbd1b1601dc07a804f0666036c0bf8bbd0a4a0a5c04584ce80c701dc03080ef00c60312058c42d0ef1018e05880770b0e01dc077806300c2040421e8cca8203018c08086010283095455c41018162013c04c806100ee050414a84b301b208f42038c57045610240088100828301dc07780610b7a3322058c06300ee0184058814100c209946f14141809e0ccc163843d1bca0b2465840c589ee3202058c4f71acd018e03b80ef00c2018a03bc061009e373c1568da9023a2f740118cc480c307640304073800e004c05981dd0f060cd403983ab057d018627b8060805f0c4c0c5885b09d6031401785e70681018642e804f016201dc6c6811d00c101de058804f1abe05040588061009e0ccc41e81bf0386067c5938007000602cc2ca8076828302c402781408163217403080b1023a013c04c82ad009e0ccc2c8817681630184027811d0a290186058819b10ba013c5df85250cf6375c2c88377164e0ebc29f80611b19066e058885d0336013c04c83130b221aa45708237175d066e25a808d852a0ddc046811082b7013c24c414190ba36fa058c85d009e0fd45e5404f816211d40f580b1009e20bc16581410b6e0d8405c847506820d0c0a981bd09ee07c40cc82fb0a2e1a64310860b0c7a10fc0ad85dd06f2210c2be419984ba06640c2416b896a0a5c70c415d835e0ddc0f184cc8163013c02d80b082af02e425d413f8bd616fc11141378ac2364a08ac21102ad02c60ec804f03f2013c1c080b1022a37446e080b11b22013c689829707fa06b41c78395037e0cd45944115809e0e04058819b009e0e040588115026e37c46a48de907821aec25a83af1cca397419f8b4d08e2010c18e4137809e0e0405885cd022b340c09e8db8816302c402781f901ab13dc00440b181aa02c408a82ad194607dc6564115992632342e08c9c8213191433040d583f2013a058c1d909ee013c05880b9021203541568dd31b8612d47328b2d0166069c19140d5809e02c405c8109120e04fc02780b101720424483829703ee06bc06a81e30a1904260848d571b2a036461d4109821204f46c584b506ea0ddc1ca83af0a062c6a058c04f062602c408a82ad1ba6370c25a8e651bf22cb208ac0b1009e045409b413f83ee357209bc3f103ee03546ae4115920e02c60278313016236746d784b51cca37e459040b18212013c19980b11b160674086c39507f902c602781bd04b6043429985b5022a049405882d8822b013c1f8857f0e42172422c8e5d0682212c1e8835d01060d442bc8575058a0782086c25b056e11642e44109832624246c340cd855a2daa045c08b0221013e27b804e81370364601404f83b2013a047c47b047902060268404809f013c040803f011e2ef401f852a811f020401f8009009e020401f808f052a116c066408f810200fc00482950046116c354803f009e324a040c09b00060d94040808f172e2f0c0278bbd178e0fe40dd8189174e275c2918ada811f02040118ca9011e008c040809b06ca32b463381bb0b3a3232047c0230102013c6514081811e02045bc809b06ca023c040800317422fcc12d8109138a2eca084cbf304b6013c5ef80d7077a0f1409b85b5107e2fc2040c08f0c26026c04780230212000c0008c73052a00442918c0915fe08c408a81b91932158c06580d70b0604ac086809701021ca2084c04f1991023e04d813f011e2da41b28ba512120a545bf408f827e026c047810902ba0d945be415d87f203640c48b4f02d6005c1198ad516f6036c2da80ab16d504260278b72811f023c09f809b02120d9406c826516ca2fd400b805d056a2b9c0ae846b01b6073c5db410984b61724112822908b208cc14a8003056e16d45c8408f827e026c027836517c6023c0d28108811f023c06c8adf002e2d6a09fc09b027e008c0d881e506ca322a0f2c571037631e20d8c023009e320209fc09b000606c40118365027e079406b83bd078a04dc2da81ee83cb15c464e413f827e06ee065865301ad04fe128813e8363008c04d8365009e3334027809b07f206240b581b106260f7414c41b19926036406d8c03002e2bea09bc2b708d6073c29680828213096c001800112120fe413285c90506062422c8169056e06fc29985b5037636b2057c2310289026e08480af03b614bc0d88007017207942ad813701360ebc2db85b5178e099c15841e58172001c011855b026e026c1d785b70b6a32b421c82b0836308fc1a5815515b6036c5d341558046052e646810781b62bda057c0af020e2da408380af0212)))) (q (q (ReplayFast.packedGroup 6 0x7e0748d5b19d20ab46a8400d83d600ac052800d01f2012425d8009031637046de82bd1b750036015801f014a003405f86c9001209540648ab902b30f9c6c440c9814a002442681890d92095470880c9036d02fe015801f014a003405f800902b236446c482bd1b15056614a84b302b20b8c33f8c9082b312446cf40bf80120a5c05f80c90d162c8a064c655012502fe4bb8779084a02fc17183fd071e06d44908b2e817f12cc14b811102b21a2c57d401780920322006c25100ae010c4148017001a064c2fa871a814b00441bd401f80560294017837b0cd6007c22c897719cd029601580bf014a054c0b886c907320954004817d024235420bec009025225dc23086a918f505c601580e919d2359400f837b02df35bc378842502a30cc4061c38f07f902fe07c804901d212ec6b240a5814a355c0618d50814b185c05280bf0d92002412a8129051e27146b14129938a356a05fc0e91ab602fc6b940a580560dec00f80a5039a35aa07fcd891ab6036c59140c99ce214d419d40bf8afe03a40f7409f886e371a048c0c918a100ae0158091013d02ee6e680271959027e02d802a80730ee46e2402b805600bc0fc802b807202fc01c802b0252027c05d8c30813f00ac01c809f0252178400482d5064a054407f8c3f13aa274c418810f02221aec1fe86f109aa13d41f0848504be056607989c481ff19540578b23105203fa0a8cc49015e371207fc0ff1b7504a66a881911ab603ee0a886c8813f00e404f80bf9ae2368462586ab1b8d027e01c809f005630c46a880bb9b1202bc004409f807200ac00480bb0d92095404f8e11187d02ee0158039013e31346288c3f189219141498410813f00ac01c809f0d5637146e684af0592328204fcd771ade21d46fa403980720d3401580390012015c492809f0d92213412a8189052e02ec05f8229188102fe25a8297017d027e04f8c5304fe316204fc29700ae027c25a80bf8caa02bc07d8b26807300ac004803902420b8c05f412182de31e201cc02b001204841718038824303a436482550217009c4e28c7a81f737e402180b3001e1c6c03a810b033903260138c0c81830b8c00440bf986603646c540bb98a60fac6e7409f98a603646e7408f8166003c17740398772009c04d402d8166003c01c402b80560c941bd80a5032200b461885571b1100b6015837b014a064418a802d00d3342c32a81d6805b00ac19282aa8057023c016802b018205dc18a82cf016a060a016c02b011e05dc0a981590a3601a401680fa811f05dc015808f017612cc3bc897708b2030411c85b3013e30b43ed8d86813f0a54114818d0c61023e047817700fe1aa4060809f09660a5c3bc86f90c62043c088862f004e10bc0e084b109a2100a04fcd111822132c684408f82ee00ac04f80bb09661de421281cf011e364c23c8c2c8177032467b409f8056054c28d815900d205dc05f83ef004e00b4228877901b62bca016c55b07ca19dc09480bb079618fc25f402b86f602940158191005a36846938def1bda191414b8631094e1be40e183e5167500b61bd80a5005a313469484b30182101c2168ddc805b00b467d8da709660b24648402d805a0e6c62880c1080e10b46ef402d809603042ad8689182a3464216812080570dec0528177005600b469d8db10df2070c2918b48805b00ac0bb802d1a7e36d437c81c30a462d2a016c02b069a0304016802b02ee156c02583151bf2027c14b86f90d7e070c2538b4705ea2cc204fc0db162100ae1bd80a502ee00b4060802b02e2027a015c0c102ee00b4015809f82fa0c5404f8df9030a0cdc216865515e1061632a8b36813f351469184cb184100ae2ad837b08be172412a8185030e00ac0f1840d013d05c60cd8171085a0a3c68f419b851e30720becc3b1b6e132c6ce40c180960302020c2c30d7d00b61bd83151bf205643ae81a1024a07ec020826105f6066c13b81e106d600b4025855b06da027c2dc83cb061205f4107820d09ba0bda07dc0fb0eba03640f18c19099e30d20c8c03b1ae5029602583cd03fe029207dcb2701b6363205ac0d9082a08f2020c52706d202d407d8040830737546df81910d25027e02580a3013e0e32052c0a50056060a0f8c55b071507be6bb890918fd077610c821f0e4100ee01d81dd02ee013c22e41dd82ee00ec0278d5b19d20ab46a88177009e062c6ad4033802a00ca0edc2e70d7500ee0ee803b005e07bc2a281da83df07746728d5f007635340f7859d172d07be1e4802e83bb07bc0f8803b005e07f402680d7077a02dc2e981dd004631f40588bf883fb00ec0f781f103b213c40fe80b1055a308a0fecb990b3a353a0f8c1eb007507be01d81eb078d02de1898357016e38920f5c1f9005d07760778b6883170a54069403b82ee30946b88ce9096600ec0c587db1ac9062e5cd859d1aa212cc08b867b1add045e00a804d055100ee6748d71184a00ec0588d64807733a46b884b3002a00ec17e8d6e8077005401d4105822e041410d806682ff12743014177836204740bb4101862e0f72074c0e902fe36140d881010aba06c20bfc0e91b0605fc12b8d7c82030e5c080417f81d206c40f2810081d3062c0ee8177004e320c0f5818b03620cec02485351ce203a40bf41eb836207962b1833a831721f447a818b124a009c0f28c628317056c013818a83cb) (q (ReplayFast.packedGroup 6 0x3401c803d0b6e156c27d403d807a005c07c800d007216dc07d80410922009c18b8115191d010600685b7050900f6013800d062e37e40bb803d00821aa4024811d191e32641d38af48093324c0248e71013501060a3800900920ab4649827f193100f601c800d0b6e054c025855b02c612dc25c80d50c9e149c236817f042900e602d803906de0034004803d009e01046ad80699b120c9432a8b230d7606bc1d781e31bf9010601c836f0082002401e809f00af09fc4a64041807200f4006804f062e01046ad8d891b9a075c4eb818900ae21346e44057809e07dc6854041808200e41b7803d001a015c0ff86c904aa00240688d951b1e1aec1d7812d02ce190c09b405782ee00e41b7803d001a0c5c0048df900ae09fc6c8405786de002404886551651010601e800d009e01046ad804f1b120c5c034404180ee00e41b7803d001212d47018d91089a133a01ec05b008200e41b7800d009e015c05c800900da01c46d3803d186101c6038809f83fe1b2415382db034e02a2038c27f00e101b602b803906de00240038291096a0444099815c80af01b4364825500720dbc02b40778d9207fc07e406d80720dbc006804f00da01dc6d38da300120c94084407780720034027806d06de010403b8009064a06bc25a81da80ef013c18b82930372155c03b406d807201041b7807f00da00240488db9096a1aec0a28295021e18c43178111076208cc484813905a6050c0a4409186de09fc0044085846605140044077989a065c59e405d829a0172036c03906de022a020c11d00720dbc042804080af2ae4004404180720dbc006804f02ee21fc6bb8d5100120a4c08440398082003402780390082003402b800900da047405c804f07fe01dc148822704620efc26140779b5e04f4649406d801a0104027809e80af003402080571aba01b408e8d8a80db01dc18b8df880af0104006831700da07fc07c86c9109a059c07e8255031202441f58225046636b462a819700ad02460278d7f1ade36046bd893f11260d141a38c2706fe359a036c11d00820034027806d1b3e36bc0748daa80db003418b8df900820034027809f03722bec5a08b39037a2d1202bc1b916850106036855b0096003402b804104ca01b2020c06d0ab6012c006804100af015c0fa80ad0b960ae40df829d10be046202bc04f002e02ec0278159009e015c6e483250d7e1a2c25383e51645015e027841d052e1be434581bf004e2bdc1d283348083003405f806d002e047405c804f00820294149822704620242020c05707fe0a4c3458909044e08c42c98041091902fe036800d03ca02fc06e8d151b260a5c3458523165502fe0f2806d001a03740258317017e34140578e71187102fe18b82ad01b2307c06d8197162d014e025805280db005c006804f02ee03246b98d7701d602fc03681e51aa101b6322829300da18b40f18861027d03ae06e800c81d306f464940c982ee356a05fc1771ae9027e0bb8d6e80af013c1ff81d5015e0a5448484ec807b2124648402b84ca3692006c11d03d60034015800d0d52027a01bc03b1b05007e01d8d6a801b003401781f9001b047400f800d01ea01fc01b803d1b2e2a5c6dd82ff1bb612bc0048e110ef20444087837506ee20c427982cd09a20f84064403d801a03d400485f901ea0b8c2048461196100de01e86c904aa015c01b8d89157233ea01bc01f006e015e01e801f001a015c00480850a4a07246c54085801205043644057807a007c006800900ae14940e483b880af118c364403d817e007c0068003007a015c6cf8d8919f60a541138231046630c46d2844f02a1015e01e801f006f003400180e90966015c128803705fa371201bc29700061de42128085066204444bb838f07fa32ec0758773006e251a01ec03d003e0034248800305f100f600f80e90d520ee401e827f195103a600f8008819303cc242811e817f03243648255017e032436482550216120a064c01f001a000c074816f0011007e0f2800d01ea032400f8d9701ea0fb2064c00d01ea007c35483391b7502961348da680e3009c64c401f801a000c038401783fe1b241e6855f060214242f2400d802e00340528009003e03e4275825501922ae46e340c995720322015c34d1b41007e00680a50012007c015805704a20434090884d03121b2412a812915723632094c255052e275c1148b26821b094402b810d0243065c0908d8d1b520a5425a871a8243015c14b871b0d521492086c10d1b4236c413f8da8821b04346e381b51675043632a8b3f04fe2d22064cdd704fe373a00fc929001b003400bc0a5005d00360528057001a00ac00b80f90d9209440048255003e043416a83250e36065c06482291b1103260648e111645043600f80a5002e002442681890d92095407c825103fe015c015810d02a612240138ab902950436259810d032e1c6c14b82951b2a095c6c5410d85c604341478dae821b0a3c4eb8b44803f005c364825501f2007c05fc1291aa1007e05280170d92095400480f902fa048200bc02b002e029402b800d0056094400f80bf05aa0024192871b032e05c46cf810d163905c606482ad164503260dc8e651b8902fe00f80a504a2015c0158009017e03241718daa8193009c15e8c92817f12cc14b871b032e02fc32a82e3168102fe15e86a900ed02961bd80110055) (ReplayFast.packedGroup 6 0x125201dc177032100e608e8000806f01ac0004033807a0002017c039000100a60278098803f0594000400d801a000200ac5b7009e0c5c186810303210046641804f18fd00060178001024e0042000c011005e0a34008802f0052007c00080090066059c0304001803e00a40178015002200dc2ae83170d8e0024000826517e209fc5f04001807e000201bc55d0d8e02145e7401f80520c5c00f85b70ab614da00fc02f0052007c0318036803f00bc014801f006f156c363806c803f00440178029009a007c026856301b22d445b28b61028a06f414a86bf04ce0824253806680670ab40308033176601745d64033855a00ea014c02f00220a34023802f002200cc1318029001200dc014c0f500c6148c0148b8101b62b5a014c0ef0199000609a823302be0114000802915ca0e145f64033808e00bc0088033001200dc5f28bdd0c36380a01bc0ef05c62dca019c26301ea148c024803700ae010418a855b02e60164148868b006501662de8bb680af2ecc0dc8ae2806f03d418a804d0ac600da024c0f50a4601242b38bb503722b92024c0f5062a01342b186351ce2015c5b1403780ae39c401b8b50808f004400a802f05e100fe18681a1024a02042f98088802b00bc00a828d0021005600a803e805300a402c8134802b0dbc008802f00920054004804701862412036c2651722018613282ad17690126008802f04c6004401f836f0181011e1328252807f00bc008803f038e00541d083310142099406c802716f62dac22782ad16a100fe0178011038e045c01f804195ae06e45c0403f8022009c08b80cc807703645aa4037969e03bc5ae403395c216f4573402f804a004200fc31700c10046008845d005e004400f804f1abe2e5c01f8d61007607646ac8ce501ea01242ce8d4c803f004400f8033055e182401182ad18c500ce0278049013201da00fc011007600bc01f801f0d52355200fc03b007e01b4027803701ae01341de80b7003e02c467840118022143c008804100f2011c18b8011008201f45e9807b017208dc56e8009052a12d47048bd9006639945e4407b8022010403d407d808e0c5c0088041009a018403dcb59046205145c340478022010402380798d522eaa023c04700122f540778b70808f2e1c5ea84b3052a011c35f8bdb0ac60c540b9863517b1011e0318bd6808300440238079001201040f482950046382465f8167198101e600885410022011c02084af011a0022038c325044d019e2da819f0b59011e35480110a3e011c008826b009a158c18a806700c21f5c1ee846880cf312c0388e7080c302e473840478022011c0304063809a057a030c51f009a158c18a8833004632bc07a8e711801011e0088015018e0e7c026833119f610943bc402983be08fa008c011008e00a40308bbd009e1a9c5df4061809e2efc03080cf00fa2ee40788b57085a013c0f38bbe80c3036c56d404780c600a40088047005e013c01f81dd00ce01846eb4067807e077403380f50a45019e067803f1b82018645f81bf0ab614f2023c011005206940aa4029805200445d3802f00f62ee40278bbf007e01845e1402980c600440178029009e011a014c0290d4a00fc2838061837603d4024859b188a0fbc2c38c42805300fc0ee81d91b0e370406580d7037607cc0f683bd078a370c16581990106074c107863f0af900463548011005200ba02cc23317c100a6027803f0052026402c8bb317ca13240248b6080b300a4031804f013200fc0ee805907862ec45d7899d0992099411e8b55176a079c116822f01e22b642ad83ef176e19141368169037e07142bc8577071e18cc18f862d03520d2414584ab0c450166027805903762fa41f780c480b3035c1d780cb03c6013c04c804909922d7c4c7809a805300fc0148bb300f62f32014c059175206ec5e883ef00c100460178063009e00a435081d900520d9c02780990a46099411e802303ce08ac21280670022326c07180e1025e177c1f7828080cf13245fd4029807e07640278563009a032c06b81f3078a00a40338de70132046c02480971692160c62c82311a76053c095859880cf013c0338099009206ec02780d9016a0fbc62e4067809e0fd2014c04d007e013c0148067012201e2033c0d7075e032c0f1804d009e019c264809902360124576896b0135019e09d80671c120a545854029807e013c014808b0992026402484a5183900a602880d7078a0ebc06581f303c601342b1804f0126132404c8635092a01240dd814f025600a404d8c6107de317a04dc23d03ce08b41178429084e162c2c6865906b5024e2b181bb062609940118cb902e632da048c4c90132046c0248aee811700fc28e407982762cca033c56306262cd40b981bb166d016602c803f03ba0c4c2ad839f00ce01e4193830e810306841f981248037006c126407d977e03d45dc407783b201f2038c0230b5101b601d8c2a80b70364618405980b2041202bc04d10650126040802e8083008c65d403d809200e401e815300b601040ff84890125010601e804106de015c004405b807a01041b780090caa123a020c039001a16dc02084fb007a009c26b40418082012601e8027023a3232020c041001a00f418b8df9004e041a020c48f007b00e4006847d007a05dc024804100120a54069800d001202e406c8c3704fe30ca024c08b0083))) (q (q (ReplayFast.packedGroup 5 0x342c12780571b12094419280ed096a2c8c45083a900a9001e0138002800b059400640038006005401e803f000a001c41d8061191d001e00a8c69000b001c002803518d9001e00280f5098a00a401f800302c231c474480bd007a0e541f480630cd200b4115848b15e9001601f803d000600140b083e90c0e325a002c03f0006001c0028029007a000c01f883b068e03d401a8c9309da009404a80bd16d600b457a4029805200fc635803d00c2181c6484029802a00f4014804d18d101861f4803e809b00d400a803d005232c4027885d196500fe0198015007e0134019803d01ea00a400885a900ae163c648404d806600f4026802918d5013600a8033007f32bc027800c807b005464f80f5007e00cc0128b6d007a0f54654403d802a327c07a803f006600d4651802516da32941d98373072a013457b40218066004200ac0150aba0fa4030401580a600d4003801507520084006804f0036055c127800900aa32ec032832504a2103a00ac053006a00540b2800d009e002401e865515f100560298213001a0054017405389ee00ca022c02f08fa003201ac003000e00d40378037006900f60278033192100de001800702b6014c1544035806e00d46344037806a03d4633802918d613140018007006e318c0b08c711d120d1c1c78321086631d4121803d00ce122c11380450506158c07b4067845619a201ec00318ea090c2128c67000e16d401e84ef094e07c201ec2830526068c632403781ea13146338231091605b40df8557050606cc6324035806a00dc657804f00b100de01a8003000e03d401f803d00ce00bc41d8c910ac604c401b406781ea001c001803f007a32f42db80ab0aa500fe652804f194100b63348195005900d60198035007e32341dd805e807f00cc01f8668806b0fa4019401b89ee00d4053801b0202013c019802f1ab63624239846d05ae2c8c32a8008806b06ac1c780a70202037c02784f700120ff40198c491b3e163c6b7401b8b6a110418188ff00ce16ac22085b511fe006c18184db098213f41bc84f70152000200dc4f70012013c06f803b060611042da88ff09b6130427e8379010e040422b801b000200cc0518325006a251c6c486551645019e1be86c6805b00b4047405d9bf20c5c02c402d84f609e4016401d803a0904073805d02f1018e27b8000802f005c0004037832a072c009817b006e09c40fa818080c300041cb802e80bb0394073824480b313dc006405782ca00e2021c0b3001e010c25a8297022601d2026c317009301cc6fc4045808a323a023c0271b7500160e88663000a102a022c0f5192901060128b78807f08ac0a2403d809e) (ReplayFast.packedGroup 4 0x2e027800f003e012c18b800b00b5002600980088023009c002c005009e00540088cbf1976005c00c80308023001400a803300220f540314011802633240048040800b0014007804f192200cc00780151926013c648801300120f4a002c015009e007465d8005002600242b88b70800b0054027801d19760ffc008800503722be200ec063003a004c019401d800e00540048afb013a0a44123822b035a003c0df81c302ea06c200ac4f7006600542f084f7005d00561ff801d0042013c00a8b71004a001c57c4025809e003c06d8c90803b013c00a8b711986013c18b804915f2054c0078c91003a30040b58c6a802b01fc031400f8072074402f40038006075a006c0030421002e0018e708013000c1bd400780060172002c00f0696000e02c800309ee02e402780450075000e0b2805700b20014003836f0012000c05784b502ca00cc0278e65000202e4618804315d5000e00281650066016405c804f000630c4623801b031e313a003c057000a002c02c8165005e16dc29b80330172013c2ad81230012163c6244005801601640b2802f0b6e14dc0008033009e00142ad8dc4800b013c0348d0a800700140038003004e08c4027805700e1001e002804f0006011c003804f02ca00340228dc8801b15fc02780371b8a006c0b280bd00ca)) (q (ReplayFast.packedGroup 2 0xa003c00f00a6013c27b80ff000b004427b80050016013c00080071631001602786a9001e00146cf800b1aa233ec25a8e650426365a002c00b009e003c3548d51000a008c0048baa8017002c14982ab0017003c027800b1b2e006c015400b801e013c005801302ca00bc2db8b1d001a367a009c007003d) (ReplayFast.packedGroup 0 0xb2014c02784f7000a000418b800700a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25598 : (runProg 6 (evenMask 217) (s25598,get4 s25598 0) p25598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [15] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [15] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h53 h57 h61 h68 h75 h77 h83 h89 h114 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u54 := (R u118 Z2734 118)
  have u125 := (R u61 Z3105 61)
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
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u134 := (R Z3372 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s25598 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5265,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1198,(R Z6278 u75 75),Z1198,Z1198⟩,⟨Z2084,(R Z7179 u75 75),Z2084,Z2084⟩,Z3044⟩,⟨⟨(R u3 Z305 3),Z5564,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u96 Z1458 96),(R Z6496 u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2240 u75 75),(R Z7312 u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3439⟩,⟨⟨(R u68 Z606 68),Z5765,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u96 Z1651 96),(R Z6929 u75 75),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2433 112),(R Z7428 u77 77),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3879⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z6066,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1907,(R Z7070 u77 77),Z1907,Z1907⟩,⟨Z2795,Z7544,Z2795,Z2795⟩,Z5057⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5337,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1255,(R (R Z6306 u77 77) u89 89),Z1255,Z1255⟩,⟨Z2134,(R Z7200 u77 77),Z2134,Z2134⟩,Z3104⟩,⟨⟨(R Z347 u67 67),Z5603,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R (R (R Z1517 u77 77) u89 89) u125 125),Z6544,(R (R (R Z1517 u77 77) u89 89) u125 125),(R (R (R Z1517 u77 77) u89 89) u125 125)⟩,⟨(R u112 Z2285 112),(R (R Z7344 u75 75) u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3533⟩,⟨⟨Z693,Z5810,Z693,Z693⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z6980,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2478 112),(R Z7450 u77 77),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z4732⟩,⟨⟨(R u83 (R u68 Z1025 68) 83),(R Z6126 u89 89),(R u83 (R u68 Z1025 68) 83),(R u83 (R u68 Z1025 68) 83)⟩,⟨Z1957,Z7091,Z1957,Z1957⟩,⟨(R Z2839 u115 115),Z7653,(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z5104⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z5405,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨Z1347,(R Z6336 u77 77),Z1347,Z1347⟩,⟨Z2170,(R Z7241 u89 89),Z2170,Z2170⟩,(R Z3207 u125 125)⟩,⟨⟨Z472,Z5697,Z472,Z472⟩,⟨(R u96 Z1558 96),Z6624,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R (R Z2345 u77 77) u125 125),(R Z7367 u75 75),(R (R Z2345 u77 77) u125 125),(R (R Z2345 u77 77) u125 125)⟩,Z3672⟩,⟨⟨Z741,Z5855,Z741,Z741⟩,⟨(R (R Z1815 u67 67) u115 115),Z7012,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2648,(R Z7475 u77 77),Z2648,Z2648⟩,Z4838⟩,⟨⟨Z1100,(R Z6174 u77 77),Z1100,Z1100⟩,⟨Z2009,(R Z7122 u89 89),Z2009,Z2009⟩,⟨Z2962,(R Z7693 u89 89),Z2962,Z2962⟩,Z5145⟩⟩,⟨⟨⟨Z277,Z5508,Z277,Z277⟩,⟨(R (R Z1409 u75 75) u89 89),(R Z6450 u89 89),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2204,Z7281,Z2204,Z2204⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z509,Z5730,Z509,Z509⟩,⟨(R u96 Z1607 96),Z6894,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2385 112),(R Z7395 u75 75),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3828⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5930,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1856,Z7049,Z1856,Z1856⟩,⟨(R u113 Z2720 113),(R Z7518 u89 89),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4904⟩,⟨⟨Z1142,Z6224,Z1142,Z1142⟩,⟨(R u48 Z2032 48),Z7149,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2999,Z7741,Z2999,Z2999⟩,Z5211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5280,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1215 32),(R Z6284 u75 75),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z7184 u75 75),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,(R Z3050 u115 115)⟩,⟨⟨Z310,Z5578,Z310,Z310⟩,⟨(R u61 Z1476 61),(R Z6508 u89 89),(R u61 Z1476 61),(R u61 Z1476 61)⟩,⟨(R u48 Z2249 48),(R Z7317 u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3455⟩,⟨⟨Z628,Z5780,Z628,Z628⟩,⟨(R u96 Z1655 96),(R (R Z6935 u77 77) u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2437 112),(R (R Z7434 u77 77) u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3885⟩,⟨⟨Z989,Z6090,Z989,Z989⟩,⟨Z1920,(R Z7074 u77 77),Z1920,Z1920⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z7634 u89 89),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,Z5063⟩⟩,⟨⟨⟨(R u68 Z178 68),Z5369,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R Z6316 u77 77),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2141,Z7208,Z2141,Z2141⟩,(R u61 Z3121 61)⟩,⟨⟨(R Z352 u67 67),Z5633,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1523 32),Z6560,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u61 Z2303 61),(R (R Z7349 u75 75) u89 89),(R u61 Z2303 61),(R u61 Z2303 61)⟩,Z3614⟩,⟨⟨Z714,Z5823,Z714,Z714⟩,⟨Z1756,(R Z6988 u89 89),Z1756,Z1756⟩,⟨(R u112 Z2482 112),(R Z7457 u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z4755⟩,⟨⟨(R (R (R Z1064 u17 17) u53 53) u149 149),Z6136,(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R (R Z1064 u17 17) u53 53) u149 149)⟩,⟨(R u118 Z1969 118),Z7108,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R Z2864 u54 54),Z7660,(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z5120⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5414,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1354 u89 89),(R Z6344 u77 77),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2177,Z7257,Z2177,Z2177⟩,(R u61 Z3226 61)⟩,⟨⟨Z488,Z5706,Z488,Z488⟩,⟨(R u32 Z1574 32),Z6660,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2350 48),(R Z7373 u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3710⟩,⟨⟨Z749,Z5863,Z749,Z749⟩,⟨Z1830,Z7018,Z1830,Z1830⟩,⟨Z2672,(R Z7484 u77 77),Z2672,Z2672⟩,Z4853⟩,⟨⟨(R Z1121 u54 54),Z6188,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2016,Z7128,Z2016,Z2016⟩,⟨Z2978,(R Z7701 u89 89),Z2978,Z2978⟩,Z5164⟩⟩,⟨⟨⟨Z287,Z5538,Z287,Z287⟩,⟨(R u32 Z1426 32),Z6458,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2214,(R (R Z7297 u75 75) u77 77),Z2214,Z2214⟩,Z3337⟩,⟨⟨Z518,Z5742,Z518,Z518⟩,⟨(R u32 Z1633 32),(R Z6901 u75 75),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2390 112),(R Z7402 u77 77),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3832⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z6032,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u68 Z1863 68),(R Z7054 u75 75),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u118 Z2768 118),Z7524,(R u118 Z2768 118),(R u118 Z2768 118)⟩,Z4932⟩,⟨⟨Z1164,(R Z6238 u75 75),Z1164,Z1164⟩,⟨(R u48 Z2047 48),Z7156,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7764,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,Z5236⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5303,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u32 Z1221 32),(R Z6288 u75 75),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2116,(R (R Z7191 u77 77) u89 89),Z2116,Z2116⟩,Z3074⟩,⟨⟨Z320,Z5582,Z320,Z320⟩,⟨Z1483,(R Z6524 u89 89),Z1483,Z1483⟩,⟨(R u48 Z2260 48),(R Z7334 u75 75),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3465⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5785,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6939 u77 77),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2465 48),(R (R Z7438 u77 77) u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z4172⟩,⟨⟨(R u83 Z1016 83),Z6102,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z1925,(R Z7079 u77 77),Z1925,Z1925⟩,⟨Z2822,(R Z7639 u89 89),Z2822,Z2822⟩,Z5071⟩⟩,⟨⟨⟨(R u68 Z184 68),Z5374,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1315,(R Z6324 u77 77),Z1315,Z1315⟩,⟨Z2154,Z7229,Z2154,Z2154⟩,(R (R u61 (R (R Z3131 u53 53) u57 57) 61) u189 189)⟩,⟨⟨(R Z379 u4 4),Z5649,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u32 Z1533 32),Z6580,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2313,(R Z7354 u75 75),Z2313,Z2313⟩,Z3618⟩,⟨⟨Z723,Z5831,Z723,Z723⟩,⟨(R Z1763 u114 114),Z6994,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u112 Z2487 112),(R Z7462 u77 77),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z4767⟩,⟨⟨Z1070,Z6156,Z1070,Z1070⟩,⟨Z1988,Z7112,Z1988,Z1988⟩,⟨Z2891,Z7669,Z2891,Z2891⟩,Z5137⟩⟩,⟨⟨⟨Z247,Z5453,Z247,Z247⟩,⟨(R Z1358 u89 89),Z6368,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2183,Z7263,Z2183,Z2183⟩,Z3264⟩,⟨⟨Z495,Z5714,Z495,Z495⟩,⟨(R u32 Z1581 32),Z6696,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2361 48),(R Z7379 u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3759⟩,⟨⟨(R Z775 u75 75),Z5867,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1845,(R Z7038 u77 77),Z1845,Z1845⟩,⟨(R (R Z2676 u114 114) u115 115),Z7503,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z4858⟩,⟨⟨(R u118 Z1128 118),Z6196,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2021,Z7135,Z2021,Z2021⟩,⟨Z2985,(R Z7708 u89 89),Z2985,Z2985⟩,Z5183⟩⟩,⟨⟨⟨Z293,Z5543,Z293,Z293⟩,⟨(R u96 Z1440 96),Z6466,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2226,(R (R Z7301 u75 75) u77 77),Z2226,Z2226⟩,Z3394⟩,⟨⟨(R u3 Z530 3),Z5746,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u32 Z1642 32),Z6915,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2407 48),(R Z7407 u77 77),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3862⟩,⟨⟨Z921,(R Z6042 u77 77),Z921,Z921⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R Z7059 u75 75),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u118 Z2776 118),Z7532,(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z5003⟩,⟨⟨(R u83 Z1181 83),(R Z6247 u75 75),(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨(R u112 Z2061 112),Z7167,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3026,Z7813,Z3026,Z3026⟩,Z5257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5309,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1236 96),(R Z6296 u77 77),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2128,(R Z7195 u77 77),Z2128,Z2128⟩,Z3080⟩,⟨⟨Z340,Z5597,Z340,Z340⟩,⟨(R (R Z1513 u77 77) u89 89),Z6536,(R (R Z1513 u77 77) u89 89),(R (R Z1513 u77 77) u89 89)⟩,⟨(R u112 Z2274 112),(R Z7339 u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3514⟩,⟨⟨Z678,Z5791,Z678,Z678⟩,⟨Z1712,Z6950,Z1712,Z1712⟩,⟨(R u112 Z2474 112),(R Z7444 u77 77),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z4512⟩,⟨⟨(R u83 (R u68 Z1021 68) 83),(R Z6112 u77 77),(R u83 (R u68 Z1021 68) 83),(R u83 (R u68 Z1021 68) 83)⟩,⟨(R Z1950 u54 54),Z7085,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R Z2834 u115 115),Z7645,(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z5091⟩⟩,⟨⟨⟨(R u68 (R Z188 u67 67) 68),Z5393,(R u68 (R Z188 u67 67) 68),(R u68 (R Z188 u67 67) 68)⟩,⟨Z1325,(R Z6328 u77 77),Z1325,Z1325⟩,⟨Z2162,Z7235,Z2162,Z2162⟩,(R Z3184 u54 54)⟩,⟨⟨(R u65 Z441 65),Z5661,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1547 96),Z6604,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2332,(R Z7360 u75 75),Z2332,Z2332⟩,Z3654⟩,⟨⟨Z737,Z5836,Z737,Z737⟩,⟨(R u3 Z1783 3),Z7001,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨Z2628,(R Z7468 u77 77),Z2628,Z2628⟩,Z4812⟩,⟨⟨(R Z1091 u81 81),Z6162,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1996,(R Z7118 u89 89),Z1996,Z1996⟩,⟨(R (R Z2942 u89 89) u125 125),Z7683,(R (R Z2942 u89 89) u125 125),(R (R Z2942 u89 89) u125 125)⟩,Z5141⟩⟩,⟨⟨⟨Z267,Z5484,Z267,Z267⟩,⟨Z1373,Z6388,Z1373,Z1373⟩,⟨Z2189,Z7274,Z2189,Z2189⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z504,Z5720,Z504,Z504⟩,⟨(R u96 Z1603 96),Z6889,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2375 112),(R Z7385 u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3763⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5871,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1850,Z7044,Z1850,Z1850⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z7512 u89 89),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z4896⟩,⟨⟨(R u118 Z1137 118),Z6208,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2026,Z7142,Z2026,Z2026⟩,⟨(R Z2994 u114 114),(R Z7715 u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z5189⟩⟩,⟨⟨⟨Z297,Z5555,Z297,Z297⟩,⟨(R u96 Z1450 96),Z6482,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2236,(R Z7308 u75 75),Z2236,Z2236⟩,Z3433⟩,⟨⟨Z588,Z5751,Z588,Z588⟩,⟨(R u96 Z1647 96),(R Z6923 u75 75),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2428 112),(R Z7424 u77 77),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3874⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z6054,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1899,(R Z7064 u75 75),Z1899,Z1899⟩,⟨(R u118 (R Z2783 u114 114) 118),Z7539,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,Z5028⟩,⟨⟨Z1190,(R Z6258 u75 75),Z1190,Z1190⟩,⟨(R u112 Z2071 112),(R Z7174 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3035,Z5261⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5266,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1209 32),(R Z6280 u75 75),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z7180 u75 75),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,(R Z3046 u115 115)⟩,⟨⟨(R u3 Z306 3),Z5565,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨Z1466,(R Z6498 u89 89),Z1466,Z1466⟩,⟨(R Z2241 u75 75),(R Z7313 u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3451⟩,⟨⟨(R Z614 u75 75),Z5767,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1652 96),(R Z6930 u75 75),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2434 112),(R Z7430 u77 77),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3880⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z6068,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1911,(R (R Z7071 u77 77) u89 89),Z1911,Z1911⟩,⟨Z2796,Z7548,Z2796,Z2796⟩,Z5058⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5362,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R Z6308 u77 77) u89 89),(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z2135,Z7203,Z2135,Z2135⟩,(R u61 Z3108 61)⟩,⟨⟨(R Z348 u67 67),Z5614,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R (R (R Z1518 u77 77) u89 89) u125 125),Z6548,(R (R (R Z1518 u77 77) u89 89) u125 125),(R (R (R Z1518 u77 77) u89 89) u125 125)⟩,⟨(R u112 Z2286 112),(R (R Z7345 u75 75) u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3536⟩,⟨⟨Z694,Z5813,Z694,Z694⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R Z6983 u89 89),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2479 112),(R Z7451 u77 77),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z4740⟩,⟨⟨(R u68 Z1031 68),Z6130,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u118 Z1958 118),Z7092,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2840,Z7656,Z2840,Z2840⟩,Z5110⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5410,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1348,(R Z6338 u77 77),Z1348,Z1348⟩,⟨Z2171,(R Z7245 u89 89),Z2171,Z2171⟩,Z3211⟩,⟨⟨Z475,Z5700,Z475,Z475⟩,⟨(R u96 Z1559 96),Z6632,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R Z2346 u77 77) u125 125),(R Z7368 u75 75),(R (R Z2346 u77 77) u125 125),(R (R Z2346 u77 77) u125 125)⟩,Z3675⟩,⟨⟨Z742,Z5857,Z742,Z742⟩,⟨(R (R Z1817 u67 67) u115 115),Z7013,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z7476 u77 77),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z4848⟩,⟨⟨Z1101,Z6178,Z1101,Z1101⟩,⟨Z2010,(R Z7124 u89 89),Z2010,Z2010⟩,⟨Z2965,(R Z7695 u89 89),Z2965,Z2965⟩,Z5146⟩⟩,⟨⟨⟨Z281,Z5520,Z281,Z281⟩,⟨(R u32 Z1419 32),(R Z6452 u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2205,(R (R Z7293 u75 75) u77 77),Z2205,Z2205⟩,Z3331⟩,⟨⟨Z510,Z5731,Z510,Z510⟩,⟨(R u32 Z1627 32),Z6897,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2386 112),(R Z7399 u77 77),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3829⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5942,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1858,Z7050,Z1858,Z1858⟩,⟨(R u113 Z2726 113),(R Z7520 u89 89),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4910⟩,⟨⟨Z1148,Z6228,Z1148,Z1148⟩,⟨(R u48 Z2039 48),Z7150,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3006,Z7745,Z3006,Z3006⟩,Z5217⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5287,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1216 32),(R Z6285 u75 75),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2110,(R Z7185 u75 75),Z2110,Z2110⟩,(R Z3051 u115 115)⟩,⟨⟨(R u3 Z317 3),Z5579,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨(R u61 Z1479 61),(R Z6512 u89 89),(R u61 Z1479 61),(R u61 Z1479 61)⟩,⟨(R u48 Z2254 48),(R Z7318 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3456⟩,⟨⟨Z634,Z5781,Z634,Z634⟩,⟨(R u96 Z1656 96),(R Z6936 u77 77),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2456 48),(R (R Z7435 u77 77) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z4032⟩,⟨⟨(R (R Z1010 u4 4) u19 19),Z6092,(R (R Z1010 u4 4) u19 19),(R (R Z1010 u4 4) u19 19)⟩,⟨Z1922,(R Z7075 u77 77),Z1922,Z1922⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7635 u89 89),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z5068⟩⟩,⟨⟨⟨(R u68 Z179 68),Z5370,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨Z1307,(R Z6318 u77 77),Z1307,Z1307⟩,⟨Z2144,Z7211,Z2144,Z2144⟩,(R (R u61 (R (R Z3126 u53 53) u57 57) 61) u189 189)⟩,⟨⟨Z353,Z5644,Z353,Z353⟩,⟨(R u32 Z1530 32),Z6564,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u61 Z2307 61),(R (R Z7350 u75 75) u89 89),(R u61 Z2307 61),(R u61 Z2307 61)⟩,Z3615⟩,⟨⟨(R Z718 u77 77),Z5826,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R Z1759 u114 114),(R Z6989 u89 89),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2483 112),(R Z7458 u77 77),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z4757⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z6140,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u118 Z1970 118),Z7109,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R Z2866 u54 54),Z7663,(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z5122⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5415,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1355 u89 89),Z6356,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2179,Z7258,Z2179,Z2179⟩,Z3236⟩,⟨⟨Z489,Z5707,Z489,Z489⟩,⟨(R u32 Z1575 32),Z6664,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2351 48),(R Z7374 u75 75),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3715⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5864,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨Z1839,Z7020,Z1839,Z1839⟩,⟨Z2673,(R Z7486 u77 77),Z2673,Z2673⟩,Z4854⟩,⟨⟨Z1122,(R Z6190 u89 89),Z1122,Z1122⟩,⟨Z2018,Z7130,Z2018,Z2018⟩,⟨Z2979,(R Z7702 u89 89),Z2979,Z2979⟩,Z5167⟩⟩,⟨⟨⟨Z288,Z5539,Z288,Z288⟩,⟨(R u32 Z1430 32),Z6460,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2217,(R (R Z7298 u75 75) u77 77),Z2217,Z2217⟩,Z3339⟩,⟨⟨Z519,Z5743,Z519,Z519⟩,⟨(R u32 Z1636 32),Z6908,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2402 48),(R Z7403 u77 77),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3859⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z6033,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u68 Z1864 68),(R Z7056 u75 75),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u118 Z2770 118),Z7527,(R u118 Z2770 118),(R u118 Z2770 118)⟩,Z4968⟩,⟨⟨(R Z1173 u19 19),(R Z6240 u75 75),(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨(R u48 Z2048 48),Z7159,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7769,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,Z5242⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5304,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u96 Z1229 96),(R Z6293 u77 77),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2121,(R Z7192 u77 77),Z2121,Z2121⟩,Z3075⟩,⟨⟨Z329,Z5583,Z329,Z329⟩,⟨(R u61 Z1484 61),(R Z6528 u89 89),(R u61 Z1484 61),(R u61 Z1484 61)⟩,⟨(R u48 Z2261 48),(R Z7335 u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3467⟩,⟨⟨Z671,Z5786,Z671,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6940 u77 77),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2471 48),(R (R Z7440 u77 77) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z4212⟩,⟨⟨(R u83 Z1017 83),(R Z6106 u75 75),(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1929,(R Z7080 u77 77),Z1929,Z1929⟩,⟨Z2823,(R Z7640 u89 89),Z2823,Z2823⟩,Z5072⟩⟩,⟨⟨⟨(R u68 Z185 68),Z5376,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1316,(R Z6325 u77 77),Z1316,Z1316⟩,⟨Z2156,Z7230,Z2156,Z2156⟩,Z3158⟩,⟨⟨(R u68 Z380 68),Z5652,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u32 Z1534 32),Z6588,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u61 Z2314 61),(R Z7355 u75 75),(R u61 Z2314 61),(R u61 Z2314 61)⟩,Z3619⟩,⟨⟨Z724,Z5832,Z724,Z724⟩,⟨Z1765,Z6997,Z1765,Z1765⟩,⟨(R u113 Z2515 113),(R Z7464 u77 77),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z4773⟩,⟨⟨Z1071,Z6158,Z1071,Z1071⟩,⟨Z1989,Z7114,Z1989,Z1989⟩,⟨(R u113 Z2921 113),Z7670,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z5138⟩⟩,⟨⟨⟨Z261,Z5459,Z261,Z261⟩,⟨Z1359,Z6372,Z1359,Z1359⟩,⟨Z2184,Z7265,Z2184,Z2184⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z497,Z5715,Z497,Z497⟩,⟨(R u32 Z1582 32),Z6704,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2362 48),(R Z7380 u75 75),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3760⟩,⟨⟨Z777,Z5868,Z777,Z777⟩,⟨Z1846,Z7039,Z1846,Z1846⟩,⟨(R (R Z2677 u114 114) u115 115),Z7505,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z4875⟩,⟨⟨(R u118 Z1130 118),Z6197,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z2022,Z7137,Z2022,Z2022⟩,⟨Z2988,(R Z7710 u89 89),Z2988,Z2988⟩,Z5184⟩⟩,⟨⟨⟨Z294,Z5547,Z294,Z294⟩,⟨(R u96 Z1444 96),Z6468,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2227,(R (R Z7303 u75 75) u77 77),Z2227,Z2227⟩,Z3395⟩,⟨⟨Z531,Z5748,Z531,Z531⟩,⟨(R u96 Z1643 96),(R (R Z6917 u75 75) u77 77),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2408 48),(R Z7408 u77 77),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3863⟩,⟨⟨Z926,(R Z6044 u77 77),Z926,Z926⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z7060 u75 75),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u118 Z2780 118),Z7535,(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z5007⟩,⟨⟨(R u83 Z1185 83),(R Z6248 u75 75),(R u83 Z1185 83),(R u83 Z1185 83)⟩,⟨(R u112 Z2064 112),Z7168,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3029,Z5258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5312,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1238 96),(R Z6301 u77 77),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2130,(R Z7196 u77 77),Z2130,Z2130⟩,Z3092⟩,⟨⟨Z341,Z5600,Z341,Z341⟩,⟨(R (R Z1514 u89 89) u125 125),Z6538,(R (R Z1514 u89 89) u125 125),(R (R Z1514 u89 89) u125 125)⟩,⟨(R u112 Z2279 112),(R Z7340 u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3515⟩,⟨⟨Z679,Z5795,Z679,Z679⟩,⟨Z1723,(R Z6971 u89 89),Z1723,Z1723⟩,⟨(R u112 Z2475 112),(R Z7445 u77 77),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z4536⟩,⟨⟨(R u83 Z1022 83),Z6114,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨(R u118 Z1953 118),Z7086,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R Z2835 u115 115),Z7649,(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z5097⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z5394,(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨Z1327,(R Z6333 u77 77),Z1327,Z1327⟩,⟨Z2164,Z7236,Z2164,Z2164⟩,(R u118 Z3201 118)⟩,⟨⟨(R (R (R Z455 u75 75) u77 77) u89 89),Z5662,(R (R (R Z455 u75 75) u77 77) u89 89),(R (R (R Z455 u75 75) u77 77) u89 89)⟩,⟨(R u96 Z1548 96),Z6608,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2342 u125 125),(R Z7362 u75 75),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3656⟩,⟨⟨Z738,Z5837,Z738,Z738⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z7002,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨Z2645,(R Z7470 u77 77),Z2645,Z2645⟩,Z4825⟩,⟨⟨(R Z1093 u81 81),Z6163,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1997,(R Z7119 u89 89),Z1997,Z1997⟩,⟨Z2946,(R Z7688 u89 89),Z2946,Z2946⟩,Z5142⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5487,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1376,Z6392,Z1376,Z1376⟩,⟨Z2193,Z7275,Z2193,Z2193⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z505,Z5724,Z505,Z505⟩,⟨(R u96 Z1604 96),(R Z6890 u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2376 112),(R Z7386 u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3764⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5872,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1852,Z7045,Z1852,Z1852⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z7513 u89 89),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z4897⟩,⟨⟨(R u118 Z1139 118),Z6212,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2027,Z7143,Z2027,Z2027⟩,⟨(R Z2996 u114 114),Z7733,(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z5192⟩⟩,⟨⟨⟨Z298,Z5558,Z298,Z298⟩,⟨(R u96 Z1451 96),Z6484,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2237 u75 75),(R (R Z7309 u75 75) u89 89),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3434⟩,⟨⟨(R Z590 u4 4),Z5752,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1648 96),(R Z6924 u75 75),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2429 112),(R Z7425 u77 77),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3875⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R Z6058 u89 89),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1901,(R Z7065 u75 75),Z1901,Z1901⟩,⟨(R u118 (R Z2785 u114 114) 118),Z7540,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩,Z5035⟩,⟨⟨(R u83 Z1191 83),(R Z6262 u75 75),(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R u112 Z2073 112),(R Z7176 u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3037,Z5262⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5267,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z1210 32),(R Z6282 u75 75),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z7181 u75 75),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,(R Z3047 u115 115)⟩,⟨⟨Z308,Z5570,Z308,Z308⟩,⟨(R u61 Z1473 61),(R Z6500 u89 89),(R u61 Z1473 61),(R u61 Z1473 61)⟩,⟨(R u48 Z2243 48),(R Z7314 u75 75),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3452⟩,⟨⟨Z621,Z5775,Z621,Z621⟩,⟨(R u96 Z1653 96),(R Z6932 u77 77),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2435 112),(R Z7431 u77 77),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3881⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z6080,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1918,(R Z7072 u77 77),Z1918,Z1918⟩,⟨Z2797,Z7562,Z2797,Z2797⟩,Z5060⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5363,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R Z6310 u77 77),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2136,Z7206,Z2136,Z2136⟩,(R u61 Z3109 61)⟩,⟨⟨(R Z349 u67 67),Z5624,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1521 32),Z6556,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2287 112),(R (R Z7346 u75 75) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3540⟩,⟨⟨Z695,Z5815,Z695,Z695⟩,⟨Z1749,(R Z6984 u89 89),Z1749,Z1749⟩,⟨(R u112 Z2480 112),(R Z7453 u77 77),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z4744⟩,⟨⟨Z1042,Z6132,Z1042,Z1042⟩,⟨(R u118 Z1960 118),Z7093,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2846,Z7657,Z2846,Z2846⟩,Z5116⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5411,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1350,(R Z6340 u77 77),Z1350,Z1350⟩,⟨Z2172,(R Z7246 u89 89),Z2172,Z2172⟩,(R u61 Z3222 61)⟩,⟨⟨Z478,Z5701,Z478,Z478⟩,⟨(R u96 Z1560 96),Z6640,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R Z2347 u77 77) u125 125),(R Z7370 u75 75),(R (R Z2347 u77 77) u125 125),(R (R Z2347 u77 77) u125 125)⟩,Z3677⟩,⟨⟨Z747,Z5859,Z747,Z747⟩,⟨Z1818,Z7014,Z1818,Z1818⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z7477 u77 77),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z4850⟩,⟨⟨Z1107,Z6180,Z1107,Z1107⟩,⟨Z2014,(R Z7125 u89 89),Z2014,Z2014⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R Z7697 u89 89),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,Z5147⟩⟩,⟨⟨⟨Z282,Z5534,Z282,Z282⟩,⟨(R u32 Z1420 32),Z6454,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2208,(R (R Z7295 u75 75) u77 77),Z2208,Z2208⟩,Z3333⟩,⟨⟨Z511,Z5733,Z511,Z511⟩,⟨(R u32 Z1628 32),Z6898,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2387 112),(R (R Z7400 u77 77) u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3830⟩,⟨⟨Z883,Z5943,Z883,Z883⟩,⟨(R u68 Z1859 68),Z7051,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u118 Z2763 118),Z7522,(R u118 Z2763 118),(R u118 Z2763 118)⟩,Z4916⟩,⟨⟨Z1152,(R (R Z6234 u75 75) u77 77),Z1152,Z1152⟩,⟨(R u48 Z2044 48),Z7154,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3009,Z7746,Z3009,Z3009⟩,Z5224⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z5293,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R u32 Z1218 32),(R Z6286 u75 75),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2112,(R Z7186 u75 75),Z2112,Z2112⟩,Z3052⟩,⟨⟨(R u3 Z318 3),Z5580,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R u61 Z1481 61),(R Z6520 u89 89),(R u61 Z1481 61),(R u61 Z1481 61)⟩,⟨(R u48 Z2255 48),(R (R Z7332 u75 75) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3460⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5782,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1657 96),(R Z6937 u77 77),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2461 48),(R (R Z7436 u77 77) u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z4124⟩,⟨⟨(R (R Z1014 u4 4) u19 19),Z6096,(R (R Z1014 u4 4) u19 19),(R (R Z1014 u4 4) u19 19)⟩,⟨Z1923,(R Z7076 u77 77),Z1923,Z1923⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z7636 u89 89),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,Z5069⟩⟩,⟨⟨⟨(R u68 Z180 68),Z5371,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨Z1309,(R Z6320 u77 77),Z1309,Z1309⟩,⟨Z2145,(R Z7227 u89 89),Z2145,Z2145⟩,(R (R u61 (R (R Z3127 u53 53) u57 57) 61) u189 189)⟩,⟨⟨Z377,Z5645,Z377,Z377⟩,⟨(R u32 Z1531 32),Z6572,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u61 Z2311 61),(R (R Z7351 u75 75) u89 89),(R u61 Z2311 61),(R u61 Z2311 61)⟩,Z3616⟩,⟨⟨(R Z720 u77 77),Z5827,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R Z1761 u114 114),(R Z6990 u89 89),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u112 Z2484 112),(R Z7459 u77 77),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z4761⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z6144,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1972,Z7110,Z1972,Z1972⟩,⟨(R u118 Z2867 118),Z7664,(R u118 Z2867 118),(R u118 Z2867 118)⟩,Z5127⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5416,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1356 u89 89),Z6364,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2180,Z7261,Z2180,Z2180⟩,(R Z3260 u125 125)⟩,⟨⟨Z491,Z5712,Z491,Z491⟩,⟨(R u32 Z1578 32),Z6668,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2352 48),(R Z7375 u75 75),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3716⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5865,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R Z1843 u4 4),Z7032,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2674,(R Z7501 u89 89),Z2674,Z2674⟩,Z4855⟩,⟨⟨Z1126,(R Z6192 u89 89),Z1126,Z1126⟩,⟨Z2019,Z7133,Z2019,Z2019⟩,⟨Z2982,(R Z7703 u89 89),Z2982,Z2982⟩,Z5171⟩⟩,⟨⟨⟨Z289,Z5540,Z289,Z289⟩,⟨(R u32 Z1431 32),Z6464,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2218,(R (R Z7299 u75 75) u77 77),Z2218,Z2218⟩,Z3392⟩,⟨⟨Z522,Z5744,Z522,Z522⟩,⟨(R u32 Z1638 32),Z6911,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2404 48),(R Z7404 u77 77),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3860⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z6034,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1865,(R (R Z7057 u75 75) u89 89),Z1865,Z1865⟩,⟨(R u118 Z2774 118),Z7529,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z4980⟩,⟨⟨(R u83 Z1175 83),(R Z6245 u75 75),(R u83 Z1175 83),(R u83 Z1175 83)⟩,⟨(R u48 Z2050 48),Z7160,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7778,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,Z5247⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5305,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u96 Z1232 96),(R Z6294 u77 77),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2122,(R Z7193 u77 77),Z2122,Z2122⟩,Z3077⟩,⟨⟨Z330,Z5585,Z330,Z330⟩,⟨(R u61 Z1485 61),Z6534,(R u61 Z1485 61),(R u61 Z1485 61)⟩,⟨(R u112 Z2269 112),(R Z7336 u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3510⟩,⟨⟨Z676,Z5787,Z676,Z676⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6942 u77 77),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2472 112),(R (R Z7441 u77 77) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z4236⟩,⟨⟨(R u83 (R u68 Z1018 68) 83),(R Z6108 u75 75),(R u83 (R u68 Z1018 68) 83),(R u83 (R u68 Z1018 68) 83)⟩,⟨Z1931,Z7083,Z1931,Z1931⟩,⟨Z2827,(R Z7641 u89 89),Z2827,Z2827⟩,Z5077⟩⟩,⟨⟨⟨(R u68 Z186 68),Z5381,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1317,(R Z6326 u77 77),Z1317,Z1317⟩,⟨Z2158,Z7231,Z2158,Z2158⟩,(R u61 Z3164 61)⟩,⟨⟨(R u68 Z386 68),Z5653,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u32 Z1535 32),Z6592,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u61 Z2315 61),(R Z7358 u75 75),(R u61 Z2315 61),(R u61 Z2315 61)⟩,Z3620⟩,⟨⟨Z735,Z5833,Z735,Z735⟩,⟨Z1770,Z6998,Z1770,Z1770⟩,⟨(R u113 Z2516 113),(R Z7465 u77 77),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z4779⟩,⟨⟨Z1077,Z6160,Z1077,Z1077⟩,⟨Z1990,Z7115,Z1990,Z1990⟩,⟨(R u113 Z2927 113),Z7671,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z5139⟩⟩,⟨⟨⟨Z262,Z5463,Z262,Z262⟩,⟨Z1360,Z6376,Z1360,Z1360⟩,⟨Z2185,Z7269,Z2185,Z2185⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z498,Z5716,Z498,Z498⟩,⟨(R u96 Z1599 96),(R Z6885 u75 75),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2363 48),(R Z7381 u75 75),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3761⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5869,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1847,Z7041,Z1847,Z1847⟩,⟨(R (R Z2678 u114 114) u115 115),Z7508,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z4878⟩,⟨⟨(R u118 Z1131 118),Z6199,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2024,Z7138,Z2024,Z2024⟩,⟨Z2991,(R Z7712 u89 89),Z2991,Z2991⟩,Z5185⟩⟩,⟨⟨⟨Z295,Z5548,Z295,Z295⟩,⟨(R u96 Z1445 96),Z6472,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2229,(R (R Z7304 u75 75) u77 77),Z2229,Z2229⟩,Z3397⟩,⟨⟨(R u3 Z532 3),Z5749,(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R u96 Z1645 96),(R Z6920 u75 75),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2410 48),(R Z7409 u77 77),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3864⟩,⟨⟨(R Z930 u81 81),Z6046,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z7061 u75 75),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u118 (R Z2781 u114 114) 118),Z7536,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩,Z5010⟩,⟨⟨(R u83 Z1186 83),(R (R Z6250 u75 75) u89 89),(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨(R u112 Z2065 112),Z7170,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3031,Z5259⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z5330,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 Z1242 96),(R Z6302 u77 77),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2131,(R Z7198 u77 77),Z2131,Z2131⟩,Z3101⟩,⟨⟨Z342,Z5601,Z342,Z342⟩,⟨(R (R (R Z1515 u77 77) u89 89) u125 125),Z6540,(R (R (R Z1515 u77 77) u89 89) u125 125),(R (R (R Z1515 u77 77) u89 89) u125 125)⟩,⟨(R u112 Z2280 112),(R Z7341 u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3528⟩,⟨⟨Z680,Z5801,Z680,Z680⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6973,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2476 112),(R Z7446 u77 77),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z4632⟩,⟨⟨(R u83 (R u68 Z1023 68) 83),Z6123,(R u83 (R u68 Z1023 68) 83),(R u83 (R u68 Z1023 68) 83)⟩,⟨Z1955,Z7087,Z1955,Z1955⟩,⟨(R Z2836 u115 115),Z7650,(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z5100⟩⟩,⟨⟨⟨(R u68 (R Z190 u67 67) 68),Z5396,(R u68 (R Z190 u67 67) 68),(R u68 (R Z190 u67 67) 68)⟩,⟨Z1330,(R Z6334 u77 77),Z1330,Z1330⟩,⟨Z2167,(R Z7238 u89 89),Z2167,Z2167⟩,(R u118 Z3202 118)⟩,⟨⟨Z459,Z5671,Z459,Z459⟩,⟨(R u96 Z1556 96),Z6616,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2343 u77 77),(R Z7363 u75 75),(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3658⟩,⟨⟨Z739,Z5849,Z739,Z739⟩,⟨Z1796,Z7005,Z1796,Z1796⟩,⟨Z2646,(R Z7471 u77 77),Z2646,Z2646⟩,Z4827⟩,⟨⟨(R Z1094 u81 81),Z6164,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z2004,(R Z7120 u89 89),Z2004,Z2004⟩,⟨Z2958,(R Z7689 u89 89),Z2958,Z2958⟩,Z5143⟩⟩,⟨⟨⟨Z275,Z5502,Z275,Z275⟩,⟨(R u83 Z1395 83),Z6396,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2202,Z7276,Z2202,Z2202⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z506,Z5727,Z506,Z506⟩,⟨(R u96 Z1605 96),Z6892,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2377 112),(R Z7392 u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3826⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5879,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u68 Z1853 68),Z7046,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z7514 u89 89),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,Z4900⟩,⟨⟨(R u118 Z1140 118),Z6220,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2028,Z7145,Z2028,Z2028⟩,⟨(R Z2997 u114 114),Z7737,(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z5197⟩⟩,⟨⟨⟨Z299,Z5562,Z299,Z299⟩,⟨(R u96 Z1452 96),Z6488,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2238 u75 75),(R Z7310 u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3436⟩,⟨⟨(R Z591 u4 4),Z5760,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1649 96),(R Z6925 u75 75),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2431 112),(R Z7426 u77 77),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3876⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z6062,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1905,(R Z7066 u75 75),Z1905,Z1905⟩,⟨(R u118 (R Z2786 u114 114) 118),Z7542,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,Z5053⟩,⟨⟨(R u83 Z1192 83),(R Z6266 u75 75),(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨(R u112 Z2074 112),(R (R Z7177 u75 75) u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3038,Z5263⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5272,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1212 32),(R Z6283 u75 75),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z7182 u75 75),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,(R Z3049 u115 115)⟩,⟨⟨Z309,Z5575,Z309,Z309⟩,⟨(R u61 Z1475 61),(R Z6504 u89 89),(R u61 Z1475 61),(R u61 Z1475 61)⟩,⟨(R u48 Z2248 48),(R Z7316 u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3454⟩,⟨⟨Z622,Z5776,Z622,Z622⟩,⟨(R u96 Z1654 96),(R Z6934 u77 77),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2436 112),(R Z7432 u77 77),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3884⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z6088,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1919,(R Z7073 u77 77),Z1919,Z1919⟩,⟨Z2807,(R Z7633 u89 89),Z2807,Z2807⟩,Z5062⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z5368,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z6312 u77 77),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2138,Z7207,Z2138,Z2138⟩,(R u61 Z3115 61)⟩,⟨⟨(R Z351 u67 67),Z5631,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1522 32),Z6558,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,(R (R Z7347 u75 75) u89 89),Z2295,Z2295⟩,Z3564⟩,⟨⟨Z697,Z5816,Z697,Z697⟩,⟨Z1753,(R Z6985 u89 89),Z1753,Z1753⟩,⟨(R u112 Z2481 112),(R Z7454 u77 77),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z4751⟩,⟨⟨Z1044,Z6134,Z1044,Z1044⟩,⟨Z1968,(R Z7107 u89 89),Z1968,Z1968⟩,⟨Z2847,Z7658,Z2847,Z2847⟩,Z5118⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5413,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1353,(R Z6342 u77 77),Z1353,Z1353⟩,⟨Z2176,Z7248,Z2176,Z2176⟩,(R u61 Z3225 61)⟩,⟨⟨Z486,Z5704,Z486,Z486⟩,⟨(R u96 Z1561 96),Z6644,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2349 48),(R Z7371 u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3708⟩,⟨⟨Z748,Z5862,Z748,Z748⟩,⟨Z1821,Z7016,Z1821,Z1821⟩,⟨Z2671,(R Z7483 u77 77),Z2671,Z2671⟩,Z4852⟩,⟨⟨(R Z1119 u54 54),Z6186,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z2015,(R Z7126 u89 89),Z2015,Z2015⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7698 u89 89),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,Z5160⟩⟩,⟨⟨⟨Z283,Z5537,Z283,Z283⟩,⟨(R u32 Z1425 32),Z6456,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2209,(R (R (R Z7296 u75 75) u77 77) u89 89),Z2209,Z2209⟩,Z3335⟩,⟨⟨(R u3 Z517 3),Z5738,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u32 Z1632 32),Z6899,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2388 112),(R Z7401 u77 77),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3831⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u146 146),Z6030,(R (R (R Z904 u2 2) u17 17) u146 146),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨(R u68 Z1860 68),(R (R Z7053 u75 75) u77 77),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u118 Z2764 118),Z7523,(R u118 Z2764 118),(R u118 Z2764 118)⟩,Z4926⟩,⟨⟨Z1163,(R (R Z6236 u75 75) u77 77),Z1163,Z1163⟩,⟨(R u48 Z2045 48),Z7155,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3018,Z7750,Z3018,Z3018⟩,Z5230⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5298,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u32 Z1219 32),(R Z6287 u75 75),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2113,(R Z7190 u77 77),Z2113,Z2113⟩,Z3054⟩,⟨⟨(R u3 Z319 3),Z5581,(R u3 Z319 3),(R u3 Z319 3)⟩,⟨(R u61 Z1482 61),(R Z6522 u89 89),(R u61 Z1482 61),(R u61 Z1482 61)⟩,⟨(R u48 Z2259 48),(R Z7333 u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3462⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5784,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1658 96),(R Z6938 u77 77),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2462 48),(R (R Z7437 u77 77) u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z4148⟩,⟨⟨(R Z1015 u4 4),Z6101,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1924,(R Z7078 u77 77),Z1924,Z1924⟩,⟨Z2821,(R Z7637 u89 89),Z2821,Z2821⟩,Z5070⟩⟩,⟨⟨⟨(R u68 Z183 68),Z5372,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨Z1312,(R Z6322 u77 77),Z1312,Z1312⟩,⟨Z2146,Z7228,Z2146,Z2146⟩,(R (R u61 (R (R Z3130 u53 53) u57 57) 61) u189 189)⟩,⟨⟨(R Z378 u4 4),Z5646,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u32 Z1532 32),Z6576,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u61 Z2312 61),(R Z7353 u75 75),(R u61 Z2312 61),(R u61 Z2312 61)⟩,Z3617⟩,⟨⟨(R Z721 u77 77),Z5830,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R Z1762 u114 114),Z6992,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u112 Z2485 112),(R Z7461 u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z4763⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z6148,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1977,Z7111,Z1977,Z1977⟩,⟨(R u118 Z2870 118),Z7665,(R u118 Z2870 118),(R u118 Z2870 118)⟩,Z5133⟩⟩,⟨⟨⟨(R Z244 u77 77),Z5417,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1357 u89 89),Z6366,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2182,Z7262,Z2182,Z2182⟩,(R Z3261 u125 125)⟩,⟨⟨Z492,Z5713,Z492,Z492⟩,⟨(R u32 Z1580 32),Z6692,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2360 48),(R Z7377 u75 75),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3758⟩,⟨⟨(R Z774 u77 77),Z5866,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R Z1844 u4 4),(R Z7037 u75 75),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R (R Z2675 u114 114) u115 115),Z7502,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z4857⟩,⟨⟨Z1127,Z6194,Z1127,Z1127⟩,⟨Z2020,Z7134,Z2020,Z2020⟩,⟨Z2984,(R Z7705 u89 89),Z2984,Z2984⟩,Z5173⟩⟩,⟨⟨⟨Z292,Z5541,Z292,Z292⟩,⟨(R u32 Z1432 32),Z6465,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2223,(R (R Z7300 u75 75) u77 77),Z2223,Z2223⟩,Z3393⟩,⟨⟨(R u3 Z529 3),Z5745,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u32 Z1640 32),Z6913,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2405 48),(R Z7405 u77 77),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3861⟩,⟨⟨Z920,(R Z6038 u75 75),Z920,Z920⟩,⟨Z1871,(R Z7058 u75 75),Z1871,Z1871⟩,⟨(R u118 Z2775 118),Z7531,(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z5001⟩,⟨⟨(R u83 Z1180 83),(R Z6246 u75 75),(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R u112 Z2058 112),Z7161,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7780,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,Z5253⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5306,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z1235 96),(R Z6295 u77 77),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2125,(R Z7194 u77 77),Z2125,Z2125⟩,Z3078⟩,⟨⟨Z336,Z5586,Z336,Z336⟩,⟨(R u61 Z1486 61),Z6535,(R u61 Z1486 61),(R u61 Z1486 61)⟩,⟨(R u112 Z2273 112),(R Z7337 u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3512⟩,⟨⟨Z677,Z5788,Z677,Z677⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6943 u77 77),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2473 112),(R (R Z7442 u77 77) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z4404⟩,⟨⟨(R u83 Z1019 83),(R Z6110 u77 77),(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨(R Z1948 u54 54),(R Z7084 u89 89),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2829,Z7643,Z2829,Z2829⟩,Z5083⟩⟩,⟨⟨⟨(R u68 Z187 68),Z5389,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1324,(R Z6327 u77 77),Z1324,Z1324⟩,⟨Z2159,Z7234,Z2159,Z2159⟩,(R u61 Z3165 61)⟩,⟨⟨Z403,Z5658,Z403,Z403⟩,⟨(R u96 Z1546 96),Z6596,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2326,(R Z7359 u75 75),Z2326,Z2326⟩,Z3653⟩,⟨⟨Z736,Z5834,Z736,Z736⟩,⟨(R u3 Z1774 3),Z6999,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R Z7466 u77 77),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩,Z4802⟩,⟨⟨(R Z1090 u81 81),Z6161,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1993,Z7116,Z1993,Z1993⟩,⟨(R u113 Z2933 113),Z7676,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z5140⟩⟩,⟨⟨⟨Z263,Z5483,Z263,Z263⟩,⟨Z1364,Z6380,Z1364,Z1364⟩,⟨Z2188,Z7270,Z2188,Z2188⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z501,Z5718,Z501,Z501⟩,⟨(R u96 Z1600 96),(R Z6886 u77 77),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2364 48),(R Z7384 u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3762⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5870,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u68 Z1848 68),(R Z7042 u89 89),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2679 u115 115),Z7510,(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z4882⟩,⟨⟨(R u118 Z1134 118),Z6200,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2025,Z7141,Z2025,Z2025⟩,⟨(R Z2993 u114 114),(R Z7714 u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z5186⟩⟩,⟨⟨⟨Z296,Z5550,Z296,Z296⟩,⟨(R u96 Z1446 96),Z6480,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2232,(R (R Z7305 u75 75) u77 77),Z2232,Z2232⟩,Z3399⟩,⟨⟨(R Z586 u4 4),Z5750,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u96 Z1646 96),(R (R Z6921 u75 75) u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2411 48),(R (R Z7423 u77 77) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3873⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6048,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z7062 u75 75),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u118 (R Z2782 u114 114) 118),Z7537,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩,Z5011⟩,⟨⟨(R u83 Z1187 83),(R Z6254 u75 75),(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨(R u112 Z2067 112),(R (R Z7173 u75 75) u77 77),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3032,Z5260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5336,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u96 Z1245 96),(R Z6304 u77 77),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2133,(R Z7199 u77 77),Z2133,Z2133⟩,Z3103⟩,⟨⟨Z346,Z5602,Z346,Z346⟩,⟨(R (R Z1516 u77 77) u125 125),Z6542,(R (R Z1516 u77 77) u125 125),(R (R Z1516 u77 77) u125 125)⟩,⟨(R u112 Z2281 112),(R (R Z7343 u75 75) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3531⟩,⟨⟨Z690,Z5809,Z690,Z690⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z6975,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2477 112),(R Z7449 u77 77),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z4720⟩,⟨⟨(R u83 Z1024 83),Z6124,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨(R u118 Z1956 118),Z7088,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R Z2838 u115 115),Z7652,(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z5101⟩⟩,⟨⟨⟨(R u68 (R Z191 u67 67) 68),Z5404,(R u68 (R Z191 u67 67) 68),(R u68 (R Z191 u67 67) 68)⟩,⟨Z1333,(R Z6335 u77 77),Z1333,Z1333⟩,⟨Z2168,(R Z7239 u89 89),Z2168,Z2168⟩,(R u118 Z3204 118)⟩,⟨⟨Z471,Z5692,Z471,Z471⟩,⟨(R u96 Z1557 96),Z6620,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R (R Z2344 u77 77) u125 125),(R Z7366 u75 75),(R (R Z2344 u77 77) u125 125),(R (R Z2344 u77 77) u125 125)⟩,Z3660⟩,⟨⟨Z740,Z5852,Z740,Z740⟩,⟨(R (R Z1814 u67 67) u115 115),Z7009,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z2647,(R Z7472 u77 77),Z2647,Z2647⟩,Z4831⟩,⟨⟨Z1095,(R Z6170 u75 75),Z1095,Z1095⟩,⟨Z2007,(R Z7121 u89 89),Z2007,Z2007⟩,⟨Z2959,(R Z7690 u89 89),Z2959,Z2959⟩,Z5144⟩⟩,⟨⟨⟨Z276,Z5505,Z276,Z276⟩,⟨(R u83 Z1404 83),(R Z6449 u89 89),(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2203,Z7280,Z2203,Z2203⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z508,Z5728,Z508,Z508⟩,⟨(R u96 Z1606 96),Z6893,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2378 112),(R Z7393 u75 75),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3827⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z5895 u77 77),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u68 Z1854 68),Z7047,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2719 113),(R Z7515 u89 89),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4903⟩,⟨⟨(R u118 Z1141 118),Z6222,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2029,Z7148,Z2029,Z2029⟩,⟨(R Z2998 u114 114),Z7739,(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z5203⟩⟩,⟨⟨⟨Z300,Z5563,Z300,Z300⟩,⟨(R u96 Z1457 96),(R Z6494 u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2239 u75 75),(R Z7311 u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3437⟩,⟨⟨(R u68 Z605 68),Z5764,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u96 Z1650 96),(R Z6928 u75 75),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2432 112),(R Z7427 u77 77),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3878⟩,⟨⟨(R u83 Z967 83),Z6064,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1906,(R Z7068 u77 77),Z1906,Z1906⟩,⟨Z2787,Z7543,Z2787,Z2787⟩,Z5056⟩,⟨⟨(R u83 Z1193 83),(R Z6272 u75 75),(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z2083,(R Z7178 u75 75),Z2083,Z2083⟩,Z3041,Z5264⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25598 ok25598)
