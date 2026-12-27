import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s31787 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774708756306296856) (lf 57349) (lf 57349)) (node (lf 26940786663433) (lf 7379409277394614468624) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928551661581) (lf 111059801817096) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980582613) (lf 1062931982679687190) (lf 16980582613) (lf 16980582613))) (node (node (lf 42333143965709) (lf 963877533244899358) (lf 42333143965709) (lf 42333143965709)) (node (lf 3691421747) (lf 7895963154052764991516) (lf 3691421747) (lf 3691421747)) (node (lf 14564368595) (lf 9395650572) (lf 14564368595) (lf 14564368595)) (node (lf 1056881) (lf 14093533220) (lf 1056881) (lf 1056881))) (node (node (lf 10182981059645284720644) (lf 1135002774548742190) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 4094124085) (lf 7379517380278345973806) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825608357357895706) (lf 130851414065166) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326245) (lf 115461874925636) (lf 3326245) (lf 3326245))) (node (node (lf 1286173) (lf 927853684363739212) (lf 1286173) (lf 1286173)) (node (lf 46734143692805) (lf 630578717978099720) (lf 46734143692805) (lf 46734143692805)) (node (lf 136905372803273) (lf 891794094777843732) (lf 136905372803273) (lf 136905372803273)) (node (lf 3178857) (lf 130849803452466) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4630618117) (lf 981874339165716504) (lf 4630618117) (lf 4630618117)) (node (lf 59927477723173) (lf 7379517363785671557136) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535523139655) (lf 7748515291257270468616) (lf 44535523139655) (lf 44535523139655)) (node (lf 69826975031351) (lf 1044917584841736214) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 918828892453707914) (lf 900827139132686376) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 65425170161715) (lf 7379517371482252951582) (lf 65425170161715) (lf 65425170161715)) (node (lf 1761367) (lf 8707745985290935238668) (lf 1761367) (lf 1761367)) (node (lf 3514795) (lf 945864778902454308) (lf 3514795) (lf 3514795))) (node (node (lf 10256777031044749778950) (lf 1080962877555081268) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 16980091061) (lf 8855365006862502707272) (lf 16980091061) (lf 16980091061)) (node (lf 1810525) (lf 7748524301755060109326) (lf 1810525) (lf 1810525)) (node (lf 3359035) (lf 130855440597066) (lf 3359035) (lf 3359035))) (node (node (lf 8117288054694580748428) (lf 1117005968225271886) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 963883583378350274) (lf 8559928836122088685576) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 68727060930605) (lf 8781541973183208931348) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408249) (lf 1126007667170394180) (lf 3408249) (lf 3408249)))) (node (node (node (lf 40133852274697) (lf 900827138327379996) (lf 40133852274697) (lf 40133852274697)) (node (lf 105015105872015) (lf 7895963151853741735960) (lf 105015105872015) (lf 105015105872015)) (node (lf 130855776895118) (lf 1044909888260341768) (lf 130855776895118) (lf 130855776895118)) (node (lf 140204713140443) (lf 10335174682) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 783713206245908618) (lf 810742501865848876) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3825655849) (lf 7379517376979811090472) (lf 3825655849) (lf 3825655849)) (node (lf 1777753) (lf 7748299121773691174926) (lf 1777753) (lf 1777753)) (node (lf 3490065) (lf 882796790993535014) (lf 3490065) (lf 3490065))) (node (node (lf 84628054252200188107210760) (lf 1135007172595253302) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325103) (lf 675618011645919246) (lf 12819325103) (lf 12819325103)) (node (lf 16980353237) (lf 675621311321653268) (lf 16980353237) (lf 16980353237)) (node (lf 3227975) (lf 137454926381166) (lf 3227975) (lf 3227975))) (node (node (lf 720663361889681550) (lf 1117010366271782998) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 128107668906183) (lf 6124994647185017716744) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129856700463) (lf 84672461881366) (lf 62129856700463) (lf 62129856700463)) (node (lf 3383707) (lf 1126010965705277514) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1812045835) (lf 1144003926019784732) (lf 1812045835) (lf 1812045835)) (node (lf 7583703085) (lf 7822320290746845429784) (lf 7583703085) (lf 7583703085)) (node (lf 6107619411) (lf 9224038646573628030988) (lf 6107619411) (lf 6107619411)) (node (lf 16980484285) (lf 882790197279359002) (lf 16980484285) (lf 16980484285))) (node (node (lf 792721505079378056) (lf 1116987276527599660) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 12416524441) (lf 9371900844932887904296) (lf 12416524441) (lf 12416524441)) (node (lf 16711885013) (lf 9529753614) (lf 16711885013) (lf 16711885013)) (node (lf 3277083) (lf 8781695105466144456742) (lf 3277083) (lf 3277083))) (node (node (lf 50029859676187) (lf 1144016570873266234) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564849) (lf 966689) (lf 1564849) (lf 1564849)) (node (lf 106390194915959185433296928) (lf 81371779596308) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490127) (lf 945866977925742642) (lf 3490127) (lf 3490127))) (node (node (lf 1315079681447600132) (lf 1144052854756982908) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1486237360156401674) (lf 882780298319003656) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 111225898279995991730552880) (lf 747680009434742806) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 900809545336029200)))) (node (node (node (node (lf 1204363) (lf 878300893584719896) (lf 1204363) (lf 1204363)) (node (lf 89464347826477860678565896) (lf 7600815242275805528080) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 112713566560397) (lf 130851011411976) (lf 112713566560397) (lf 112713566560397)) (node (lf 16913465556) (lf 7748515298953851863062) (lf 16913465556) (lf 16913465556))) (node (node (lf 81000834017446539126980612) (lf 1134996726899245086) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538661834789) (lf 7896107269240841109532) (lf 33538661834789) (lf 33538661834789)) (node (lf 121510330785941) (lf 115458116829196) (lf 121510330785941) (lf 121510330785941)) (node (lf 2105585) (lf 966692) (lf 2105585) (lf 2105585))) (node (node (lf 117110136316053) (lf 837768497676632116) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094074925) (lf 8855337970971087274030) (lf 4094074925) (lf 4094074925)) (node (lf 138003542139083) (lf 891790796242960398) (lf 138003542139083) (lf 138003542139083)) (node (lf 3260711) (lf 13154304068) (lf 3260711) (lf 3260711))) (node (node (lf 85837127663781805736280084) (lf 963882483530252364) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 954875284611965122) (lf 8559919828922833928200) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 136355549880520) (lf 1071938082557018132) (lf 136355549880520) (lf 136355549880520)) (node (lf 3309933) (lf 7748524331441874059332) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1006706695) (lf 1135014318682636312) (lf 1006706695) (lf 1006706695)) (node (lf 130304812884109) (lf 8855337954478412857360) (lf 130304812884109) (lf 130304812884109)) (node (lf 43435743043599) (lf 7748524298456525225992) (lf 43435743043599) (lf 43435743043599)) (node (lf 13872528070709319761976) (lf 1071939182606008342) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 43433863553039) (lf 954855490918711336) (lf 43433863553039) (lf 43433863553039)) (node (lf 34638307581975) (lf 8855337962174994251806) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426781003799) (lf 7748542315054057996300) (lf 65426781003799) (lf 65426781003799)) (node (lf 3326217) (lf 1062960569982205988) (lf 3326217) (lf 3326217))) (node (node (lf 118208171548823) (lf 837769597188259894) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564735) (lf 9371900862525073948744) (lf 1564735) (lf 1564735)) (node (lf 6241869853) (lf 8560235084195285319694) (lf 6241869853) (lf 6241869853)) (node (lf 3408193) (lf 129756465823826) (lf 3408193) (lf 3408193))) (node (node (lf 1302559) (lf 963886879429279828) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 666607514057605128) (lf 1646665) (lf 1646665)) (node (lf 139104396091627) (lf 8707773011286746021908) (lf 139104396091627) (lf 139104396091627)) (node (lf 3506553) (lf 8560235114981610897478) (lf 3506553) (lf 3506553)))) (node (node (node (lf 79791760605869319544422404) (lf 927848736091652124) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 855780697969049742) (lf 6715398552731947221016) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436465225) (lf 7453124193896525578252) (lf 5436465225) (lf 5436465225)) (node (lf 1144052860663447770) (lf 115459056353306) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 1187857) (lf 900814494413422636) (lf 1187857) (lf 1187857)) (node (lf 3825639449) (lf 7600959370658021179432) (lf 3825639449) (lf 3825639449)) (node (lf 5973401625) (lf 9224038647673139658766) (lf 5973401625) (lf 5973401625)) (node (lf 3293461) (lf 1071947978161668134) (lf 3293461) (lf 3293461))) (node (node (lf 119307280507029) (lf 900827140340645946) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819292319) (lf 882787998994300950) (lf 12819292319) (lf 12819292319)) (node (lf 16980353181) (lf 7748308132271480815636) (lf 16980353181) (lf 16980353181)) (node (lf 3424585) (lf 945863679390810162) (lf 3424585) (lf 3424585))) (node (node (lf 270367) (lf 1144031966183538774) (lf 270367) (lf 270367)) (node (lf 119310502109321) (lf 7305586267904576503816) (lf 119310502109321) (lf 119310502109321)) (node (lf 140203907735759) (lf 10066624534) (lf 140203907735759) (lf 140203907735759)) (node (lf 3506559) (lf 1126015363751788626) (lf 3506559) (lf 3506559)))) (node (node (node (lf 5033385995) (lf 810737553727979550) (lf 5033385995) (lf 5033385995)) (node (lf 11879702701) (lf 9371846792941266337816) (lf 11879702701) (lf 11879702701)) (node (lf 963886882651390098) (lf 675616917838544908) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 115457138711704186634747966) (lf 8560181047596826542106) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 14161191059) (lf 819750800632234030) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 9298239969427482083368) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 78073244712974) (lf 16711884953) (lf 16711884953)) (node (lf 3473693) (lf 1125991174495977510) (lf 3473693) (lf 3473693))) (node (node (lf 50031738740763) (lf 954873083104755784) (lf 50031738740763) (lf 50031738740763)) (node (lf 2105533) (lf 16778215457) (lf 2105533) (lf 2105533)) (node (lf 1925283) (lf 747678909923115028) (lf 1925283) (lf 1925283)) (node (lf 3359063) (lf 111058593857586) (lf 3359063) (lf 3359063))) (node (node (lf 1324083581899038726) (lf 6346364587667236257808) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 8043708269824413548682) (lf 74774709829640) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507057856689) (lf 111060741341206) (lf 132507057856689) (lf 132507057856689)) (lf 927831143100301328)))) (node (node (node (node (lf 1597587) (lf 900809545872900120) (lf 1597587) (lf 1597587)) (node (lf 828759099802173576) (lf 9371702673355143708688) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 130306960629957) (lf 891787497708077064) (lf 130306960629957) (lf 130306960629957)) (node (lf 16913170612) (lf 8560181045397803286550) (lf 16913170612) (lf 16913170612))) (node (node (lf 112710479093899) (lf 783718705078321192) (lf 112710479093899) (lf 112710479093899)) (node (lf 11363464596172608667668) (lf 9298077833243826683932) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14564368581) (lf 137448349712396) (lf 14564368581) (lf 14564368581)) (node (lf 3227907) (lf 111055640870948) (lf 3227907) (lf 3227907))) (node (node (lf 954862087250813074) (lf 918841538447507508) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8389107757) (lf 7527091336166825705524) (lf 8389107757) (lf 8389107757)) (node (lf 120410684874907) (lf 1062927584633176078) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457325) (lf 127556637229126) (lf 3457325) (lf 3457325))) (node (node (lf 103914386186389) (lf 1117004868713644108) (lf 103914386186389) (lf 103914386186389)) (node (lf 1630279) (lf 5534662808028219293704) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 7453367392674450538516) (lf 16040960235) (lf 16040960235)) (node (lf 3309935) (lf 8707773037675025088580) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1543626759) (lf 756694358065217564) (lf 1543626759) (lf 1543626759)) (node (lf 129754989961356) (lf 7379400274593406222360) (lf 129754989961356) (lf 129754989961356)) (node (lf 100949364644900102929465358) (lf 8707773004689676255240) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1153058409375531192) (lf 945840589646364698) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 43433863667727) (lf 981877088682983464) (lf 43433863667727) (lf 43433863667727)) (node (lf 93696104730989123407757334) (lf 7895981175048344272936) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748167) (lf 1062926485793112076) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326221) (lf 1071984262045827108) (lf 3326221) (lf 3326221))) (node (node (lf 819742003801809042) (lf 918841538581725238) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8523341883) (lf 8855392031758801862734) (lf 8523341883) (lf 8523341883)) (node (lf 8389369933) (lf 8781695092272004923406) (lf 8389369933) (lf 8389369933)) (node (lf 3522881) (lf 129757942218856) (lf 3522881) (lf 3522881))) (node (node (lf 86441664369572614550798358) (lf 1080980469741125716) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 40136939708425) (lf 7231790284410349322248) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127393965) (lf 8781596016378737475604) (lf 139104127393965) (lf 139104127393965)) (node (lf 3375485) (lf 1062958371630317638) (lf 3375485) (lf 3375485)))) (node (node (node (lf 110512261243017) (lf 963877533110681628) (lf 110512261243017) (lf 110512261243017)) (node (lf 1071961176664227982) (lf 6715425574329711493144) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583965261) (lf 6124985642184786214924) (lf 7583965261) (lf 7583965261)) (node (lf 14020102025499227553884) (lf 10335731738) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 82209907429036952849072136) (lf 927836092177694764) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639513) (lf 9298059825442386935848) (lf 8120639513) (lf 8120639513)) (node (lf 8120901705) (lf 7453160223793056235534) (lf 8120901705) (lf 8120901705)) (node (lf 3326231) (lf 882796794349125670) (lf 3326231) (lf 3326231))) (node (node (lf 119307280490633) (lf 954865386523361338) (lf 119307280490633) (lf 119307280490633)) (node (lf 17114325151) (lf 409633) (lf 17114325151) (lf 17114325151)) (node (lf 8523604059) (lf 693635708891643924) (lf 8523604059) (lf 8523604059)) (node (lf 3195211) (lf 107760058925106) (lf 3195211) (lf 3195211))) (node (node (lf 1319071) (lf 1144034163059310682) (lf 1319071) (lf 1319071)) (node (lf 972888033719779464) (lf 8707538817509052563464) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1144046262788374734) (lf 1044917583901655062) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 734173610343907344))) (node (node (node (lf 10403045515) (lf 900809546275553310) (lf 10403045515) (lf 10403045515)) (node (lf 11879686313) (lf 8855392002071987912728) (lf 11879686313) (lf 11879686313)) (node (lf 48933972369477) (lf 7748326142271943819276) (lf 48933972369477) (lf 48933972369477)) (node (lf 140204578824383) (lf 1125984577426210842) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 945840594210685075) (lf 918829992434565166) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 11585104751533025091610) (lf 7379517379178834346028) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 67626341195859) (lf 747675611388231694) (lf 67626341195859) (lf 67626341195859)) (node (lf 3473695) (lf 14093533234) (lf 3473695) (lf 3473695))) (node (node (lf 120407194837147) (lf 981894680869027912) (lf 120407194837147) (lf 120407194837147)) (node (lf 9445588753034933305504) (lf 115456640434209) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 66528037642313) (lf 111060607123476) (lf 66528037642313) (lf 66528037642313)) (node (lf 3318163) (lf 1071972167417741362) (lf 3318163) (lf 3318163))) (node (node (lf 95668787273890) (lf 7379382255796850196496) (lf 95668787273890) (lf 95668787273890)) (node (lf 1679437) (lf 7748380183268449107976) (lf 1679437) (lf 1679437)) (node (lf 1153054011597586608) (lf 130851950936086) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 981874338628845584)))) (node (node (node (node (lf 2483101701) (lf 927831143637172248) (lf 2483101701) (lf 2483101701)) (node (lf 1044936280432255112) (lf 7527055287578597376016) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 990904631520952460) (lf 1062924286098292744) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69827109511255) (lf 8560199059796312801302) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 112711552966797) (lf 878301994170105896) (lf 112711552966797) (lf 112711552966797)) (node (lf 1499191) (lf 8855401011470265925660) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 1062926485121548300) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326211) (lf 7919255588) (lf 3326211) (lf 3326211))) (node (node (lf 47830836387863) (lf 963869287243235380) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107357) (lf 9371846809433940754486) (lf 12685107357) (lf 12685107357)) (node (lf 990912328639266970) (lf 7305793436785970806798) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3391797) (lf 137452242026566) (lf 3391797) (lf 3391797))) (node (node (lf 121506572181645) (lf 963883580894396494) (lf 121506572181645) (lf 121506572181645)) (node (lf 1468216364308684806) (lf 639585917232857096) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 16040943819) (lf 882786898744475668) (lf 16040943819) (lf 16040943819)) (node (lf 3506545) (lf 945863681806843972) (lf 3506545) (lf 3506545)))) (node (node (node (lf 4764917767) (lf 810737553593761820) (lf 4764917767) (lf 4764917767)) (node (lf 61026049777679) (lf 6715371531134182948888) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532717199) (lf 8781596009781667708936) (lf 131405532717199) (lf 131405532717199)) (node (lf 69827377979451) (lf 7453232287984164061210) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 96217938927759) (lf 1134999476013858856) (lf 96217938927759) (lf 96217938927759)) (node (lf 101167352037526) (lf 7379508369780556333096) (lf 101167352037526) (lf 101167352037526)) (node (lf 118761685926086) (lf 666610813532012558) (lf 118761685926086) (lf 118761685926086)) (node (lf 3375377) (lf 11140481062) (lf 3375377) (lf 3375377))) (node (node (lf 1253401) (lf 963870386754863158) (lf 1253401) (lf 1253401)) (node (lf 4228243487) (lf 9298239994716249522262) (lf 4228243487) (lf 4228243487)) (node (lf 14832853197) (lf 9224443971639603740686) (lf 14832853197) (lf 14832853197)) (node (lf 3293509) (lf 130857722298476) (lf 3293509) (lf 3293509))) (node (node (lf 105014032031895) (lf 1144030864524427348) (lf 105014032031895) (lf 105014032031895)) (node (lf 99135754527527676485877768) (lf 8559955857719852957704) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1135037413930401964) (lf 1062930883839623188) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3473789) (lf 8707809069770579001418) (lf 3473789) (lf 3473789)))) (node (node (node (lf 109962438312073) (lf 1080971123422527516) (lf 109962438312073) (lf 109962438312073)) (node (lf 3288719377) (lf 7896026202248525037592) (lf 3288719377) (lf 3288719377)) (node (lf 7583965201) (lf 7453151215494289850380) (lf 7583965201) (lf 7583965201)) (node (lf 16980599021) (lf 84670314594330) (lf 16980599021) (lf 16980599021))) (node (node (lf 97316511015049) (lf 963877534184423468) (lf 97316511015049) (lf 97316511015049)) (node (lf 16711622839) (lf 8855364989270316662824) (lf 16711622839) (lf 16711622839)) (node (lf 14564384969) (lf 9224047654872394416142) (lf 14564384969) (lf 14564384969)) (node (lf 3473689) (lf 7748542329347709157414) (lf 3473689) (lf 3473689))) (node (node (lf 7969822190145161576584) (lf 1080966176089964602) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1056817) (lf 13154394180) (lf 1056817) (lf 1056817)) (node (lf 6376054815) (lf 81367216193556) (lf 6376054815) (lf 6376054815)) (node (lf 3391821) (lf 1044943972181000242) (lf 3391821) (lf 3391821))) (node (node (lf 1368227) (lf 1135039060579942512) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 8559982879317617229832) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 7231871356900223533078) (lf 1974385) (lf 1974385)) (lf 783715955024183312))) (node (node (node (lf 1155085) (lf 927831144039825438) (lf 1155085) (lf 1155085)) (node (lf 16174686377) (lf 9372062965723380514840) (lf 16174686377) (lf 16174686377)) (node (lf 102762089264516544363790356) (lf 882782497342259212) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140754603065534) (lf 91267384262692) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 46731190542357) (lf 963865988708352046) (lf 46731190542357) (lf 46731190542357)) (node (lf 137451705696443) (lf 7527172396562072010796) (lf 137451705696443) (lf 137451705696443)) (node (lf 67626072694811) (lf 111060204470286) (lf 67626072694811) (lf 67626072694811)) (node (lf 3195173) (lf 966706) (lf 3195173) (lf 3195173))) (node (node (lf 6862900449933387776138) (lf 1135017068199903304) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1728707) (lf 5534653800828964536328) (lf 1728707) (lf 1728707)) (node (lf 1621361844068098120) (lf 130851816718356) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3473761) (lf 127551268519986) (lf 3473761) (lf 3473761))) (node (node (lf 26940786663461) (lf 7895891089861657165840) (lf 26940786663461) (lf 26940786663461)) (node (lf 42336231399437) (lf 9224119709167897591816) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007699) (lf 891795194289471510) (lf 1007699) (lf 1007699)) (lf 734172511369134104))))) (node (node (node (node (node (lf 90117) (lf 878296495538143256) (lf 90117) (lf 90117)) (node (lf 31338833174537) (lf 6641584550441164013584) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344827939109294114897932) (lf 115457848393736) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16980582581) (lf 1071939182068645910) (lf 16980582581) (lf 16980582581))) (node (node (lf 42334217707533) (lf 981874339568369694) (lf 42334217707533) (lf 42334217707533)) (node (lf 3959873587) (lf 9297915703657241051164) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530389) (lf 107761535320076) (lf 119311307530389) (lf 119311307530389)) (node (lf 2105599) (lf 15570108452) (lf 2105599) (lf 2105599))) (node (node (lf 10182981059645553156100) (lf 1144009973803499566) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 4094124077) (lf 7822239238048180518958) (lf 4094124077) (lf 4094124077)) (node (lf 121510733439179) (lf 9530425358) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162407) (lf 127556503011396) (lf 3162407) (lf 3162407))) (node (node (lf 15944730714125) (lf 954875282128011340) (lf 15944730714125) (lf 15944730714125)) (node (lf 1459208065542299652) (lf 7231754255613330292744) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 136905372803241) (lf 909808493555761172) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211625) (lf 1126030756914511922) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2483200005) (lf 1080953530968047640) (lf 2483200005) (lf 2483200005)) (node (lf 59926403915789) (lf 7600959357463881646096) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523139599) (lf 8560172030501967134728) (lf 44535523139599) (lf 44535523139599)) (node (lf 2039929) (lf 9224416954439885979670) (lf 2039929) (lf 2039929))) (node (node (lf 1171471) (lf 918826693899681832) (lf 1171471) (lf 1171471)) (node (lf 30239992635415) (lf 7600959365160463040542) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106488855) (lf 882782500697964556) (lf 48934106488855) (lf 48934106488855)) (node (lf 3547567) (lf 1044943972181000228) (lf 3547567) (lf 3547567))) (node (node (lf 10256777044238889312262) (lf 1116991674574110772) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12684992669) (lf 7896161336625625464904) (lf 12684992669) (lf 12684992669)) (node (lf 6241869909) (lf 7748542316153569624078) (lf 6241869909) (lf 6241869909)) (node (lf 3391803) (lf 13556957258) (lf 3391803) (lf 3391803))) (node (node (lf 8117414157133615939732) (lf 1135020366734786638) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 113263121064130) (lf 639585921796259848) (lf 113263121064130) (lf 113263121064130)) (node (lf 62129722466349) (lf 891794097999233044) (lf 62129722466349) (lf 62129722466349)) (node (lf 3424633) (lf 7748542346939895201862) (lf 3424633) (lf 3424633)))) (node (node (node (lf 40134926016521) (lf 918823944650850332) (lf 40134926016521) (lf 40134926016521)) (node (lf 131404458746023) (lf 9371702677753190219800) (lf 131404458746023) (lf 131404458746023)) (node (lf 130855776862350) (lf 1071931486024613896) (lf 130855776862350) (lf 130855776862350)) (node (lf 140204713140411) (lf 107762474844186) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 927828394321764490) (lf 819749701120606252) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3825655833) (lf 7527091329569755938856) (lf 3825655833) (lf 3825655833)) (node (lf 5973401685) (lf 8559955861018387841038) (lf 5973401685) (lf 5973401685)) (node (lf 3522833) (lf 891803990382493734) (lf 3522833) (lf 3522833))) (node (node (lf 84628054252200188107194376) (lf 1135014320695902262) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325087) (lf 675618018088370190) (lf 12819325087) (lf 12819325087)) (node (lf 14832803997) (lf 7231799298206673846292) (lf 14832803997) (lf 14832803997)) (node (lf 3260743) (lf 16778215542) (lf 3260743) (lf 3260743))) (node (node (lf 855771900802187414) (lf 1135024764781297750) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 119310502125705) (lf 82472499068936) (lf 119310502125705) (lf 119310502125705)) (node (lf 69826438094895) (lf 693636809342795798) (lf 69826438094895) (lf 69826438094895)) (node (lf 3408255) (lf 1044950570190569554) (lf 3408255) (lf 3408255)))) (node (node (node (lf 5033271307) (lf 756694358199435294) (lf 5033271307) (lf 5033271307)) (node (lf 3288670225) (lf 7896107267041817853976) (lf 3288670225) (lf 3288670225)) (node (lf 120410953392339) (lf 82472767504396) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980353213) (lf 9224254827052323602458) (lf 16980353213) (lf 16980353213))) (node (node (lf 792721505079361672) (lf 1135001675037114412) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16711622825) (lf 8855401018067335692328) (lf 16711622825) (lf 16711622825)) (node (lf 14564368537) (lf 78068681310222) (lf 14564368537) (lf 14564368537)) (node (lf 3375389) (lf 1044926380934758438) (lf 3375389) (lf 3375389))) (node (node (lf 50029725442059) (lf 918844286085726280) (lf 50029725442059) (lf 50029725442059)) (node (lf 2105535) (lf 1319030) (lf 2105535) (lf 2105535)) (node (lf 1810649) (lf 747678905359712276) (lf 1810649) (lf 1810649)) (node (lf 3539279) (lf 1044946171204288562) (lf 3539279) (lf 3539279))) (node (node (lf 30239724216359) (lf 1144052856904466556) (lf 30239724216359) (lf 30239724216359)) (node (lf 1486237360290619402) (lf 891787497707962376) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 111225898279994892218925104) (lf 10066739222) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 900827137522073616)))) (node (node (node (node (lf 1335435) (lf 819744752580083736) (lf 1335435) (lf 1335435)) (node (lf 128104447402121) (lf 7822176171160722800656) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306960629963) (lf 9127772168) (lf 130306960629963) (lf 130306960629963)) (node (lf 16913465524) (lf 882787998256103446) (lf 16913465524) (lf 16913465524))) (node (node (lf 81000834017453136196747268) (lf 1135014319085289502) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 29140480991253) (lf 8855337961075482624028) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295916741) (lf 129751768203276) (lf 14295916741) (lf 14295916741)) (node (lf 3162371) (lf 16778215460) (lf 3162371) (lf 3162371))) (node (node (lf 117110136348821) (lf 900818892459933748) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094074909) (lf 9371846805035894243374) (lf 4094074909) (lf 4094074909)) (node (lf 121510733373595) (lf 909805195020877838) (lf 121510733373595) (lf 121510733373595)) (node (lf 3309863) (lf 137452107808836) (lf 3309863) (lf 3309863))) (node (node (lf 85837127663781805736280076) (lf 981896879892283468) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 112163609419970) (lf 8707493781512778776584) (lf 112163609419970) (lf 112163609419970)) (node (lf 136355549880488) (lf 81371779710996) (lf 136355549880488) (lf 136355549880488)) (node (lf 3211631) (lf 8560181070686570725444) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1543577607) (lf 1144003925751349272) (lf 1543577607) (lf 1543577607)) (node (lf 103365905588364) (lf 9371846788543219826704) (lf 103365905588364) (lf 103365905588364)) (node (lf 52232104534031) (lf 8560181037701221892104) (lf 52232104534031) (lf 52232104534031)) (node (lf 16712016089) (lf 1125982378402955286) (lf 16712016089) (lf 16712016089))) (node (node (lf 25840603750411) (lf 954870334661230632) (lf 25840603750411) (lf 25840603750411)) (node (lf 65425170161703) (lf 6715389554328785485864) (lf 65425170161703) (lf 65425170161703)) (node (lf 65426780905495) (lf 8707773006888699510796) (lf 65426780905495) (lf 65426780905495)) (node (lf 3178765) (lf 1126010965704917028) (lf 3178765) (lf 3178765))) (node (node (lf 118209782161559) (lf 900819991971561526) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228341815) (lf 8855401035659521736776) (lf 4228341815) (lf 4228341815)) (node (lf 6241820749) (lf 8781596013080202592270) (lf 6241820749) (lf 6241820749)) (node (lf 3440961) (lf 130855977467986) (lf 3440961) (lf 3440961))) (node (node (lf 17044242358287) (lf 963886881576763476) (lf 17044242358287) (lf 17044242358287)) (node (lf 44535120453701) (lf 6124985639985762959368) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104396091597) (lf 8781559987581718446100) (lf 139104396091597) (lf 139104396091597)) (node (lf 3539321) (lf 945864781318471750) (lf 3539321) (lf 3539321)))) (node (node (node (lf 92919001391241) (lf 954852741669879836) (lf 92919001391241) (lf 92919001391241)) (node (lf 1071961176731410598) (lf 7379481339386699038744) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7583965263) (lf 8781289767206029213708) (lf 7583965263) (lf 7583965263)) (node (lf 1144052860663447738) (lf 127553684439066) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 9346855575561) (lf 900827139401121836) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639541) (lf 7822320299542938452008) (lf 8120639541) (lf 8120639541)) (node (lf 5973385289) (lf 82472901722126) (lf 5973385289) (lf 5973385289)) (node (lf 3211543) (lf 91267384360998) (lf 3211543) (lf 3211543))) (node (node (lf 119307280507017) (lf 918836589504331834) (lf 119307280507017) (lf 119307280507017)) (node (lf 17114325175) (lf 7919140897) (lf 17114325175) (lf 17114325175)) (node (lf 9298154428528259072156) (lf 8559964871516177481748) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3457353) (lf 1044942872669356082) (lf 3457353) (lf 3457353))) (node (node (lf 270365) (lf 1080983768276009050) (lf 270365) (lf 270365)) (node (lf 128106595131529) (lf 7453160220494521352200) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203907735727) (lf 82466727821334) (lf 140203907735727) (lf 140203907735727)) (node (lf 734170311808974864) (lf 1071984262582747240) (lf 734170311808974864) (lf 734170311808974864)))) (node (node (node (lf 9597722763) (lf 819744752982736926) (lf 9597722763) (lf 9597722763)) (node (lf 11879702697) (lf 7822347312344609701912) (lf 11879702697) (lf 11879702697)) (node (lf 981901281160872082) (lf 693631310845132812) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 115457138711704186634616894) (lf 891797396534116378) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10403111059) (lf 837765199141748782) (lf 10403111059) (lf 10403111059)) (node (lf 33539064487963) (lf 7379481350381815316524) (lf 33539064487963) (lf 33539064487963)) (node (lf 9150562459341049888920) (lf 91268994875406) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3490077) (lf 13153894450) (lf 3490077) (lf 3490077))) (node (node (lf 10404368998033204142090) (lf 954873085252239432) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1515697) (lf 7919255585) (lf 1515697) (lf 1515697)) (node (lf 1597603) (lf 9932521492) (lf 1597603) (lf 1597603)) (node (lf 3424599) (lf 1126010965704917042) (lf 3424599) (lf 3424599))) (node (node (lf 1324087979945549830) (lf 6420151563962208682000) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 8634004080183119200394) (lf 747672308289945608) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1153054011731837160) (lf 115458787917846) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 954852740864573456)))) (node (node (node (node (lf 106663500726410) (lf 900827138058944536) (lf 106663500726410) (lf 106663500726410)) (node (lf 1044936280432255142) (lf 6715389541134645952528) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 121509793800333) (lf 909801896485994504) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523817079) (lf 8707754997987748134934) (lf 8523817079) (lf 8523817079))) (node (node (lf 95118293082253) (lf 810740302842593320) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416622741) (lf 8855364982673246896156) (lf 12416622741) (lf 12416622741)) (node (lf 119311307415701) (lf 882782497342373900) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260675) (lf 127550328553508) (lf 3260675) (lf 3260675))) (node (node (lf 954862087519248530) (lf 927840490224205876) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8389107741) (lf 7822239241346715402292) (lf 8389107741) (lf 8389107741)) (node (lf 138003407855771) (lf 1071934784022134798) (lf 138003407855771) (lf 138003407855771)) (node (lf 3359023) (lf 129755660517446) (lf 3359023) (lf 3359023))) (node (node (lf 121506572230805) (lf 1135019267223158860) (lf 121506572230805) (lf 121506572230805)) (node (lf 47834058006599) (lf 639585916293333000) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846266603) (lf 7748515297854340235284) (lf 16846266603) (lf 16846266603)) (node (lf 3441009) (lf 909834884787814468) (lf 3441009) (lf 3441009)))) (node (node (node (lf 2617368583) (lf 878294296783290396) (lf 2617368583) (lf 2617368583)) (node (lf 1433647) (lf 7822122132363240767512) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929432590) (lf 8781559980984648679432) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2056315) (lf 1062934181702828058) (lf 2056315) (lf 2056315))) (node (node (lf 81605370651179753903570950) (lf 981891932425502760) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 855785096552431766) (lf 9371720700947792756776) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 119311441748119) (lf 9224434963340837355532) (lf 119311441748119) (lf 119311441748119)) (node (lf 3211535) (lf 127551268519972) (lf 3211535) (lf 3211535))) (node (node (lf 963857191877664914) (lf 927841589735833654) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4228309039) (lf 9298239990318203011150) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 1044913186795225102) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 130857453863016) (lf 3547567) (lf 3547567))) (node (node (lf 86441664369572614550798350) (lf 1117009266760155220) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 57729259986953) (lf 7305577260705321746440) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135039063399416012) (lf 945837293527777300) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3391869) (lf 1071965570885075014) (lf 3391869) (lf 3391869)))) (node (node (node (lf 92369178460297) (lf 981874339434151964) (lf 92369178460297) (lf 92369178460297)) (node (lf 1450033) (lf 7379508360984463310872) (lf 1450033) (lf 1450033)) (node (lf 5436448785) (lf 81373255860236) (lf 5436448785) (lf 5436448785)) (node (lf 14020102025499227422780) (lf 137449289236506) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 82209907429036952849055752) (lf 954857689941966892) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639157) (lf 9371846801737359360040) (lf 12416639157) (lf 12416639157)) (node (lf 5973286937) (lf 7748308128972945932302) (lf 5973286937) (lf 5973286937)) (node (lf 3375385) (lf 7748524314949199642662) (lf 3375385) (lf 3375385))) (node (node (lf 119309428007049) (lf 963872585778118714) (lf 119309428007049) (lf 119309428007049)) (node (lf 9371806279240076607646) (lf 1318962) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376087583) (lf 84672327663636) (lf 6376087583) (lf 6376087583)) (node (lf 3244363) (lf 1126007667169984562) (lf 3244363) (lf 3244363))) (node (node (lf 1319069) (lf 1144034165206794330) (lf 1319069) (lf 1319069)) (node (lf 1044945627757707400) (lf 675614718815289352) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1144046262788374702) (lf 82471291224086) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 756694357259911184))) (node (node (node (lf 13624270987) (lf 900827138461597726) (lf 13624270987) (lf 13624270987)) (node (lf 11879686289) (lf 9298113859841822457880) (lf 11879686289) (lf 11879686289)) (node (lf 51132995625029) (lf 8707556834106585333772) (lf 51132995625029) (lf 51132995625029)) (node (lf 140754603163886) (lf 91262820859940) (lf 140754603163886) (lf 140754603163886))) (node (node (lf 1220629) (lf 918841538044854318) (lf 1220629) (lf 1220629)) (node (lf 138001394393243) (lf 7527091331768779194412) (lf 138001394393243) (lf 138001394393243)) (node (lf 52232909840411) (lf 9529868302) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490079) (lf 15570108466) (lf 3490079) (lf 3490079))) (node (node (lf 120409073885339) (lf 981894683016511560) (lf 120409073885339) (lf 120409073885339)) (node (lf 1614019) (lf 130849803452449) (lf 1614019) (lf 1614019)) (node (lf 66528037642281) (lf 115458653700116) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375457) (lf 115456640434226) (lf 3375457) (lf 3375457))) (node (node (lf 100066833784994) (lf 7526956208386795044880) (lf 100066833784994) (lf 100066833784994)) (node (lf 44535388921925) (lf 8560036922513145774088) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007735) (lf 10067296278) (lf 1007735) (lf 1007735)) (lf 1116982327450206224)))) (node (node (node (node (lf 4630585349) (lf 954852741401444376) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 7822203192758487072784) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464460) (lf 1071931485487251464) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69827109511223) (lf 909809596020375574) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 774704907479523466) (lf 837761900606865448) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 31339772796967) (lf 9298239962830412316700) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832803989) (lf 76973733199884) (lf 14832803989) (lf 14832803989)) (node (lf 3350935) (lf 1044942872669356068) (lf 3350935) (lf 3350935))) (node (node (lf 47832447000599) (lf 963877534721294388) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091067) (lf 8855355999663247949896) (lf 16980091067) (lf 16980091067)) (node (lf 1126020867820241050) (lf 7748515294555805351950) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3424565) (lf 115462277578826) (lf 3424565) (lf 3424565))) (node (node (lf 121508719730837) (lf 963883583041880142) (lf 121508719730837) (lf 121508719730837)) (node (lf 1468220762355195910) (lf 7305550239107557474312) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16846250187) (lf 9224254823753788719124) (lf 16846250187) (lf 16846250187)) (node (lf 3539315) (lf 9224317900536851087428) (lf 3539315) (lf 3539315)))) (node (node (node (lf 4765048839) (lf 819744752848519196) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567662002190) (lf 7379454317788934766616) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 131405532684431) (lf 945830696458010632) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389615675) (lf 7748380193164053757978) (lf 8389615675) (lf 8389615675))) (node (node (lf 113810124972175) (lf 1144006675268616232) (lf 113810124972175) (lf 113810124972175)) (node (lf 104465886920854) (lf 7527082322370501181480) (lf 104465886920854) (lf 104465886920854)) (node (lf 118761685926038) (lf 7231790287708884205582) (lf 118761685926038) (lf 118761685926038)) (node (lf 3408145) (lf 107763280150566) (lf 3408145) (lf 3408145))) (node (node (lf 13745439023113) (lf 981884785264377910) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523341871) (lf 747672307484598280) (lf 8523341871) (lf 8523341871)) (node (lf 16980353243) (lf 1125977980356444174) (lf 16980353243) (lf 16980353243)) (node (lf 3342661) (lf 15838658668) (lf 3342661) (lf 3342661))) (node (node (lf 105014032031887) (lf 981902377450422358) (lf 105014032031887) (lf 105014032031887)) (node (lf 119310502125765) (lf 8781316786604770230280) (lf 119310502125765) (lf 119310502125765)) (node (lf 1957999) (lf 1071938083094380564) (lf 1957999) (lf 1957999)) (node (lf 3506557) (lf 945866980341727306) (lf 3506557) (lf 3506557)))) (node (node (node (lf 900812294652559497) (lf 1116982328255512604) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 7583703087) (lf 9371765728147973521432) (lf 7583703087) (lf 7583703087)) (node (lf 1728595) (lf 7748299120674179547148) (lf 1728595) (lf 1728595)) (node (lf 16980599005) (lf 1125984577425653786) (lf 16980599005) (lf 16980599005))) (node (node (lf 97316510998665) (lf 981879287706239020) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416622761) (lf 9298086847040151207976) (lf 12416622761) (lf 12416622761)) (node (lf 16711885015) (lf 84671925010446) (lf 16711885015) (lf 16711885015)) (node (lf 3490073) (lf 9224281855247157641254) (lf 3490073) (lf 3490073))) (node (node (lf 7969822190145161560200) (lf 1116994973108994106) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 96718788214909369626001440) (lf 14093533217) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604047) (lf 882786895388770324) (lf 8523604047) (lf 8523604047)) (node (lf 3440973) (lf 1062958370958917682) (lf 3440973) (lf 3440973))) (node (node (lf 29140078370853) (lf 1144046257687216240) (lf 29140078370853) (lf 29140078370853)) (node (lf 50033081294923) (lf 747672307484622856) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129856946281) (lf 7305658333195195957270) (lf 62129856946281) (lf 62129856946281)) (lf 810737552788455440))) (node (node (node (lf 42334217674763) (lf 954852741804097566) (lf 42334217674763) (lf 42334217674763)) (node (lf 16174686353) (lf 7379454319987958022172) (lf 16174686353) (lf 16174686353)) (node (lf 12544200349672429731860) (lf 1062926485121433612) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1056895) (lf 409636) (lf 1056895) (lf 1056895))) (node (node (lf 46732801155093) (lf 981880387217866798) (lf 46732801155093) (lf 46732801155093)) (node (lf 137451571470490) (lf 7379508373079091216430) (lf 137451571470490) (lf 137451571470490)) (node (lf 67626072629275) (lf 115458251046926) (lf 67626072629275) (lf 67626072629275)) (node (lf 3227941) (lf 16778215474) (lf 3227941) (lf 3227941))) (node (node (lf 8043492070650799079562) (lf 1135017070347386952) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1613893) (lf 5682227753418909384712) (lf 1613893) (lf 1613893)) (node (lf 1621361844068098088) (lf 9933078548) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3490145) (lf 1126027458379579442) (lf 3490145) (lf 3490145))) (node (node (lf 31338833174565) (lf 9297843639466133225488) (lf 31338833174565) (lf 31338833174565)) (node (lf 59929625469003) (lf 9127215112) (lf 59929625469003) (lf 59929625469003)) (node (lf 1007667) (lf 909809593067388950) (lf 1007667) (lf 1007667)) (lf 734173610880778264))))) (node (node (node (node (node (lf 90119) (lf 783715955561054232) (lf 90119) (lf 90119)) (node (lf 57727112241161) (lf 7379454313390888255504) (lf 57727112241161) (lf 57727112241161)) (node (lf 121509793849541) (lf 127552476479496) (lf 121509793849541) (lf 121509793849541)) (node (lf 16711852213) (lf 82471291338774) (lf 16711852213) (lf 16711852213))) (node (node (lf 42333143932933) (lf 981891931754414110) (lf 42333143932933) (lf 42333143932933)) (node (lf 1378133375436881971) (lf 7600959364060951412764) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 121510330785989) (lf 108861046964236) (lf 121510330785989) (lf 121510330785989)) (node (lf 2105597) (lf 15838576676) (lf 2105597) (lf 2105597))) (node (node (lf 99516339658901) (lf 819754099167117364) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094124061) (lf 7600959373956556062766) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139091) (lf 137448483930126) (lf 138003542139091) (lf 138003542139091)) (node (lf 3211559) (lf 129755526299716) (lf 3211559) (lf 3211559))) (node (node (lf 85835946946058649289785356) (lf 954875284275494988) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1459212463588810756) (lf 7305541231908302716936) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 132506789159081) (lf 945837291111596052) (lf 132506789159081) (lf 132506789159081)) (node (lf 3309929) (lf 137447141720114) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630683653) (lf 1116982327987077144) (lf 4630683653) (lf 4630683653)) (node (lf 11068532865974057410572) (lf 7822320286348798918672) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 52232104534087) (lf 8707745983091911983112) (lf 52232104534087) (lf 52232104534087)) (node (lf 13872528070710259286072) (lf 8781713111068560949270) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 25840603766799) (lf 918841537642201128) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424633258023) (lf 7822320294045380313118) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426781003847) (lf 9224254819355742208012) (lf 65426781003847) (lf 65426781003847)) (node (lf 3178761) (lf 108859570569252) (lf 3178761) (lf 3178761))) (node (node (lf 10256777044239291965446) (lf 1135006073083625524) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16980091053) (lf 8855392028460266979400) (lf 16980091053) (lf 16980091053)) (node (lf 6241869901) (lf 8560199055398266290190) (lf 6241869901) (lf 6241869901)) (node (lf 3350935) (lf 137452510462026) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615939724) (lf 1135020368882270286) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 117661167575234) (lf 9224011622776840503304) (lf 117661167575234) (lf 117661167575234)) (node (lf 68726792233005) (lf 7748542319452104507412) (lf 68726792233005) (lf 68726792233005)) (node (lf 3449251) (lf 909835984299442246) (lf 3449251) (lf 3449251)))) (node (node (node (lf 40134926082057) (lf 918841536836894748) (lf 40134926082057) (lf 40134926082057)) (node (lf 131403384938639) (lf 6715389545532692463640) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071970524325265550) (lf 639588115316588556) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 139105067032763) (lf 108861986488346) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 927837190414786698) (lf 878301994438541356) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8120639543) (lf 7822239234749645635624) (lf 8120639543) (lf 8120639543)) (node (lf 5973401673) (lf 8781316789903305113614) (lf 5973401673) (lf 5973401673)) (node (lf 3178773) (lf 1044926379994791974) (lf 3178773) (lf 3178773))) (node (node (lf 84122774184073) (lf 1144014371850010678) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114325179) (lf 81371779571732) (lf 17114325179) (lf 17114325179)) (node (lf 16980353229) (lf 7305586274501646270484) (lf 16980353229) (lf 16980353229)) (node (lf 3293511) (lf 891820483057057842) (lf 3293511) (lf 3293511))) (node (node (lf 855771900802187406) (lf 1135024766928781398) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 128106595147913) (lf 675614714251886600) (lf 128106595147913) (lf 128106595147913)) (node (lf 1648379043718479918) (lf 693636813906198550) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3441023) (lf 1062964968700084306) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1812062219) (lf 774708756708950046) (lf 1812062219) (lf 1812062219)) (node (lf 7583703081) (lf 8855337958876459368472) (lf 7583703081) (lf 7583703081)) (node (lf 981902380739748034) (lf 7305586270103599759372) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 9445872513899808129212) (lf 7453376403172240179226) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10134659219) (lf 1144008874291871788) (lf 10134659219) (lf 10134659219)) (node (lf 16711622809) (lf 9298122875837170237480) (lf 16711622809) (lf 16711622809)) (node (lf 16711885001) (lf 1044913185855143950) (lf 16711885001) (lf 16711885001)) (node (lf 3391773) (lf 1062940779444273190) (lf 3391773) (lf 3391773))) (node (node (lf 50031738724379) (lf 918844288233209928) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548473) (lf 1056886) (lf 1548473) (lf 1548473)) (node (lf 140752254075040) (lf 8560036929110215540756) (lf 140752254075040) (lf 140752254075040)) (node (lf 3391829) (lf 1062960569982206002) (lf 3391829) (lf 3391829))) (node (node (lf 30239321546759) (lf 5756068777307456864272) (lf 30239321546759) (lf 30239321546759)) (node (lf 120410416455883) (lf 1044909887320260616) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507192107241) (lf 107762206408726) (lf 132507192107241) (lf 132507192107241)) (lf 918823943845543952)))) (node (node (node (node (lf 1597579) (lf 837759151089598488) (lf 1597579) (lf 1597579)) (node (lf 128104984289417) (lf 7895963147455695224848) (lf 128104984289417) (lf 128104984289417)) (node (lf 121509793849485) (lf 137448081276936) (lf 121509793849485) (lf 121509793849485)) (node (lf 138555109834932) (lf 7453376400973216923670) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 86321394720907) (lf 1144003926154002462) (lf 86321394720907) (lf 86321394720907)) (node (lf 31339638464533) (lf 9298059818845317169180) (lf 31339638464533) (lf 31339638464533)) (node (lf 117112149942421) (lf 130851279847436) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195139) (lf 107756703334436) (lf 3195139) (lf 3195139))) (node (node (lf 810733705035423890) (lf 900827139937992756) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 8389107765) (lf 9298239972726016966702) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139035) (lf 945833992576712718) (lf 138003542139035) (lf 138003542139035)) (node (lf 3326247) (lf 111063962566726) (lf 3326247) (lf 3326247))) (node (node (lf 85837127663781805736230924) (lf 981896882039767116) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 116561655931074) (lf 630578722541502472) (lf 116561655931074) (lf 116561655931074)) (node (lf 131957033337000) (lf 1125981278890770452) (lf 131957033337000) (lf 131957033337000)) (node (lf 3244399) (lf 891820486278299716) (lf 3244399) (lf 3244399)))) (node (node (node (lf 2617319431) (lf 734173611149213724) (lf 2617319431) (lf 2617319431)) (node (lf 129754989985965) (lf 8855391997673941401616) (lf 129754989985965) (lf 129754989985965)) (node (lf 61028197556239) (lf 891787500929466376) (lf 61028197556239) (lf 61028197556239)) (node (lf 16712016057) (lf 10335059994) (lf 16712016057) (lf 16712016057))) (node (node (lf 43432789794827) (lf 963862690173468712) (lf 43432789794827) (lf 43432789794827)) (node (lf 65424633159703) (lf 7379472340983537303592) (lf 65424633159703) (lf 65424633159703)) (node (lf 103366625961301253300994070) (lf 8707809035685718540300) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3244301) (lf 115456640434212) (lf 3244301) (lf 3244301))) (node (node (lf 100615985488019) (lf 900827140072210486) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228341807) (lf 9298239987019668127816) (lf 4228341807) (lf 4228341807)) (node (lf 8389369941) (lf 945833994992893966) (lf 8389369941) (lf 8389369941)) (node (lf 3473729) (lf 14093828178) (lf 3473729) (lf 3473729))) (node (node (lf 34636696870927) (lf 981901277938794580) (lf 34636696870927) (lf 34636696870927)) (node (lf 48933166964805) (lf 81372987424776) (lf 48933166964805) (lf 48933166964805)) (node (lf 139104396091565) (lf 909808496508747796) (lf 139104396091565) (lf 139104396091565)) (node (lf 3187075) (lf 9224317901636362715206) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110511187435657) (lf 954870333855924252) (lf 110511187435657) (lf 110511187435657)) (node (lf 1071953480082833550) (lf 7527055291976643887128) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5436465169) (lf 5682263784414951669772) (lf 5436465169) (lf 5436465169)) (node (lf 1135045110511911098) (lf 129752707727386) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 82209907356971112272592904) (lf 918828892922937388) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3825541145) (lf 7896107275837910876200) (lf 3825541145) (lf 3825541145)) (node (lf 8120901717) (lf 675618012786769934) (lf 8120901717) (lf 8120901717)) (node (lf 3277079) (lf 1125991174495420454) (lf 3277079) (lf 3277079))) (node (node (lf 119309428007063) (lf 918841538850160698) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819226783) (lf 91262820859937) (lf 12819226783) (lf 12819226783)) (node (lf 6376087639) (lf 8781325800401094754324) (lf 6376087639) (lf 6376087639)) (node (lf 3539273) (lf 1062957271447273522) (lf 3539273) (lf 3539273))) (node (node (lf 270361) (lf 1117012565295038554) (lf 270361) (lf 270361)) (node (lf 128107668906121) (lf 7748308125674411048968) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507191861423) (lf 891795194289356822) (lf 132507191861423) (lf 132507191861423)) (node (lf 878285499884830736) (lf 1071986461606002796) (lf 878285499884830736) (lf 878285499884830736)))) (node (node (node (lf 10403029131) (lf 837759151492251678) (lf 10403029131) (lf 10403029131)) (node (lf 11879702673) (lf 8855364980474223640600) (lf 11879702673) (lf 11879702673)) (node (lf 981902380672499858) (lf 84671790792716) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 115457138711704186097745982) (lf 9224263834251578359834) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 14161207443) (lf 900815593925050414) (lf 14161207443) (lf 14161207443)) (node (lf 67623924949019) (lf 7527055302971760164908) (lf 67623924949019) (lf 67623924949019)) (node (lf 1794139) (lf 747675606824828942) (lf 1794139) (lf 1794139)) (node (lf 3359007) (lf 13288128562) (lf 3359007) (lf 3359007))) (node (node (lf 10404369013426366930954) (lf 963880282359513160) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 2105529) (lf 945863682545041476) (lf 2105529) (lf 2105529)) (node (lf 15705063586) (lf 107762072190996) (lf 15705063586) (lf 15705063586)) (node (lf 3359067) (lf 1044950569250865202) (lf 3359067) (lf 3359067))) (node (node (lf 1324087980348203014) (lf 6641512492847125954576) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 8634058123378647646346) (lf 7231871349203642138632) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1153054011731837104) (lf 127553416003606) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 954870333050617872)))) (node (node (node (node (lf 872488965) (lf 918823944382414872) (lf 872488965) (lf 872488965)) (node (lf 1044931881915957384) (lf 7379472327789397770256) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 130306960629901) (lf 945830694041829384) (lf 130306960629901) (lf 130306960629901)) (node (lf 8121147479) (lf 891795197510860822) (lf 8121147479) (lf 8121147479))) (node (node (lf 112710479126669) (lf 878300894658461736) (lf 112710479126669) (lf 112710479126669)) (node (lf 12685058197) (lf 8855392004271011168284) (lf 12685058197) (lf 12685058197)) (node (lf 14564368533) (lf 909804095509250060) (lf 14564368533) (lf 14564368533)) (node (lf 3293443) (lf 129749620244516) (lf 3293443) (lf 3293443))) (node (node (lf 1237015) (lf 954862087988478004) (lf 1237015) (lf 1237015)) (node (lf 12685107381) (lf 7822320307239519846454) (lf 12685107381) (lf 12685107381)) (node (lf 138003407790235) (lf 78073244827662) (lf 138003407790235) (lf 138003407790235)) (node (lf 3457327) (lf 130855172161606) (lf 3457327) (lf 3457327))) (node (node (lf 103914386186381) (lf 1135019269370642508) (lf 103914386186381) (lf 103914386186381)) (node (lf 1468220762757857351) (lf 6124958618387998687240) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15906726091) (lf 8560172037099036901396) (lf 15906726091) (lf 15906726091)) (node (lf 3457393) (lf 9224281871739832057924) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4764852231) (lf 774708756574732316) (lf 4764852231) (lf 4764852231)) (node (lf 34637770711055) (lf 6346436649659320827928) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405532717255) (lf 909801899438981128) (lf 131405532717255) (lf 131405532717255)) (node (lf 8523849851) (lf 1125984577425539098) (lf 8523849851) (lf 8523849851))) (node (node (lf 81605370723237347941498886) (lf 1080956280485314600) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 104465954168998) (lf 7822203205952626606120) (lf 104465954168998) (lf 104465954168998)) (node (lf 119311441649815) (lf 5534689832924518449166) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244303) (lf 129750291808292) (lf 3244303) (lf 3244303))) (node (node (lf 963870386017198226) (lf 927848737836482614) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4228309023) (lf 8855401042256591503444) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 8781713106670514438158) (lf 8389369885) (lf 8389369885)) (node (lf 3178821) (lf 15570223208) (lf 3178821) (lf 3178821))) (node (node (lf 86441664369572614550765582) (lf 1135023665269669972) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 57729259970569) (lf 7453151213295266594824) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135039063399415980) (lf 8781695095570539806740) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3416479) (lf 1126008766682021958) (lf 3416479) (lf 3416479)))) (node (node (node (lf 109961364504713) (lf 981891931620196380) (lf 109961364504713) (lf 109961364504713)) (node (lf 3288719405) (lf 7379517368183718068248) (lf 3288719405) (lf 3288719405)) (node (lf 7583965257) (lf 666609714020384780) (lf 7583965257) (lf 7583965257)) (node (lf 114852675792889672121417788) (lf 891797393312727066) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 79724190736521) (lf 954870334929666092) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639145) (lf 7896125290236420390952) (lf 12416639145) (lf 12416639145)) (node (lf 8120901657) (lf 8781325797102559870990) (lf 8120901657) (lf 8120901657)) (node (lf 3408153) (lf 8560181054193896308774) (lf 3408153) (lf 3408153))) (node (node (lf 6789122479188201341064) (lf 981886984287633466) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 466993) (lf 1056818) (lf 466993) (lf 466993)) (node (lf 6376054863) (lf 693635709831168020) (lf 6376054863) (lf 6376054863)) (node (lf 3293515) (lf 909835981346619442) (lf 3293515) (lf 3293515))) (node (node (lf 1319065) (lf 1117024659922944112) (lf 1319065) (lf 1319065)) (node (lf 1044953874296258696) (lf 84671522357256) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1080995317913600174) (lf 91269531746326) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 878294295977984016))) (node (node (node (lf 13624369291) (lf 918823944785068062) (lf 13624369291) (lf 13624369291)) (node (lf 16174686381) (lf 8855401009271242670104) (lf 16174686381) (lf 16174686381)) (node (lf 46734814781461) (lf 9224065668171392303116) (lf 46734814781461) (lf 46734814781461)) (node (lf 140754603163838) (lf 882796790993436708) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 15944596496389) (lf 927837191689322542) (lf 15944596496389) (lf 15944596496389)) (node (lf 138001528610971) (lf 7822239236948668891180) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626072694859) (lf 107761669537806) (lf 67626072694859) (lf 67626072694859)) (node (lf 3522847) (lf 15838576690) (lf 3522847) (lf 3522847))) (node (node (lf 120407194820755) (lf 1080973872671359048) (lf 120407194820755) (lf 120407194820755)) (node (lf 1630403) (lf 5239505895649074839560) (lf 1630403) (lf 1630403)) (node (lf 62129453998121) (lf 127553281785876) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408225) (lf 1126015363751493682) (lf 3408225) (lf 3408225))) (node (node (lf 100067236438178) (lf 7600743184681767469072) (lf 100067236438178) (lf 100067236438178)) (node (lf 51132458688581) (lf 8781397851398063046664) (lf 51132458688581) (lf 51132458688581)) (node (lf 974931) (lf 137449020801046) (lf 974931) (lf 974931)) (lf 1134996725959720976)))) (node (node (node (node (lf 1409392645) (lf 954870333587488792) (lf 1409392645) (lf 1409392645)) (node (lf 26941055082509) (lf 6715425569931664982032) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472097415308) (lf 74774709944328) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 66528440148023) (lf 8560235088593331830806) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 918820095555379338) (lf 878304193193394216) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 31339772698647) (lf 7379481342685233922078) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295802005) (lf 1125976880844259340) (lf 14295802005) (lf 14295802005)) (node (lf 3449251) (lf 1062957271447273508) (lf 3449251) (lf 3449251))) (node (node (lf 47832447049751) (lf 981883685752750132) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058221) (lf 9298077857433082495048) (lf 12685058221) (lf 12685058221)) (node (lf 1126020867820175514) (lf 8781532962685419290638) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3359031) (lf 127556905664586) (lf 3359031) (lf 3359031))) (node (node (lf 121508719730829) (lf 981897979403911246) (lf 121508719730829) (lf 121508719730829)) (node (lf 1468220762757849094) (lf 7453124191697502322696) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1941613) (lf 7453376399873705295892) (lf 1941613) (lf 1941613)) (node (lf 3252619) (lf 1062957272118689860) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 837759151358033948) (lf 1122313) (lf 1122313)) (node (lf 91277957943850287122137102) (lf 7527028270378879615000) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130855776895174) (lf 8707908112678497615880) (lf 130855776895174) (lf 130855776895174)) (node (lf 68727731871803) (lf 747682208457998362) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 113811198713999) (lf 783720904101576748) (lf 113811198713999) (lf 113811198713999)) (node (lf 1515577) (lf 7822230227550390878248) (lf 1515577) (lf 1515577)) (node (lf 118761685827734) (lf 7305577264003856629774) (lf 118761685827734) (lf 118761685827734)) (node (lf 3440913) (lf 129753513033766) (lf 3440913) (lf 3440913))) (node (node (lf 84628054144109948558278664) (lf 1080963977066709046) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 8523341855) (lf 1044909887320236040) (lf 8523341855) (lf 8523341855)) (node (lf 14832853149) (lf 6124994653782087483412) (lf 14832853149) (lf 14832853149)) (node (lf 3162439) (lf 137454792163436) (lf 3162439) (lf 3162439))) (node (node (lf 105014031999119) (lf 981902379597906006) (lf 105014031999119) (lf 105014031999119)) (node (lf 128106595147973) (lf 666607519560531976) (lf 128106595147973) (lf 128106595147973)) (node (lf 69826572574799) (lf 1125981278891327508) (lf 69826572574799) (lf 69826572574799)) (node (lf 3539325) (lf 1044946172144058442) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1138699) (lf 1134996726765027356) (lf 1138699) (lf 1138699)) (node (lf 3288703017) (lf 7527172385566955733016) (lf 3288703017) (lf 3288703017)) (node (lf 50033618231379) (lf 8707529812508821061644) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980598973) (lf 7453367395972985421850) (lf 16980598973) (lf 16980598973))) (node (node (lf 720655664502898824) (lf 981891932693938220) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12416622745) (lf 7896161319033439420456) (lf 12416622745) (lf 12416622745)) (node (lf 14564384921) (lf 7748326143371455447054) (lf 14564384921) (lf 14564384921)) (node (lf 3522841) (lf 945847189132427302) (lf 3522841) (lf 3522841))) (node (node (lf 1269787) (lf 1135009371618508858) (lf 1269787) (lf 1269787)) (node (lf 1564861) (lf 14093918290) (lf 1564861) (lf 1564861)) (node (lf 6375989279) (lf 1044916484390027284) (lf 6375989279) (lf 6375989279)) (node (lf 3440975) (lf 1071965570347876402) (lf 3440975) (lf 3440975))) (node (node (lf 1315075283132653572) (lf 1135043456478969976) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 12175256455500821782538) (lf 9127100424) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 111225898279995991999184944) (lf 7748380190965030502422) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 819744752043212816))) (node (node (node (lf 15944059559941) (lf 954870333990141982) (lf 15944059559941) (lf 15944059559941)) (node (lf 8855234388183685070992) (lf 7600815248872875294748) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12544200349672429617172) (lf 747674507313201164) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1056893) (lf 13153894436) (lf 1056893) (lf 1056893))) (node (node (lf 46731190509573) (lf 1080959579020197934) (lf 46731190509573) (lf 46731190509573)) (node (lf 137451705688218) (lf 7527082325669036064814) (lf 137451705688218) (lf 137451705688218)) (node (lf 104576584825608357357961290) (lf 127552879132686) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260709) (lf 108864805060676) (lf 3260709) (lf 3260709))) (node (node (lf 8043618171440365453450) (lf 1144024267454660680) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 46734412161093) (lf 630578717038575624) (lf 46734412161093) (lf 46734412161093)) (node (lf 1621357445551554600) (lf 137448886583316) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3514795) (lf 1071986461069115442) (lf 3514795) (lf 3514795))) (node (node (lf 22542605918217) (lf 6198808649475800924176) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710733) (lf 107761266884616) (lf 59928551710733) (lf 59928551710733)) (node (lf 679987) (lf 945838390623223830) (lf 679987) (lf 679987)) (lf 756694357796782104))))) (node (node (node (node (node (lf 141837671120900) (lf 810737553325326360) (lf 141837671120900) (lf 141837671120900)) (node (lf 57727112224777) (lf 7527028265980833103888) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886871749) (lf 129751499767816) (lf 130305886871749) (lf 130305886871749)) (node (lf 16980287669) (lf 7305793441184017317910) (lf 16980287669) (lf 16980287669))) (node (node (lf 42334217805837) (lf 1116982328389730334) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 7822320292945868685340) (lf 1482805) (lf 1482805)) (node (lf 14832804051) (lf 111060070252556) (lf 14832804051) (lf 14832804051)) (node (lf 2105593) (lf 15972810788) (lf 2105593) (lf 2105593))) (node (node (lf 117108525703317) (lf 878301994975412276) (lf 117108525703317) (lf 117108525703317)) (node (lf 8389107771) (lf 7822320302841473335342) (lf 8389107771) (lf 8389107771)) (node (lf 121510733439131) (lf 882783596854001678) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227943) (lf 130855037943876) (lf 3227943) (lf 3227943))) (node (node (lf 85837127537679366701088780) (lf 963882481382768716) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1459212463857246212) (lf 7748263089678137262088) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 136904835670185) (lf 1044916484390141972) (lf 136904835670185) (lf 136904835670185)) (node (lf 3244397) (lf 7453376426261984362564) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4630814725) (lf 1134996726496591896) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577741) (lf 7896107262643771342864) (lf 130304007577741) (lf 130304007577741)) (node (lf 61028197556295) (lf 7453376393276635529224) (lf 61028197556295) (lf 61028197556295)) (node (lf 113643749955258445145505848) (lf 1062931983351250966) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 43432789811215) (lf 927833893154439208) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424633258007) (lf 7896107270340352737310) (lf 65424633258007) (lf 65424633258007)) (node (lf 47834326425623) (lf 891789699952721932) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211529) (lf 945866977925742628) (lf 3211529) (lf 3211529))) (node (node (lf 100615985504407) (lf 1144013272338382900) (lf 100615985504407) (lf 100615985504407)) (node (lf 16980091037) (lf 9298113886230101524552) (lf 16980091037) (lf 16980091037)) (node (lf 8389369947) (lf 909805197973864462) (lf 8389369947) (lf 8389369947)) (node (lf 3375425) (lf 127557442535506) (lf 3375425) (lf 3375425))) (node (node (lf 8117414157133615890572) (lf 1144027565989544014) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 117661570228418) (lf 5534689829625983565832) (lf 117661570228418) (lf 117661570228418)) (node (lf 1639378441399271468) (lf 8560199058696801173524) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3473785) (lf 9224281872839343685702) (lf 3473785) (lf 3473785)))) (node (node (node (lf 79791760605864921497911300) (lf 927831143905607708) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 131404458745999) (lf 7379472332187444281368) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436465229) (lf 639588116256112652) (lf 5436465229) (lf 5436465229)) (node (lf 140204578660539) (lf 111061009776666) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 927837191354310794) (lf 837764099630121004) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3825639465) (lf 7527172394363048755240) (lf 3825639465) (lf 3825639465)) (node (lf 8120901719) (lf 666610818095415310) (lf 8120901719) (lf 8120901719)) (node (lf 3277077) (lf 1062940778772709414) (lf 3277077) (lf 3277077))) (node (node (lf 101715094462613) (lf 900822190994817082) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819292335) (lf 10067386390) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 7453160227091591118868) (lf 14832738461) (lf 14832738461)) (node (lf 3342663) (lf 909834881834975282) (lf 3342663) (lf 3342663))) (node (node (lf 855771900802154638) (lf 1144031964036055126) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 128107668906181) (lf 7231799291609604079624) (lf 128107668906181) (lf 128107668906181)) (node (lf 1648386740299874350) (lf 747680004066017302) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3473791) (lf 1071972167954841682) (lf 3473791) (lf 3473791)))) (node (node (node (lf 5033287691) (lf 783715955963707422) (lf 5033287691) (lf 5033287691)) (node (lf 7583703057) (lf 9298059816646293913624) (lf 7583703057) (lf 7583703057)) (node (lf 8043744303020015894674) (lf 7748308127873434304524) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2089087) (lf 7748524308352129875994) (lf 2089087) (lf 2089087))) (node (node (lf 10403094675) (lf 810743601377476654) (lf 10403094675) (lf 10403094675)) (node (lf 9150418326558640242840) (lf 9371909852132142661672) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564270233) (lf 1071934784022020110) (lf 14564270233) (lf 14564270233)) (node (lf 3440925) (lf 1071947978699030566) (lf 3440925) (lf 3440925))) (node (node (lf 32437673615371) (lf 927851485340483656) (lf 32437673615371) (lf 32437673615371)) (node (lf 1548465) (lf 2105462) (lf 1548465) (lf 1548465)) (node (lf 1925315) (lf 8781397857995132813332) (lf 1925315) (lf 1925315)) (node (lf 3424597) (lf 1071967769371164722) (lf 3424597) (lf 3424597))) (node (node (lf 30239724199943) (lf 6198790635077291409424) (lf 30239724199943) (lf 30239724199943)) (node (lf 120410416439435) (lf 1071931485487136776) (lf 120410416439435) (lf 120410416439435)) (node (lf 132507192107185) (lf 108861718052886) (lf 132507192107185) (lf 132507192107185)) (lf 918841536031588368)))) (node (node (node (node (lf 1335443) (lf 878304192119652376) (lf 1335443) (lf 1335443)) (node (lf 128105521160329) (lf 9297915697060171284496) (lf 128105521160329) (lf 128105521160329)) (node (lf 130305886871693) (lf 882780298319118344) (lf 130305886871693) (lf 130305886871693)) (node (lf 16644735156) (lf 7748524306153106620438) (lf 16644735156) (lf 16644735156))) (node (node (lf 112709673787531) (lf 774711505823563816) (lf 112709673787531) (lf 112709673787531)) (node (lf 11363464596172608782356) (lf 7822338307344378200092) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 14295916693) (lf 9396207628) (lf 14295916693) (lf 14295916693)) (node (lf 3219847) (lf 108856349179940) (lf 3219847) (lf 3219847))) (node (node (lf 954848893111279762) (lf 918833290969448500) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4094009373) (lf 7379517383576880857140) (lf 4094009373) (lf 4094009373)) (node (lf 138003407855819) (lf 1044913185855258638) (lf 138003407855819) (lf 138003407855819)) (node (lf 3522857) (lf 115462009143366) (lf 3522857) (lf 3522857))) (node (node (lf 86322065875085) (lf 1080976071694614604) (lf 86322065875085) (lf 86322065875085)) (node (lf 116561924366530) (lf 5460875831733246869512) (lf 116561924366530) (lf 116561924366530)) (node (lf 136355079848104) (lf 7305793440084505690132) (lf 136355079848104) (lf 136355079848104)) (node (lf 3285391) (lf 7748542345840383574084) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764803079) (lf 878288799225069596) (lf 4764803079) (lf 4764803079)) (node (lf 129754184654988) (lf 9298239956233342550032) (lf 129754184654988) (lf 129754184654988)) (node (lf 61028197523471) (lf 7748542312855034740744) (lf 61028197523471) (lf 61028197523471)) (node (lf 16711884985) (lf 909811792090529818) (lf 16711884985) (lf 16711884985))) (node (node (lf 43433863536651) (lf 963877533915988008) (lf 43433863536651) (lf 43433863536651)) (node (lf 93696104730989123407855638) (lf 7822194198753371848744) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 945832895481266188) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293453) (lf 1126015363751493668) (lf 3293453) (lf 3293453))) (node (node (lf 118209782210711) (lf 918834390481076278) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228341791) (lf 9298113888429124780108) (lf 4228341791) (lf 4228341791)) (node (lf 6241820701) (lf 9224317870850037137422) (lf 6241820701) (lf 6241820701)) (node (lf 3506497) (lf 137453047332946) (lf 3506497) (lf 3506497))) (node (node (lf 86440483642843358226989070) (lf 981901280086278228) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 57729259987013) (lf 666607514997129224) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507057627309) (lf 8560235087493820203028) (lf 132507057627309) (lf 132507057627309)) (node (lf 3219847) (lf 1044943973120802886) (lf 3219847) (lf 3219847)))) (node (node (node (lf 110512261177481) (lf 963859940924637212) (lf 110512261177481) (lf 110512261177481)) (node (lf 1071961176731410574) (lf 7822203197156533583896) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436448841) (lf 666609713080860684) (lf 5436448841) (lf 5436448841)) (node (lf 1144052309766652090) (lf 130852219371546) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 82209907429036952849072140) (lf 918841537910636588) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639529) (lf 8855337967672552390696) (lf 8120639529) (lf 8120639529)) (node (lf 5973385241) (lf 7305586271203111387150) (lf 5973385241) (lf 5973385241)) (node (lf 3293463) (lf 8560172046994641551398) (lf 3293463) (lf 3293463))) (node (node (lf 101715094446217) (lf 927843788759089210) (lf 101715094446217) (lf 101715094446217)) (node (lf 17114325167) (lf 1044926379994693665) (lf 17114325167) (lf 17114325167)) (node (lf 6376087631) (lf 675621315885056020) (lf 6376087631) (lf 6376087631)) (node (lf 3162443) (lf 1071964470836232242) (lf 3162443) (lf 3162443))) (node (node (lf 270353) (lf 1135026963804553306) (lf 270353) (lf 270353)) (node (lf 1044953874296258756) (lf 8559964864919107715080) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 140203773255855) (lf 945838390623109142) (lf 140203773255855) (lf 140203773255855)) (node (lf 734172510832263184) (lf 1126030756914577518) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 13624254603) (lf 878304192522305566) (lf 13624254603) (lf 13624254603)) (node (lf 16174686383) (lf 7896161310237346398232) (lf 16174686383) (lf 16174686383)) (node (lf 1744981) (lf 7453178237092054122508) (lf 1744981) (lf 1744981)) (node (lf 115457138711701987074490430) (lf 9224317877447106904090) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 14161240211) (lf 900827139535339566) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 7822203208151649861676) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398212635) (lf 8560036925811680657422) (lf 51133398212635) (lf 51133398212635)) (node (lf 3440927) (lf 13556596786) (lf 3440927) (lf 3440927))) (node (node (lf 102815008792731) (lf 963880284506996808) (lf 102815008792731) (lf 102815008792731)) (node (lf 2105521) (lf 108859570569249) (lf 2105521) (lf 2105521)) (node (lf 1908841) (lf 108861583835156) (lf 1908841) (lf 1908841)) (node (lf 3391835) (lf 1062964968028782642) (lf 3391835) (lf 3391835))) (node (node (lf 100617059377319) (lf 6715299469142098378768) (lf 100617059377319) (lf 100617059377319)) (node (lf 8634058124478159274122) (lf 7305658325498614562824) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1153054011731804336) (lf 129752439291926) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 963859940119330832)))) (node (node (node (node (lf 1409359877) (lf 918841536568459288) (lf 1409359877) (lf 1409359877)) (node (lf 1044936279962468488) (lf 7379481334988652527632) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1062970472097464516) (lf 1044909887320375304) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8121147447) (lf 7748542320551616135190) (lf 8121147447) (lf 8121147447))) (node (node (lf 112711552868493) (lf 819747502097350696) (lf 112711552868493) (lf 112711552868493)) (node (lf 103366442524820) (lf 9298113862040845713436) (lf 103366442524820) (lf 103366442524820)) (node (lf 14832804037) (lf 945832893065084940) (lf 14832804037) (lf 14832804037)) (node (lf 3318163) (lf 130849266090020) (lf 3318163) (lf 3318163))) (node (node (lf 30238650343447) (lf 954870335466537012) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107373) (lf 7896107283534492270646) (lf 12685107373) (lf 12685107373)) (node (lf 1126020867820241098) (lf 1125977980355887118) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3309875) (lf 13288521798) (lf 3309875) (lf 3309875))) (node (node (lf 103914386137229) (lf 1144026466477916236) (lf 103914386137229) (lf 103914386137229)) (node (lf 12027664488512367419398) (lf 78074452492296) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16846282987) (lf 8781532965983954173972) (lf 16846282987) (lf 16846282987)) (node (lf 3482023) (lf 8781596042767016542276) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617434119) (lf 783715955829489692) (lf 2617434119) (lf 2617434119)) (node (lf 61027123585063) (lf 6641584554839210524696) (lf 61027123585063) (lf 61027123585063)) (node (lf 113813078204559) (lf 8560235080896750436360) (lf 113813078204559) (lf 113813078204559)) (node (lf 69827377979483) (lf 747682203894595610) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 81605370723245044522893318) (lf 1116985077504344104) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 104465954168982) (lf 6715425583125804515368) (lf 104465954168982) (lf 104465954168982)) (node (lf 118211661586583) (lf 81373390077966) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293455) (lf 130849803452452) (lf 3293455) (lf 3293455))) (node (node (lf 963870386419851410) (lf 954863187500105782) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8523341879) (lf 9298239993616737894484) (lf 8523341879) (lf 8523341879)) (node (lf 14832853205) (lf 1071934784559497230) (lf 14832853205) (lf 14832853205)) (node (lf 3227973) (lf 137454523727976) (lf 3227973) (lf 3227973))) (node (node (lf 87421577519247) (lf 1135023667417153620) (lf 87421577519247) (lf 87421577519247)) (node (lf 99135164195684672269221896) (lf 7748299118475156291592) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1080994218401956012) (lf 1044916485330108436) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3441021) (lf 8560235117180634153034) (lf 3441021) (lf 3441021)))) (node (node (node (lf 109962438246537) (lf 1080953531236483100) (lf 109962438246537) (lf 109962438246537)) (node (lf 3288719401) (lf 7527091320773662916632) (lf 3288719401) (lf 3288719401)) (node (lf 5436416017) (lf 7231790286609372577804) (lf 5436416017) (lf 5436416017)) (node (lf 14020102025498287898684) (lf 945840589646479386) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 97316511015053) (lf 963864889196724268) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416639129) (lf 9371864816135868874792) (lf 12416639129) (lf 12416639129)) (node (lf 14564384981) (lf 675618017350172686) (lf 14564384981) (lf 14564384981)) (node (lf 3424537) (lf 891803993603883046) (lf 3424537) (lf 3424537))) (node (node (lf 7969822190145161576596) (lf 981891933633462330) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1056825) (lf 2105394) (lf 1056825) (lf 1056825)) (node (lf 8523604055) (lf 747678904554389524) (lf 8523604055) (lf 8523604055)) (node (lf 3342667) (lf 945864778902454322) (lf 3342667) (lf 3342667))) (node (node (lf 1319057) (lf 1135039058432458864) (lf 1319057) (lf 1319057)) (node (lf 1044953874296242312) (lf 7305604282303086018568) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1144045712696787118) (lf 747680004871340054) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 774708755769425936))) (node (node (node (lf 909811796654784651) (lf 918841536971112478) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 11879653521) (lf 9298239960631389061144) (lf 11879653521) (lf 11879653521)) (node (lf 12544200349672429731908) (lf 9395535884) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1153061709118554302) (lf 1071947978161569828) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 29139004497941) (lf 954858789453594670) (lf 29139004497941) (lf 29139004497941)) (node (lf 104466222637210) (lf 7527109346167288709164) (lf 104466222637210) (lf 104466222637210)) (node (lf 50033349713947) (lf 108861181181966) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178789) (lf 15972810802) (lf 3178789) (lf 3178789))) (node (node (lf 120409073901723) (lf 1117002669690388552) (lf 120409073901723) (lf 120409073901723)) (node (lf 1663171) (lf 5460866824533992112136) (lf 1663171) (lf 1663171)) (node (lf 66527500509225) (lf 129752305074196) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440993) (lf 1071984262045827122) (lf 3440993) (lf 3440993))) (node (node (lf 1384489) (lf 7822104113566684741648) (lf 1384489) (lf 1384489)) (node (lf 59928551710789) (lf 747672312853348360) (lf 59928551710789) (lf 59928551710789)) (node (lf 974899) (lf 882787994900512790) (lf 974899) (lf 974899)) (lf 1135014318145765392)))) (node (node (node (node (lf 2483134469) (lf 963859940656201752) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416805) (lf 7379508356586416799760) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695823) (lf 1125974681821003784) (lf 1695823) (lf 1695823)) (node (lf 8523800631) (lf 945838393039405078) (lf 8523800631) (lf 8523800631))) (node (node (lf 918828891648401546) (lf 900812295390167080) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 34638307680295) (lf 7822203200455068467230) (lf 34638307680295) (lf 34638307680295)) (node (lf 8117540287063797563540) (lf 7748515293456293724172) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3482023) (lf 107760058925092) (lf 3482023) (lf 3482023))) (node (node (lf 10256632915856673923078) (lf 981891933230809140) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12685058205) (lf 7822347338732888768584) (lf 12685058205) (lf 12685058205)) (node (lf 1126020317460381850) (lf 882783600209592334) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3424567) (lf 129755928952906) (lf 3424567) (lf 3424567))) (node (node (lf 6936696433977169445004) (lf 1080977171206242382) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 118211393167559) (lf 7748272096877392019464) (lf 118211393167559) (lf 118211393167559)) (node (lf 68727060930637) (lf 7748524305053594992660) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375481) (lf 1071964471373447236) (lf 3375481) (lf 3375481)))) (node (node (node (lf 22541666230281) (lf 900809546141335580) (lf 22541666230281) (lf 22541666230281)) (node (lf 131403519221903) (lf 7822176175558769311768) (lf 131403519221903) (lf 131403519221903)) (node (lf 113813011087502) (lf 8781695088973470040072) (lf 113813011087502) (lf 113813011087502)) (node (lf 69827243499579) (lf 9224119719063502241818) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 113811198828687) (lf 878297596391964716) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825655861) (lf 7896017203845363302440) (lf 3825655861) (lf 3825655861)) (node (lf 118211594469526) (lf 7453151216593801478158) (lf 118211594469526) (lf 118211594469526)) (node (lf 3457297) (lf 11141038118) (lf 3457297) (lf 3457297))) (node (node (lf 84628054252200188107210772) (lf 1116992774085738550) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819325111) (lf 74775448698888) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 82473304375316) (lf 14832804045) (lf 14832804045)) (node (lf 3211591) (lf 15972876398) (lf 3211591) (lf 3211591))) (node (node (lf 7010483411371519295630) (lf 1080981569252753494) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 110514274869385) (lf 675614713312362504) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826572574767) (lf 6125012669280108625942) (lf 69826572574767) (lf 69826572574767)) (node (lf 3359103) (lf 1071967769908330570) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1006739467) (lf 1135014318951071772) (lf 1006739467) (lf 1006739467)) (node (lf 3288702993) (lf 7600959361861928157208) (lf 3288702993) (lf 3288702993)) (node (lf 6107603027) (lf 666609718583787532) (lf 6107603027) (lf 6107603027)) (node (lf 16980484317) (lf 7748515301152875118618) (lf 16980484317) (lf 16980484317))) (node (node (lf 792721505079378060) (lf 1080958479508570156) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 16711622837) (lf 9298113868637915480104) (lf 16711622837) (lf 16711622837)) (node (lf 14564368585) (lf 747675606019506190) (lf 14564368585) (lf 14564368585)) (node (lf 3244315) (lf 9224317884044176670758) (lf 3244315) (lf 3244315))) (node (node (lf 32437673631771) (lf 1135014320964337722) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564857) (lf 15972966510) (lf 1564857) (lf 1564857)) (node (lf 8523603999) (lf 1071938082556903444) (lf 8523603999) (lf 8523603999)) (node (lf 3457359) (lf 108859570569266) (lf 3457359) (lf 3457359))) (node (node (lf 1315079681179164676) (lf 1144050655733727352) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1486230763086635018) (lf 74770146426888) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 111225898279995991998988336) (lf 8560036930209727168534) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 837759150552727568))) (node (node (node (lf 24740957921293) (lf 963859941058854942) (lf 24740957921293) (lf 24740957921293)) (node (lf 32439284441139) (lf 7822176177757792567324) (lf 32439284441139) (lf 32439284441139)) (node (lf 119311307530437) (lf 8707610877302113878028) (lf 119311307530437) (lf 119311307530437)) (node (lf 1056889) (lf 13288128548) (lf 1056889) (lf 1056889))) (node (node (lf 46732801187861) (lf 1116988376039227438) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548349) (lf 7822230230848925761582) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357961242) (lf 129751902421006) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3309861) (lf 111063828348996) (lf 3309861) (lf 3309861))) (node (node (lf 8043618172539877081226) (lf 1144024269602144328) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 42336097181701) (lf 6124949611188743929864) (lf 42336097181701) (lf 42336097181701)) (node (lf 1621361843598065704) (lf 882786895388885012) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3539297) (lf 129750291808306) (lf 3539297) (lf 3539297))) (node (node (lf 57727112241189) (lf 7379400270195359711248) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388872717) (lf 108860778528776) (lf 44535388872717) (lf 44535388872717)) (node (lf 1666398940255895602) (lf 1044917583901769750) (lf 1666398940255895602) (lf 1666398940255895602)) (lf 878294296514854936))))))
set_option maxRecDepth 524288 in
private def p31787 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdd41d1446b86f211aa236c37908d90fbe1bb83ee82b707540ad415783aa055a0f8c1d903e10fa61bb83e887db0ddc1f641f383b207ca0fac1d903e919e634186788c631a1c31841c183a207020e2c1d1038919de34186768ceb1a0c33a46738d0619ca332c6850cc942560eb90dea09b0dcc84a477f86464132398c35b0ac21dfc39847278e4e0d6a399c35b0e661cc2880c43b074d43fe03580d5013d2c760388b1ca1fb3dd487e8f850bfa3f2287ec5f90bf63dca7bac5f504a317dc2f98f74849b09341b082508d6b019435a47138f821c4a87dcfdb0df11c3601d870ca1f3009c8004ff5806a3fd2349c693000d43de8458398a1eb009c1c246b78ee21ada879c4ab07391e361ce85c50e821e743c650f180d213ec1f150ef83da1a5600386950e1543b600f81dc963700ec58d50eb81d606dc09b50e9807212ac800c39d0e7f001c39f87af0d192c760db80c68f171ebc3c54b1ba03207b257ccb1d15f2168458d46b5835600c405b800720021ad2873c1cb01f20b340a150e58082097c03f90aaa1c71a0413285750bc543862e283df0eaa1e420a7c14f0221437e13d80e0a1bb0c9c33250db8a7215922f0c6810bc143660ea8129038d069e0e981a6a1af0c4c32a50d58dda1b4a869c3510cf1434626c8564a19f16442eb440386fa113c20146bf8ac21afc0da43b789960df41db50cd83960c140b28188a197072c187807f0319432633e852d0cad40ae1bc80e920551d3626e81568e1b1c340f54209859e0822361c6c30e661d32858c0ef2161431e07c852f21391b063cc877d0d8143161338459019d430e29a90a11fb2195a860c375077e0e2a85fc1cd05a2135409f90a70c5142f629a83130cae06247ecc7bb0dd71df437546f586ea03b47ec46a38d461bd285cc1cb217142ee26681cb05a203e485cc1430dca062285bc3130a6a194c8408624a16b0b2c0e584d501ee04fa84ec1cd213942ce07590b180da004a395c35b02821cac36bc7a50dad42be0738012a15b1cac1ad5067a0ce0d6a855c1cd0286034c854c6d70f4a1af238ec7c10e39413e827818aa14f1ea436dc77d0db5429612d85e2a14701cc00950a18626063284fc0e908d11afe37687728d3f1a7c35f46ed8f821bb283cd0790ecd42760a186e503191c6e38d828ea13705140728134a133042c3045097a0f60e0a84ac3cb0715424e1c3907ba0f6077a848c38320f60772372c6e50f6a1b523cac69f0f291d2e3cb874a8e1f1a8c387508f80ea004a846c39b21170e14844c7350e79421e13384590bc542161868656a1070c4c29a86290cae42063d087b38f6a1eca83fc4cd0a5a18a423d87650f4141f680d81eaa0f71bfc39cc7710e711c6e38d90798f4a1eda36ec6a30db941de1cf84b8a0eb408c3d0507380ce0f7a838c07102fd405e02387030d4b1eb4352470d8e1a405c1cd4feb86f23faa837c0ef00e2004a836c6830ac9416682a9058a0d709c4108506986b6189c833c69d0e550e9e1ba83a6a0cb413c0c6477b8ac21dec23e50638ac240943df8772a0c3074c29e8564a0bf11a428c4fd386d60d7c7e9505d862a0bda551c37320b62a8c2b283e509be0e3a63ec2a7055a31f22f8c6890be1416e29b8539071d414e1f2843e960b039c08647298e520d6a551d0530ac92a7655180a9014e2a72551caa3014a2c1282cc1f504210e361b9838c9d5f3abc1ad5057831e35ea82ac1d90421414e1dd843ea0a30a8c6b44a7980da026a3d1c67b0cfe29e23bfc6a30efd1a7634e87a2a09f158437287b50ee911e6291854d08f141360e985470132069223cc4c308ba158423c877b8eea1d963da87648d431a843bd8560a0970afc310835b204a3abe39387bf8f821efa755c3e50a311b2e3d786ca8e333abc27b8eaa85230a441ad87190f6a1ca2824c4e50c611b7e3ce86dea08f0bb4640504585da3baa821c5930b714106138903f863a08aa81ec7a50e3540ee18e827106e105560ea8154a073164c2b6503788520e6281ac6eb06b61a843974b5796ae2d4c1b85033867e0bda818c379091611aa817c3f107bd05660ea8158837f07441a181be8d671acc3d787508e0f1c1c816c79d0d6919be33d85570cdd40ae247846a8d1f1cfc347875107bd1c863e08720a0430de481050298b2e15b2810c0e920410e861ba83a0a04f19ec2ad866ea04b19ec33750238f6a1b92810c48d08d5407e15182ad1df140762b0876d0f821dca3b4c7c10ed11c2638486cd8f1e1b32809d01307311d163b88744a007400c1f146918d22001a80dc6f70e051a5e00386958d2e1a527f8cff107311a6e34d870ca0331c341ce90178d361d1a80ac7af0d65404e3a287710e151d4e3ce8752a023009c0f047018d361c02807c37708120e3a7f1c0071fc60782362c7ad0d89403601d81eaa01700cc11c81eca0130ebc1cc50078306007408146f78f5a1bda355c7ad0d5540161f09003800e1d4c800c79d0d213ffe06a8ffd80d603123aac7710ea93fee1fb83e09ff301a41f14ff7884e3fd61f18ff3873a3fc67ed87509fdf0f841c38fed8e9e1cd63d687349fd7122c1c74fe9806e0ab40f54fe783be3f960038fe38dee1eb43454fe1804601a411183fd0306022a7efc06b00253f761fb83869fb71ebc39f4fd9896e11b2382c7af0e093f5e213839c9fab00ec0f64fd383b209227e8c39f079d) (ReplayFast.packedGroup 6 0x139c09a51cd89d2055a372c6e5027d472e1e3858ea393143c1f6800908d5471e2f285890c0616d28e2c34f0ba1470e2f285d4a38314e429f846aa2d3028404e827301c145562f285b6a1c700c480a86cb016e438c092436386c645a28a2c363228945461b19154a2170d8c885513b86c64542884c3632275436e1b19108a1a30d8c86d506186c64342551c36315451d861b190608acb0d8c3b0437186c6159217ec36306e10bee17d835d05f946fe01a8398a0f7009c83d8384a37b0cf433651bb81de144c0bd51b98ad219240bb864aa36f035402a51b1a36206228dac69f0dd146ce1898535031646c637587bb0ca546be3ca87a6a35b178436080d0a35712ac156870c8d871b0c1dc51a9804e0e0a8d3c69d0ee52d9e036818f01412d5e0c780e702250dbe0fe870c86db01bc20483ea86d30104855436386de0db41b4836316ce17dc5ab504f83960c3c043904ea34b0a9458d51a383fe07a2848c027212146860d580b6a2c307fc8b0519f847200cc0f4519d916a22ec2df889091fb240c2de88fc825b04b40e1519b8f661cba8ccd0870d82427a8cbc3e50a2d022602f8088a32b1a540f551938b2a01bc20783ea8ebf1d7c3e35191a1120e628c7c5910ba1173e2e786788ac30b643184355839e15843b9869f0dae03441aa8142a31b06840d2831f0221462e2a183190349462629b851ca30f09bc2f65185869a07128c1c51301de11aa8c0c73f073145fe1a3917d85ae0ad28bdc42707bd45e61fb838707c245de23784ed08d545d60768e02a2e70d0c17b517188de11a28b7c51301de11b28b6c2f70c9d45ae0189152a1630de4858506f86f241ba8b4c31d04d20dc2392c72506b5459e00387351fb9459613a85eca2c71a7431450bd806a42f28b0c03703d52f661d88bd8a25f12a4897515f9d5e19b28aec5d522b709ec062515987960e328aac4b722a9455e237846aa2ab0e9423683c12275454e34891350ea6430a8a8c46b08d212c489d514f9fca07728a6c64b069619e285ec42921790e261f8838885771194250838d0752448215cc2bb06be0ae285ed0bd0731452e2778730a293027413483230459451e245838ca28b0f0489d846b090e15928a1c3bd0715446688c8386891303a4244846aa1870ea48615141854a2f1289fc4ed094211b289ec1ff171144ee2828564a05f40bc1c5513981ae026a89bc2930c1d44d688c8382a26700ac00b8692a263165c866512f855a00dc092512d855a00dc0f6512b877e0e32894c2d10e61449e1de83a2a1cb07f48724395884e0e52892c4ed07c5448e34e87c4a24300ec1cd511f8e461ca288ec14500b13fb67f683dea237009c00c8beca2331cd40035117856a445616b8132803b007434b511389da0f825ebc3b517ad442e884910aa22300d42148ff307bd443e09d80170056048c3668692a21b00a434b510985e64422885c5970c9e1934338865d06e1442617a8370a20f13a408851058a920c9c0d347a18f421ecc329441388260e3a065c3f700360e0a044c0cb0111440e01c839aa1e712942548dcca187430c1d150e7840e439600c81dca1c7128420f83a6a1bf09140f850dd8cb6193286bc06d21a70dcc00950cd86e615b2864c145021d431e38a868aa187107c1ef50bf80e203ac00950bd87be42ee1d483f1071542de3468fdb0735429601a90a4a15f0ff41ef50a588520e72850c5df210b1e542b05083893a0e3a825c337209541960e59064a0ff115c872503b8cfa42da3e0c1cb21851ed633e90828f5f00e487947ad899e431a3d2c52f21751a0e34190d28f3b072c85e479b8cfa41fa3cbc4cf21cd1e3e33f90be876f113c1db44038a56100a3c3c67d21ad1e0e33f90848f031a04852477d839642823b8c06d215d1d8616d903a8c5319fc31446278cfe189a0c5c1cb031506260e58188830b072c0c241878396061a0c6c1cb031919ae33d866a8cdb19ec33646698cf619a2066c1cf0199189633f862481a7073c06940cf839e033a2eec6810bb9178e34085e2828707340a1413d839a04f209fc1cd027d05060e681408ca719f432946578cfa195a328c67d0ca1195633e86548bbf1a042ef47258efa1d82379c77d0de51a6639286988da31c9436846b18e4a1ac2354c7250d511b3e3b886ce8d931dc436446af8ee21aba3afc7970ebd1c563cb87148e231e5c388476b8f4a1daa3b3c7a50ecd1d263d287488e3f1e9438f476f8f6a1dba3acc7b50eb11c8e3da87228edb1f043b646e18f1e1b82363c78f0d8d1de63ce87868d5b1e7435647778f5e1e0a353c7af0d4d1dd63d687808bff1e6c2ff45618ef215823b9c7770ac11cbe3ba85608e5b1dcc2b0435b8e5e0d6a345c72d06b5001e34580068d331a64003468d8d1a001a824c3731fbd06c60e481b0836707240d941af839206ba068c1cf01a106d60e481b48e9b115487146878d0e4122342c68521b907560ea874ca18b0c34864509f839e4312294c5292199421e3409086a0d70de484f505b86e6416a344c2db20d5038e0eb80e281bb075c06e40e183ae03820d1c1d303450e2e1b9838a81bf075c06f41a183a606820cfc1d3033d06960e981a487d70ddc1f541c783a2071a0e1c1d1038517be34485ee8bdb1a242f645eb8d1217aa1c7c373071d11a61bc846888cf0de4233446586f211921c4c37307110e961ba83a48747)) (q (ReplayFast.packedGroup 6 0x4582897c709225d4c9e06a8052a64b00d492f532381aa026a990c06523014c7e152870ca63b17d47bf531b83fe403298cce0301ca362298bc5fd262b17d477c4be5875e2f925fcc5fb17f14c4e74982051ce54c4601c8bc4a2eb45d47b8530f8bfa4c362fa8f50a60300bc980530b8bfa342268fc5f71a3d34ce2fb8d329a2f345c69dc5f70bf634ea68bcd170be63452984cd0d260f17dc6964d2f8bf634ba982c5f50bfa3452981c5f90bfa345a849c02708ea0a2c84946fd8dfa040297ac3b108ea4bd2953c0d5254d4c061d88398a5ff13dc9619250a54f46dc8a4d2a700ad43fe06a8009229243fa97ed2ef00a546461d79191253d4bee1d890f6a55309b417e46a99b4630b423a8027040e00ac09d83b525521aa40244fff801203547ff80c325f30d340e152f788ea0ebc01292f5870a422497852f39a3617d468f52f1894e440a977c15502ae139c02b52ed8136027c2a381a2882b10541b852eb80d2336a974c18f021d4b9e1fb9152a5cb0c7411652e389ba1364087808d00a9075e1d792ba83a7074c0eb809a8ef30d9c18f831d01c2026a37dc1e10b4e1de437d52e18332028295dc03925754b7e12181f4a5b705cc96d52dd867e0bf2941c3b125054b6e18c81a2a5b30d040fa52d78696175a96ac34d0bad333e1c98ccea5a7179c2e852d1869a071a967c26d01c14b361a78676a5971a8c3d542298452089c17e52c9886a0fbc90183eaa58f0f0425a83a4a58b14dc29f83eca58701a434c52c1875e448295fc4b308d1491e287924723c54af61e283a4a00b13dc0349004a57701a485b52b9881a0dc21d0c4dd07414ade1378248a17b019c85e5129839a44a2825c67b20954a36267928ca10b1a04842472b839a1caa850c1cf214141a60e69068a477073c91d52b5867e0ada918c0672461465601b9194a38f16448e346d180721b42827c533209d1a2e195868aa5270b0494951a7839a469a90ec1cf243948d601392348e530c04394511180ce444283fc4d320fd1f0618987c0a537099c94d45e184b61782959c0e50025402601a90088113005404451db8622476a3cec67d0f394a3e26a928ea4fb116493e52378a6a48da10bc49d0719085610b836b042949161e39244a563135490c51c38b22470a8ecc2d723b1478e2cd91e2a393166c8e452af807607a23c3c5350f0d1df629a877ca4c70d2493141d180e60742956c3510ce94aae1a881c6a39b0b948e646858a921a12954c01b076a0e12953c2e102ad4a961ba92a383b215b2950c5e50b154a7e1d791a8a53b0d841b582b2a537116406786c124f94a66255839aa52f09a4124468b86020afc34545e18b82178294ac36b06ce0a5a949c33b0992046c31081e325230504158871d0da51e4e2f091630f254a3e1688626a51b03e4945c14308fa1d9436a52898dae0502395c4d505a21caa943c5350cad149e2938650a10b11648429086a50b01bc1f65283805e0e6a940c5910bca174a93fc5910ad9490e21c9242a4fb099c2ef527b9fb2062a93cc5a90ad942861338459214144a626a9128a4ef1654037840f07d946d68da80d2a4770b3491d527584660302834c2d109aa41a2939c56f0c5149c63d48628a37b157c8de47a18f4218a2937c59b0ad948ee01f82632476050a936c71d055d49ae3b9876b095d49a639987ab0c49469e33f82d109aa469c31352678d3e1a2a932d25b00761d1c1cc468f81d203b410581f300b2163c16b91cc872b109c1c6838f07520fc43478394a3bf485c1b84b4f8a72437259ec53d23bd2cee5a78b3d03fe2cea5a7c1fd040e2d3a931c12f0385498602c80e0a4bf019434c525d8922125c1b8525b80761a628f7c42d047247ba92cc31d052d495e00081ab023d49562c986590c991dde1da820721ce15f43bb86f8a4a70efc1d252518eae0f8a927c46f0225493611788cca4971444236524987760e32923d1c108da4794235524588fe0e32921c59907dd1bf636386fca1db088c8765241856a04c20e8c1d703a210dc061523f831206c437686e2a47b04fc91dc6d7215948e62af833d036548de1898652a46b1cd437b838501f6077a919c2db05a607ca118c3c5074508be1178367046148c601a8429200148be8308058a01310bc804522d84ce11642f0522b86ea0ddc914c5c90879489e1a685cb0cf1489616884d50282488e85480d0a443029419c81b4a43f0dd41bb843ea43b114c2958772a4370fcc1fa8772a4330b44312521789be135c1d2521580d60904060834903e9484e039843707d548460778ef0a41f166421c83eaa4134824907842d085e3d52907cf6708523d72906c3510389482e29d8664a413344c68484271a15173e1a785cea40f17442eb920584de17c2901c3a321a20e9a900c3f9070547fe1fc8fed070d47f62ca85ef0b6947ee12281f49eb30cdc3984f4b9eb20ec47a551f98a7e0dc2354c6a90e7547de287846ca3eb082c0f850d189b243428f9c42d07c547c639b875320e547be1f186b3016d47b6138831705f947ae2e6826f0bdd47a61d7857d0732479e3a287848da304941ce86d10e8d479626b8370a3c7143c1f651e1868605dc0e15195854646528efc3230345477626d86308e530cac15f8728a3b714d404385a503163f6432a51d9824e055a8ebc2cb0c4947561a58674a3a713a4172815aa3a309ec07151cf89b2) (ReplayFast.packedGroup 6 0xe9aa26c37703b249baa25c20b03e551267f290e488e30dd400943f387e611c20e8c07303a1428e0ec83772145511e21b83a6a087196482154458bca1622a21c2db0c1d11ce2fe8472a5ff01a421392fea88337e40728d80a73b19642da5089a1120e1a9c9c59b27394d162cd9344a6df0ebc845936e8e4317f49c942f18e420bc2a1fc3af03fe1c32a1ec2790bd950ee27b8f249f4f13e47d354398e16467aa1bc6590b6550d6033805f19293fe627b8ff888e717d4239543386c219e2a18c5e50b19507e2fb941ea85f0b5415a449f8c22182c962849ea85b016402a942b84ee084aa14c69520154fce32c93f324a9509e32c8610a8470a9480550e38356438a9fbc06900ca348a9fac011001e40e276dc4f71db54f966f085f71bad127e270849ea7b741f40ee538f80ca4e9a9bcd4231de145ae2fe8f2c833b0674008800f0ada166c8b593e8a5cf09cc972516ba7ca0672380c5f71c3636b49af8fbc833b0674777819d276d176e0768de2833b176c0ce933b01da4f74013870125ce378a380c5db26f24cea2edc5f7033a4cec07793dd004e509c9738e50833b0fdc99d93dd004e50a48b5819d26f2430c9fa86b11d7201a407480ed01de4ecc6798bfb1fc24e3c9fb8c811dee176c779419da85245ac99d80e901da03bc9ee802706f64f6c86193f50d621c042fb859d2766302c75f8d0305163f840f08c8f043606729edd3db267550a699d80ed1bc6509e99d8fff81da4f2a2edc5db1ffd1bf637e81dea84b17dc2fe8edca847354498a50c38e761d5c8614e3d854e38f2a10c011001e40a29acc2a3054e3b728b5c3f727ba009c8b54d53a6b203a40778d52a83f507c07480ed1a9d507e70f80e51b65505e03280310356505c349541da30e162aa0dc5fd1df111ce6c580e51c0911c623984710e6150662fa8f80a82f1b340924f6b8bf23daaa0ac5fd1ded504e2fe8de2a82317f49cd540f893618429aac02126a94fd600d93f4a81b17dc61d540b8c1e182c32d849ea8134f047b052e7806e4b9aa03d1cd0b1d17fe39985fea80b17dc5de54038bee38a27e7c5f70bf63f3aa00c5f71c41430e1fb80692185396e72d8e718bee17ec73853ff8bee3cd29fec5f727f717ec7a153f99ed617cc7b453f7878a1a3a9fac02b25cd4fce32493f1868a19e29f7c6110c124fb616f91dca593166496450c3a1860e0a71ecdc5054638f29f5c2ed1d154ece9d98d6a84a3094479653e99df24f9e2f98efaa7cb17ec2fb8011001e15b42cd8f42a7c703a46b55359a6b235ca9f0cecd0be63b2a72dce590be6396a9efcf810be63e0a9eed3bf1cf543be01b82a321dd4f6e2fb80ef1ca14f669ec80e501da367a9ecce0f01d235129ebc5fd1bf14f562fe93d38bee3eaa9e8c5fd1f454f3e27b806907ee3fba9d3c1ff00664e9a9e6c5f519ad4f2e2fb8df2a79337c40768f2aa78f17dc70d53c58066497a983c5fd260d4f0e2fe93c18bee3eea9dfc5f71d114bb61568d8aa42b026c20e4e739ce617dc73c50e18bee2fa2674c5f719d13ffe06a8fff242a107c976823321c14ef61a582b6a5db0354004939e833b00240ce50ff80d23bba0ced0ff01aa4bb404d819d082d4eee2fb8f3aa77317dc77253b78bee3c8a7f6cfed23514ed62fb8d02a76717dc6bd4cf18bee33c29d8c3f123514ebe2fb8d36a75b17dc6d653ab8bee3c5a9d4c065274f1a548cf52e780d24b9a7e2c5f71f894e8e9d18e40a74b1ce43aa90c323514e8e2fb8e509aab35542fb8db2a7430d8411650ff8012035487f9215273f070c060539d8a2a0fb298ec5fd26394e6e2fa8f68a73300ac5c953978802017c88c5391806e446272ad3911ca94e562fa8d14a72717d47af514f806e453a9c8c0e71b01484e20f80b6a2d7019c8b55203868e09220e8d213086e0744901538f8012440412291fb0876498c063538d8062497a9c5c2a320154e261768f18a407480c1f75387840a07a29c2cf6101d2360a7fdc06909ee3fea9c1cdf701da3d229c0c5190c9d3db66ff80ed1ed94dfe6fd80ed1ec149460348429264a49429becdfb01ca360a9bdc3430385361e7b680e91b0d453e0ff914ea6c34d8407680e91a814de60778e409feb48447204e5788523fd26aace5701de03a46aa53778bea3e4a9b5d37701da4daa9bbcdeb01d234fa6d7cdaf01da03946c94daf9c1203a46a14d4b9b5e03b40748d4aa6eb37940768f00a6e73c040748d6c9c3b17f47804daf9c3a03946d75371a51e429c0a0536f875e4bc29b6c76708f54dae0728d729fe33fc41ef5369806a497c214875720e54d9e3ab917aa26b00841d79134a6cb17f46b953638bfa3a026a8c5fd2681313e6a88061189d4d260d59348a6c337f40728d84a6bf4ca40ff935d8e061bdc99f535b84463f8a72bcd8501ce395a9acc0e71c914d5e2fa8d8aa6ab10040309118a6a7037c02946dd8dba1ef29a8c05f0d2d4d367a480e926994d3e25582a70da14d3674680231afd4d2e21782390d694bee23792faa69312ac0925347a62e3a029a2c51507dd4d0e2fb8c0aa68317dc796533f80460a2c0ef533d8bee3f0a988c02f26214cee98b93399e5a4cde2fb8ef0a66b00bc89a5333851635da996d1e30a1e4cb26b0c0251ac14cc67a485f71f314cbe0118d98a65b0fc41f79119083e11bc80084a108c94cae21790008207059408153298546))) (q (q (ReplayFast.packedGroup 6 0x49741c785450c1149262948189118e057482ec34320b91dde0ec8563242e1ddc26d84d909ba12d447088c910020ae446194e9245e015413b944304251dde90b9249001e076446b83a509ca0f0c27388e1042a2004447860f28f2473c46194eb0c3a046c2b98e0b17a61ddc6e95479874a139c00781d905a651e4a7654efa5d20a5aa76c1d9057153ae273880109ca238446b800f239e230c30e811b1c4153a60ec8215111e15dc02294e797e631041528c1684cf099c068415585ba05525a9c0e9091a2d4aa72c00d001640a2a63c133026e138ca6354e3836e04caa70c00f0ad9537e0bd831905f14b1e37a84b722a24b1c8c4850706e107b601b81eca9bb00dc15181ed83da1c2409254db81ca051409954d98a920c9c0d1518988d2462423654d78cbe1842a6ac48b16a5533e1bc90388ec30f1402b408d835202eca4a81c501ca0d841a480e101be426c0a28761011a4b8c087849b06e11d8607080df29aa037c07280e10942051420f80c9088610fc2cc837729a64acca45810f022206643b08287245e12cc0fb94cea9ab051407294cd0332126c08754d3a3ca0fb404a810ea99f51c49a394cf1e2e17dc77654cf80760e7439e87410dee40b4a6794d1a60a33eaa67c0b30006077a49ac933126a004aa66c4b506e1532e2cd81d096a72d4c23450d1801203124b2d019255d258e4b189650ad92d4e5a990d0a5532d4c95451f996a647e2249cb530925527e5a9949ea9272d4ca4951e596a64792a45cb532915398e5a98e62a8d72d4ca354e3b96a638ea752cb531d4910565a98414a48f2d4c92352c996a64b22114cb53045149765a9925ca45f2d4c91751ed96a647b21b1cb5306c545165a99144a2a32d4c8a8510b96a6442a89dcb53227544265a99108a1b72d4c86d506196a64182551cb53154541b65a9906c8acb2d4c2b2437196a60dc217ecb5305f9490e0399242a99319ec19b90ac8e7f00d439f51ff80c647faa63c2d702b553162cd91f70a1e00241f754c3885241caa60c49d22b152fe1f89004a97b0fc488c520f80e6483aa5dc0f714c152e686a81aea15f018c857401d80c2007280bd01703d552de33d8730a96b10b47fc51bf891610725b1c02703bd2c5e00c81fd1fcd2a9e2138ff095432a9c58b811915412a9e08d8117154d2d4e5a985f716c51cfe39f91bea9670dd481454b18b264fca81bc035206d5126016944893ef01144fb54af8292126624a810e8927124c24c8370a95b15240d341d585c20752883c4e1220d3fbe1fc8feea95701cc06354a98c624774a53c4e108d152960f9826b03e9528e905857f0cc9528626e84e308d1042627181089fa313647e8549f89ae15041b8508f86be0d7414b4fad869204d40e04af7861e0c1457b4fa7826a070a0abc2dd020a055a736c6430ce9399e32192ac8d87134402185770d860342732ce671cca3e9c7d14e679cda3eb427d8e669cdb13dc27a8e6c8edf0ddc847450187b61494397876f0a010ee61c983b888670e4c219549780de004aa42c6590c15067e0b7819e8e1f1c3c3d5535186ee159c1b985b90a8e106298fc1d90565203e406880f00254aa61a392a8a5c309cc11552dd90fa21ec009518b90e221cc009486f90da21bc009419f833e462c0885081812a525a3c1c783210218a295cc0950a8e106a0b5c4f702d5477e1a482b6a03715243084f9b852e183a76dc31f052d3a9e01993509d4b0c8c17e82711d4d2d6e7528b5a9db348342eb4ea784e6014a752c5f516c11c461df82168c2f2d442fb8b608aff121c235407b807607fc01383af232247a4752839921ee1cf43a386f70eea1a6c0ef857f03d60c2416284cd24ca01ec11287a70c2e1892112c2610e2208920e9c06f03a60dc495c92e09d4b46442d191e89cc70b4c96e4e5f891e11a4a4284bc9cbb129498f4e35803207f40ef901b255d042608481569c6338c471a84f709f23e5271acf9b09f63e3a718ce631cbe13d472e4e2f8e3238d471884f51c5d1c6638c84fb09f23a9a71fd0f3094e3a9271dd1df088538e671c8edf1c7613ec76c4e399c7e13e427a8e389c7f3b6c71f51e5a58a47928c3c5cd230d527629c83e50a3945962d79164a93712fc25d84d90745526630e8dd2a92f151c0d254958176070291ac27b01bd012601286a503fa48d40245493868e09bc17e54918c22182427282df0c61523e09d8017020152362458468a91714dc8f254898c120c8414b50d1a1a20e32a43c993249a16844c75485a20e183aa41c06307f20f82a40c1990a9551fe2c7947d8b1209e482a547b8c5e13a409a9479826651de1a482b4a8eb0bec17c834302f551ce09484baa8e30764a37ceb928db17dc75f546b880a4182868c38f21a211aaa34c2db05be163aa33c90b12260e4c48c51f9871a0e2c26b91f8a8cb10241c5546383b2004aa30c5f5191d517e2fc8c74a8bb08e477b545b835202da1b7c3b106dd412e2ab904a9caf019c72b52e389ae4b8a97ac02525e94a36297928ca10b073c84250a18d0242828f7c06723dd49be1bb926ea7bf3f3c9ef47c18cfa1f029c9c1d921614bae03392ea8bc3112c2f0534580ea4e4a148c0752689080e06a80568403080c10082908743139c1d05459857223a2a2bc3751fbd51562c992a4a8a70c5c17b54518cb219229d8c3a92761513e0418046a7b707fc9ed4435886a) (ReplayFast.packedGroup 6 0x72c00784ed08d614842b487c1136a275c3fa89010d02116429389c30bbe0a842ea89a31ffa02a42e08d348bbf22e43fa89d712f2015c2c680430aea30f21cfc27104d209cc0e5800f09da11ac290822f0b3a10443e089b513ae1fd448088b90d02116429389c3073e0a844bc80570b1a010c2ba8b8885430a847e8439f92021fd44eb800b0ad217544d180c50152170462542a193ae158c2b79199097202a41cf89a281eb07942a3804d09da0c742b182a10b3a1054208840b20824b84115836104a609a407a42a18a8e079442b885d0cfa0214425831d0c120b7c14b800f021e0134276846b01e6158c29081d9001608bc9728097081a0d8413482710f9e20dc41881cf08b2149c42782b5097620ec09481e302f60a821ebc5630c61079613a85af25c901360f2804d0a8e14e4429404d863a021430482df052e03cc03e8521001e002c2b4838f03c2066439c809d021e212c421859d0b6601341eb883e83cb0c74042860905be0a5c079807d0a42003c00585690302043c0f289cf136a14e482d899303c21ce404e859d0b6601344bc83d789960df4201847d0ece1d6a026c563009a16041eb41e18ad2078411741e5830201f418e800f00161f043be859d0dd21bac11792e50d3e1eec39c836104e609a413a92370a721fc447d89cb0c66427c17c80a3014a05f40e2888280fb0c74290856900f2410411792e1045616741b08253252a09a413a80f30cbe16cc2a385390822102c07a807d1396273c3f888fb06261e7422c865702ba1ee417b8795169e177c2dd85bf0cee274203ec31d00f24104970822f0b3a08ac1b0825304d209d432f85690b66151c29c8411081603d40e58085252a003c08791c101e6086c14385630a42002c03e879d117226d43fa890113ae116434081e51282078c150817b0a4e51cc4e145278a9a1174261936d0ee50a8600791c103b215a417b8b4f1c71079648087f5001e0764005929d0256049c4e180c102f6222422e80a519b901f600791c1001615a40ae816502c20bdc3ef886f169e01f40e1812703c903d62b1885310ba20c43e7883710ae31cc22c85270f721a7c3ca85df0e9a1e042dd85c1107e15bc42383d7088200f405180d0810b15a429f854124ba03d403c8085045e0c740f0c5b304ea08aa07acc9f0a6e078492e85430a8214fc2b4800b258a0a1c2b182a10b7216cc24d86050436496418e827506be0af416d82dd05a608ac04e80f510a621743fc883110b620ec63984d50a4e1edc34e86d7256218a430e856f0aee213c41f84bb07ae04542a7c03d028103d6290800f001615a40e58f9120ea264c4e789dd0cfe3b1c26a80f5206a0bdc17c815d02f618cc2a78648a06b250445c89cf0396148400781d9001615a486e817d12ba07947178e39060a0cac0c581f9206941d6290856906261f0432b80f50f6e1eec34e86eb0316057417b90dd03ca24ec4e692b10c361c6633a89d083cb05740ec816502c61c6471c8929113607947f14f91801e002c41088270626195c3dd86eb031605740b282f7101d327e2a1853f0b3a327c7b2c739045d3b1e0e58521001e002c2b4867f09aa3b1c4c989cf11723d9431986490c9a0bdc0ae817b0a9f14042a789a29ecb273c00781d900160be40be895d1c5e38e418281fd21393b1e290800f00160c4c3be909d0dce1bac36b87bb027e1e1c08a863305f205f40e18ea91276045c4414ea98c66076431e8e2f1c7207f444d454f8176172422045018a9e111c2804c738c6618f417c883c98df07642e6824a8543150c29f82a10e73002c04e92e701410a8629b94e903c3003c2bf4085854214fc4668c9f0ad215042dc8c730ad2002c96285410a7e16e464f82a1119a31bc2a18835010a11bc1438f9103c21bfc3648739070a15a42a0853f0b72002c9628c9f1eca150c150883511c60c4c23782870a42126c30286571b5223843db810109a217dc34e9218993f150c150854111c614fc46685690b72002c0508537258a167c46f849b252a1814a3c84870bda327c654c40107fa3bfa64fcc9511c6167c46f88db0ad20fdc1ed8c9f11a213d42e486491949325665485fd19293a76111934698eb3c7c639c3f91e0931be74e83f91d510a862b485410a7e16e40058543014214dc007848718de0a8418a90dd02fa31d47638993139e2574043816518e53b1ea74808713160aac4a54c7590a6217441e82ab8c7a3cf2150cc6f0c0a126c2b485410a7e16e42a1852103b20a5c15e82db05ba0b4c63a885d10b620c43fc883b0cfa0c4432b825d039a1edc3de87330d3a4ac415582a11d8d31d624d829705b631bc94a84870c0a15a42a0853f0b72002c2a180a10a6e14841878c7529d2021c4c5899129e2228c2b785730be2263a63ac993010e53a2637c49b252a1814a3c85690a8214fc2dc800b0a86028429094eb061e31d44c989dd010e168c4eb85f10ade31bc18a829706be0af416e82f7104e057426a818b20ea18a2637c5370a82273c29f8993090e150c2b4800b258a003c86e817d12ba38c40b283f718dd31d629f85410a8653ac187849b252a121c30285690b72002c0508537258a148400785a50b42262c4c8898f0be215bca78831521ba05f44a58e2f0c7a05941118c74a9e30a5c1af82bd05ba205426a87a10c6618f417c894aa9d721742d28842a9d332b42fe8c98a8f3)) (q (ReplayFast.packedGroup 6 0x476490685f10bda24bc05185830b76172c19588a311e2097411d4635a63a3ca22efc569009a01442dc800b03260284042854b071e16942ef85050a1231d4a7445df8b4a021402881930016013405085690b72152c155838f1e7a177c41e80870bf632622efcc8b18ea142c03e82ed1de9141e2b4864b073e169479e863510c20fce0438c8a873f252c4cb86391e7a32441118e8a855715a402680510b72002c0c980a1010a152c1c781d9062a0aac17d82f90a0e142c0bb8329068a0cfc1a0839f0bbe2174425884310c220ec416883729d619f4188855f0392095463a8ca1193231fc6558cad05360fca2efc39f062a0aac17c8341068a0d8402880850326152c17d817702ba182416f829701e6002c02680a10a420c3c0c486e30dda177c37489e11112240491c80a3014a037c3fa46e98b4a1e722efc99710ea23c491c80a3014a037c3f2439f862a0aac17c833f068a0ca402880850326152c17d81770a0e057430482df052e03cc02685630a42238c41a88c311ca2194189855f247e045408e84bb11ad0aae18a8569009a01442dc80850326152c31986470a1a0bdc1b0834306820aac471883511ca219445e92370f621efc8de85bb0b7e17b446f42ab862a014404281930a96143417b834106c20ca481985090a0a18cc007860905be0a5c0878569009a16e400580a1071e0aac74e8c751086264c49788f103960c3c3c381e50cfa09543de87e50e66038c160804b11450aae18a8051010a064c2a5850d05ee0d0c1b083290c8e1414319860905be0a5c0798569009a16e400580a10a4253a4a75830f031a1b8c37587bf0f760aac91b89928557168c2d289d713c222242f6855f0b7619b20c9c051010a182416f804d0a4215a418f85470a7a0a5c07981930332041415582f705f60d1432442ab8ad2002c1f685b9071e19341558955118e252c1cf807d18ea32ac27d8cb28557003c23585690b720e3c15588e30eb61d32155c5690b72002c1f6800f08d60e3c2ef874d0dd231d4155898a8bbf0c1c46d880111a618f426786530f6e1d9c2ef475b8ad2002c1f68993139e31d41118e2e8e9b15a400583ed191632443a68993139e38c41fb8c948e9b169431e898a8dd315a400583ed04461694717898a8a53072c079852103b2038c0a2804b0566070c458893b1106097419582c102be0d6c200c6eb03110e7e4ae85a512950b3e6418c8107ee0bb4643850b18d90896466808108020ff43eb80df241e18ec7ca407d8cae38ca028c53b0ad2002c2a283ed010a003c23585490642013414385210c06197c32d807d052e03cc087839f044a01440bd834302f901461b0800b01420e3c0ec82fb1c5e38e471882cf0cae14a441e86fb02d220fc416805106920d34418883b03c620da294c30f02ca252c4ad8951010e13341be86e903190b3e466883511a62384463837d0a5108962908085009a0c8429d85450a92180c32d865f00fa0a5c079800f021e0e7c00580a10ad20fb41c7846b03b20bf417c817d1c5e38e471882cf0df60894466837d11a51bee425837d10850b3e042800f0a7611ac2a2838f0cb6148402683210a92180c32f807d052e03cc087839f0ad2002c1f682f902fa38c40ec8e391c5e0bf412980a1050e1bec41a885b109620f432b867f099a0c0c0b482cf105a070c09381291076213c162832b08ba18745b890ac8df7089446988e1118e14a626685290dd30b3c3734225844a059432bcc6d04463932167c7670d3a0b3c83d85df88be11ea112c30f1296256c4a88087099a063437386e90d3a0b3c44d827912b2168c11242cf859e07fc314439f91b627344d6898b10a60c3c26680870396063437386e90dd61d9c3ca847d06fa25c42ef82f9073e25522efc67f06520d8402888b104ba0b3c1ad405180a241521cfc1d905fa094c1cf82cf116209dc028827904d61fc410a89cb11f6114c2b785a30f010e7e33f81d906b60cac15a893a80fb002c050856907da0e3c007846b06be0dac15e82db05ba0b4c14982f902fa01f446d8821135a262c42980f9010e316462e83f718ad01f600580a103b238bc71c807d106a216c41887f9107620f433f825d03fa07fc195830320d20ab4395407d871e38c41cf80e3007a01f429385df1322205457b894b02ca1e922efc08707f2100440080f91b51149e4698087130501f603e852712a20594a2f8c708a4f003c00580f908ea203c0b28c70873f076471c8e2f00a60e7c3eb87e50fd61f2c3e9830f010e07f43d6439f871e38c40ec8e391c5e079403e839f12a2206c4548165007e2dea1cfc0f908ea1ff40fe8b868543260c07c881483cb01fc04088cc80fb316463084fb1899013602685450a92197c7b2404d863a021430482df052e0134276807d2902078203ec31d0ac601f497280f5882a08aa03ec0f503ca021418e860905be0a5c02680f300fa158c1b0827304e20e7c150858d0c610e7e3fa877d0dd61eec91b86330c7a0be43ef42a1810a01f418e860905be0a5c079804d03ca03d4139826904e20e7c2b184150542103412983610396151c1f8800f09da11ac10d800b0a4e1df437486eb0d3e1eec91b86330c7a0be44ac817d08b23aa40694527810a104c00784ed08d60a1c2b18521136a275c34084590a4e270c83b890113ae15a42ea89a31ffa02a42e08ce71a3a009c37d42a18826) (q (ReplayFast.packedGroup 6 0x150c29b890f1072074c07e88c10b7202841f941d3923a20e4492800f001615a4484864d02fa074a07ec569062e064c324834501f913c626782d10f6912b618b822a88ef16bc11744118db649c2206c5210ad203dc07f881b0a7e14dc2dc8f9100f20782205c0fb02850a861658782844b14fc308421d864a16b40d8c275045903f617b815d01f9064e007800b28e9062e0ec8269049503f6026890f124a0c4c290863305e6476c3c388c10f760784375807903150216026861080a3480c47d404d843a06c4112856901fa2d3c18a8051010a182416f85390c920d1417e82a1001e47040c9804d0ac6002ca38840d1912105404d8f2904f609dc06d840b03fa300a206c56900a2013420684110b6a4c72208c1b1044a15a407e8b4f062a0144042860905be14e4324834505fa0bdc0c9804d04f629e4a30440d83625184a38821d010a064c028860905be08942b480fd169e0c5429c8649068a0bf4150804d0016026c13d827701b6102c0fe85fd17f5102e45c85a111690876112800f23824d1a0d8c085001e014430482df044a15a407e8b4f062a14e4324834505fa0a848e0804d03624d1a08fc037023d06c611186350ad216d40adc5e727e503f615082250a72064c02880850c120b7c007800b0ad20aac0be80fd00f2056c33e831103620874206840b0c7a214c03f87f108220bb40c1815f1cf635ac4418223021e48341a880bb01723bd433b85290bce1752208c2250a7202140ad840d081618f44d6819310a603f4005800f055605f415091c11c9211dc2ce84110f3a11d4721447780f212b2205c40d0326089429c82a1055603f40ad81b1043a01e4005800f02fa47044aa883d08ee0b3c20584ad8cae38b223bc955001e002c0b092ad10dd1036007822523823bec1dbc5fd1e5d0876005800f02fa21844e8896103a7059431e8e528363056c0c982250a720aac0d886390c6e25520d8c2a102b60c4433e80fd0016003c0c982250a720aac0be91c100a2021430482df009a148432987b10f7a1efc72981b112aa20f403f818302c21f7c437800b0ad23cbc6be84f7011a0fbc79241b18c1207642b4833128e22da4745821d044606c43998f3d10a607ec2da807f11621fc42c1942a83630cc42a88f750cd5056e005800f0326089429c82ab02fa014442e895d139e05940ad89e10c7e394a0adc051010a26d41128539139e002c0078193055605f48e0895d10ba0594724845d13860a8407e807f0fea01e430482df0ac6475433a92ad09760d741b08131052e051407140fd8016003c0c982250a720aac0be82a12382014404285630a4203f442e89b512ba273c1878165031639240ad86e309e2117431f86ed1386278425d8675255a045419481b1111103f60c982250a720aac04281d301fa25444d681650c7a056a0e9c00f0326089429c82ab238220f4429863d02b632442068163a8763cba0adc00b001e064c1128539055605f472940fd844a14e402880850c120b7c07e815b02c60a5c1ae81d30c7a18e438c41d380a2021430482df01fa056c0b1829706ba064c11285390556255431b867512c1058e005800f0326089429c82ab02fa0a848e08051010a182416f804d0ac603cc14a87c10b3a16840b1895510da058428381d3059f391c27a8e4882c7002c31e86391396220c4e8815f0a0e026c13d82fd0bda0d3c2e488fb018e26740588cda82b703f4112853902b618f431c92ad13a1056e0c982250a720aac4aa8637255a258207ec2a1062219f4005800f0326089429c82ab02fa470402880850c120b7c02685630a4248dc3d887b70f761ecc3b4876d0ece1bac0c5818d01e603f407c829706ba058c4aa882102be056c44181c51922002c99141638396003c0ec800b02c605940b0880f10de4734094811512a6153422e84c30e5e12b427e8edf08ee10841d592648543089429c800f2382064c028804d010a238c46982cf05410aae007800b05550b3e026805111c6064c41a8313044a14e446d80850c120b7c290800f001615a43198b4f0c9248dc18a83450f760a5c17b86eb01e649240bd42a1801e002c15088c705570c54a3a42a191b620d4007800b05d2059431e817d08be39ba112c19300a20134042800b0ad20e3c2a580a10b720aac15088cd11c620d446382cf01021f5c1db85090b3e237c13d82250bd914261db8f0507f23bd479e8f1f05da142c72643b78a1232a463a42cf809a014415088e3032620d418982ab118e021446988cd0ad216e400580a10a960e3c30482df0ac6148416786330c9648dc3db87bb0e921bac0c5818d02be322c07980f910ca167c94a880111be17c42f691cd02b604a42c085c9007a235c46488d107260eda167c2cf19150a861558569009a01442dc800b03260284042854b071e0a8442e899312ba021c64585df0a120b3e1678c908bbf320c1fb8c868a0f195c63542a1855615a402680510b72177c4a582a10a0e18ec79e450785420aac2ef894b0326210c028800b009a02842b485b90a0e003c2d0898f0dd2079411187e51cf63a2c91a82ed1c5a05e40dd86748dd3252c648800f001631dc64082ed0cae4ab40bc42a18556177c4a581931086148404280510016013405085690b72152c28383110c12158c31985050a1a48dc3d887bb0e261bac31a85a1131e3a740c5818d02be03cc1508875252a) (ReplayFast.packedGroup 6 0x7dc28382a3084a37cc25081b724ea2592283d35d03d5109614c82a321d637ca210d47103aa3c5c01d8e891af6008c77c8183083e003c92d90010eae12841f184ed08da45aa0ead47103aa108401b81a11be507561d2804900c6019c6478d03034246dc0ea820288430e940248e891af6008c77c828b0306107ca388699000e1d5c37b83df07e20e2c7848b630bfa07dc0ff8f2d00b23cd425b9406809335ec60581550092340c033842103423c5a024c1551d1251c460581fd005a35ec0c1841f03423c5c21080691ca206dc024862d046612844b24421a8e200b474480230306107c932869907621d5c8178f08809351c40aa81a11e2e3a2460581fd005a35ec011841f001e002c0db80c10192012487594c705320e3480b83b11e110126a38802d1d1212848fc839d1e121cf41d8804883430134a6683a482ab302c7448ef91af60a2ca3881d9057237cc151813b120a055440541839df23a24a38800b07463c5c21085bb084e141c2ef8d7b0516244c94a86570dd223d421282391266340c0f18b1d018a229c16d818301aa41520c1ce511af6013464781a10306211a32bd29503b2423c12545df87463c5c21084270a0e259c07987131816051432b80550bbe018c0338c8f01aa340a32bc50729b6109484d45df87463c5c21084270a0e04544b385bb28e200ec5b28ef916c212841ce86e30e8208cc3a986e922f60f8c21281290d060fc44998819134e0e2c14d84d3027e154478486d724351086a3883a31e2e00ec74484210852019c2ef84a122220fc41c590f91e11177e1d18f17084210a4283896700ce028c79f94710076003c2b48657084a04d433187190bbe461476c4719a136302c389c3b1042e3c222efcef91d12003c0058d7b0516008c4898699052e1d5c18f83150bbe0f8a331c5071df23a2416e814712260a2c6bd44258a0e3a24a3881d90692049c15a82d5114e01642124657801e07642b481330c5a04dc2eb863585ae0d2c15a45079df251c40ec865688433cfc77c947103b2002c68187190186108428386350caf0ae46f982a31265141e2838966884b07f460544218016340c38c80c31e7e0e8c78b8421084a1c4c250875b046651c41d18f1700763a2402683710cc63c2426e84db0a0e20444bb91210e7a1d1c39a869b2352468c1fa91a68a0f3a241d18f170cc63c24026837107b20ec432b8c0b1e76105c06a8507191d1c4e1d18f171df251c40ec87128e33340c79f875b048e3be438c93fa8eb7002c2b485d7018e4ab433887198e3201341b88ef922d61d3626b84b32306070a38cc04d06e2003c38c8749890211a238cd41b1e591c4e31a82b91be60a8c375c939072624aa374d471001623d406382391a051b8ea38803b1d121e344b285d903ee07fc2c68f348cc749741c6465789b647e4a228f09075e3cd232ac4df09b211a231dc04d06e118d600781d9001615a409981370c5a0b5c06382b525ae34da316c00f03b204cc8bf81368bbf13b40be45a18bfa387a2c3c1d9007a010401f890b1126161c10a454b88a614c406786550f661aea23cc45d16da11e22a1d3d11ea9150607f80fb0ff1142e16e94888a13003c0a8810e89fb076410a84e705c251f224fc1d91aae356c5d48d5d076a081444f4497801e04d44d989a9103624dc08d9498881b0f4c18b840d17c22f8c1d783f2881b076418b82051cea0ed41f9c9770ae625d218bc8b5116e15c444f422584e241520e9d2e5045a0c94305419993420e4c4bb41939f5a071203ec31b05f101360268e7b00fa121c0269362810b25842e188ea80fb003c042853b08d615a4005854507da0e3c2a4804d0cb60fcc3318199032608bc0be8e2f10a6262c46d8955010e177c03e90471e7903f67488e9507ee3a32026c1d3081a03f42ce804d001615a42a2853b0a82066448783ed071e08bc46082230bbd074e206804d03a6089448741d3809a103449280fd0b3a167c2d28921118209d41168323062e13f40e9440d809a142c308849b0a16127c284840d05160a2407e804d0a42184424b848708de150c6b68d73004e0fdc2fc93cf132646c442145299fb20622285c509081a0a2c07e859d009a003c2a285410a920664089850718a51426206828b009a003c00585690a12151429d85410a920fb40898d708a131034145804d001615a428492c50c211426026940f1ae1127e0268224881b002c2b4849f081a151429d83ed1ddd13f629b8610893f03f424f84fd1902141e2ce822307fa493227ec49f01fa167400585690332021429b854301420274139822d062e19342438efb0bf23bc20ccc00b0a92028404e83250331127e02685450449103620680f3009a002c2b4861124ba121c24f8eee881b0134308849b1ad5066e0138fdc833309cc11640fd8332126c0cc80fd03360a2c2439364833715a40cc85410a7e03f40cd85b90a6e35ac2438ef10bf23bec32683170ad2066429b854101fa121c778804d0bf23bec3268649068a182c29f85b90b6609d42a1947105fa0b8c172862d081a3bcc0ff8830833303f40cc819b07e70134a6b419ba6663bd20ccc04d001e406c08940fd809a003c005856901fa0fcc08981990336151c29e854903c2243c1c783ed0b7231d464543f3809a03f448a800f0c22197c32d85450cc635dca51838f1e5211d478240fd809a002c2b4853f0a82))))) (q (q (q (ReplayFast.packedGroup 6 0x16a42f885eb06ce165c8da51d786d649e42f84479889e0df407d8478a36b49fc332466b867a19aa8d8c4d909b651127f9cff307b946b62fe8c02a01f49748074bff97fe0dec5ee947103b2301410a83d303fe469e1d7889ea33307fc81a518d8b2651428bfc5fb1819440e1d79102a28300e494c5139a94a07d49198cb2a26f01cc9234f4b84be3d2a59ec09d167a027a891cc0d0be6302a845c3af21164b02890c4cf251512ee010939688cf13dc92843e3a3f20e921cbc4bb07490e161d8801b005e0e5c1f184a109da0e14237846682d7072c0e4816a8e1f01341d291cf06e108262bb84d105961c3c10450f989620dc2870c5f51719437698b8b86a19701ac89c50ab86f240a26c9d0ab1842005c6c950ab804a006c5db509d89f213ec78d509ba616348284bc06723e541f6236853788d214dc90b83708e530ec499a4723860209fc394872305dd097612e830906b541ee161811b027d11ee329907908f5398e18a8e62a0ef4af48ac90c109ae35f283ac3750ad93fb61fc8feca0d30d741b38248a0b718bc24a9136a0a3120c95f5047a42e0e327bac0bd259d39a621683f920e52f667ba81e897af2f5c1d78bd897af2f5c7345035a0fa077a819c3cf00b140be0bd8da902f9406e1d881fd212d405e1da8207212d3ff624691829fb317ec2fb8fa09fa3386c25b8fa49f5b123c8c14f95a31a043a7c8c4dd021d3dd605480469ecb143c2354e3986a2070a6aec5571c711b962ab8d5c831303e429786e503113d2e865807f23690f9e0d2809f07ce01ac22041bf82de06fa158c2c103c60ac2219c44908653c4e05d92aa9dc319ec180863f22bd189e2a883370c3619ac89186269dbf010416184d302813b6621680670062400a655c847195634f2763c34f0ce93aa6242838e96ef0c6c17e46c188ae134c02082c901ee42aa1acc08101ee2dda133d22d0d82099a1aac35506ae0d6474ed22302852a8693e87990db604fc0a1804115413a56247906a9d270c4c9434e91839614d48cd87869d1f132c1be877a9d1716043434e7f864e42021e3c3c707190b2e16586289cdf18ac1b84e6d865e06ca726c5ab0bd938e630c866a9c6715142d585f122b210726efc11705860502266c4cd23ad376e0e4844d014e157435f4dcd82be1564827460d850e188c237860c82b30b9427481589b530d0c0e34d7d8a7e0dc26aec6210cd510ce2aa84329aaf156408e923e9a6f0d14736426788b2099a642ce7f1e26088c642440b8592102a69ac4dd06e134b607d8ce69a3b04640a04ce788ae0b241b44cdd84723412659c31506820bf223fc47f06e132b600d802116f92d962728370935b26b45b287ca99570a9c8284ca983b22f6c42b4ca1992a45045e94c9f84ca097446f4c9991ea267c2df89a6992b07645ed8c77855a307263ac93303c623d23b6c76d101531ce2e5824a98e307641b5835f1fa6092c05185bb235931ae40c804512cd317677082071ced31663e98053114e1ff444b800f001604c443180c3022e029c5c84c4d854a312e6fc84a51bf930f63108df297cb1f4c5f1c041113d2f6e15382a317ed2efe0ec8bbf179d2db60ec8b6d13062efe5df81ff17812db60ec8b6916da371c5d3c2071bbd2db60fe8b6c96f707645f48bdb13ba0a944954b6d840a0a947594b69a62607f41038ec496cb010c4084b619aae08146ae439f919a0e7c4c9491d9276247413f8954963b30742fa8c1495ef2c748708af70516225c0ff8bb8963b24144498983054a07fc5f44af785160a945de498383b2539a430c86113ba2b544c18bf295ab07fc5f683af17dd27860ff8baa93bb2f8c5f28be090af215c5ef49d185da30324e7c8a7113e0e4c45649ad807e01143f0486190c221b442b41858616061242ec2f910ba2414449890b008a2f7442b947103fe260e1528c4090af076442b485d90ba225c44f889b04fe236e4368c0f18220ebc60b486d9e960ecc1da8f4490c32f7c74783b31d2521760ec885d118e24a44a381db008a2f7c5f482a517b521760ec885d106e011413f88c903b64c4a42ec1d917ba076c461827f10af2fac0ff8c1690a7057c6e1484785460a946a74837912e0114495449f893e242a3dac897023622b224fc1d91256227c4b6896902361dcc07d87b5093d1fd641b8393114e1fd44684837915a235c3fac04503b62efa3dbc4bf0fd61ef43db47eb8fd624e408b887e8fd7046408d886a8f7b381c70883b517911ede25f81d91542227c4b687731b9a07f45e447b583fa2e9a3d8c27f1a811e3641f884f0726211a3c1c0fb01ee212a3c0c62f0c751df605e8fd28ee7376c6f084a51bb91db63fe81e310091d9e09884be8eb72b742958ad48e330764a174713820a0a5a374c5fd1f8d1b8e7af85fd1f55198e007800b05f60d04a6f4655a56e17422efc5fd1a59012677c916b009201341b88183801e1952024c1830092003ca0d8f2d084b123c23441d5801e120c234418383063c5c77c863b096245aa0c1c183084a0f641c881d5087d10967449471009a07dc0ff8f350b1e108626d837083ab060c20f9471007612841ce87470d36012477c8e89201a0a641518df303aa02ec0db81291ca201540348c0b00321a620eac04d001e04c40a483708093060c20f8ef91d1251c40058d7b0092075478b803b0842018c0338069191e340c72880d50406) (ReplayFast.packedGroup 6 0x16b432c85bb06520d2c465851712fe09544b985571dc111e6409896f002204d42b3892c82cb207430181e70022441c27284e909c2136c2b1837906e60ddc0b28059031207cc12187ed0be216ac2d686590432145c3d88b3b03b6200c46c88cf08f223723f6c24303e6004409a827504de08643d881db118a200c45f88d9023603ec0f18d3c8f63004409a88af113a1ffc44c80fb0acf046c3d8424383e60dcc1ba83b513ba1fb43ff421986e60dd446a866111550626317890703cd059640e862f0c06079c008910709ca13a427084db0982158c1bc8375001a159c1bb82790be217bc14785ab0b5a196415885170432090c0fa834b0692175c0bf843f29b246dc0b288d5109a4b744c289af010e0584636416590aa26344c4881710ee233c422894d02ca0b2408c830303112156006801102fe0de41b98377089e0df47188885137a23744ab89d310aa19ec6e6481d8c5e1394270856303ce0044301837906e600341bb890d122e202413c85f10bde0a3c2d5865912220ac428b837d0486247c0fa8e31069205fa404c1e709d2180c40484e5121a18bc26d837306ea016444a804513ba2074483c8d303e209bc1a3828e91a7136c008947b057120764048895008a246c008837306ea04d448381f302362b545e747ed86e60dd44368045113a09fc44c435980b221344b5881d130a245c45587ed008a0d622d4c67b20c5079e30185a90f02003c0f391070c611d6e2d58416893f19ec3bd41e78b5207643c082af043a079c24f875b09b6138427484e5100e20043fe83a5071a204402c86608eb71e04318449f8f0218c40ec8781055e087400784db09c2127c44988a901f651ec69b82b911361ed43d88896893f04e4272805909c20e3426d83a503b2127c4b488d3122a19860ed83b4893f04e4272805909c20e3426d83a5001e11a40ec947b05721984022849e8cc3076415c89e110ae2efc07d8bdb1209079e0f385a88bb303dc07c8914899f04e45f28c58855f09e4109428f8be2198417e41e7843a1e0400781d90c4615e430091dd0c623a2ca5484c128f60ae4267841f23d621740f3881f100e202c4158801100a155c310830904aa0a3c8258b4b16d60a2c5a2428f874a0e3410e81d90bb216ec2f785eb04f609e42d582ae83cf076415c838d03ce24dc4d489b9023630f20f3c1cd03b20ae41d2821d03ce271c46b8939123223e418482c301f609543ad8cab207a0a3a0f3c1cd03b20ae410e85d903ce046c46188e9120a2514184825506760b2407d867b0aae0d6c3bd86db125e102c2d585f104f220da0f3c1cd03b20ae43b981e7118623a448289450612095419d82c901f619ec91e41e792e203ec49388e70c42078c0f38e0b1c4247a470a4971908e350242ec1d9057225f44b4890b125620444b680fb023618846a744cf83b20ae4026800b0ad21fd42d5865907d6145c267897112c625a44958967102225b41ed845d0236385a267c00b0ad21fd42d583eb074a0e34267881b103e208440a881907b60df41c98f868feb15a490385ea899f076415c83a5043a198432c84cf06c209ec13c805b10b9133e0ec82b9074a17bc10982fd219e01641a687b70fd61fd4a3343b593de27741da83b11d45102e267840a93df2f8474d82051ce927b60ed8ba913da2a1c07d8a3093db03fca5d49e1977227845d449eb86fa14ac89049e9a62e30da4f3cb7d17122e0c0ff83af16fe4a945c2477b889e14ac747475b8cf60cec856471f8cf6457a38ec65f06e11b6626584d3147d15e627482e50c610ac61718212855f016c15782b113ee1c742bc86d914c11c7657a8b151626076c4ee46d98af22ca45919293160d15e64ee8ad517e6078c57781db15fd0ac636c871d056200fc2bc89dd15aa2fcc61181e306fa2bb40ed8afc8af300fc267857915f62bac58580fb061219ec19b923a8af30b3419981e325222fb45f98bef023615e48f3910285630b340e6875b142a285c50f8a2b144e0c24199811b29921c7c158475b808a277456a8bf31846078c1be8a188e3b1c745098a1d1442076c02289dc8e3b133c01f871d161e2bc45808b1901f60c2419d867b24751c764ee8ad518460df458881db15e51b6636c8a4914a2295c4f78a4514b2295452d833b058e14ac22781cf0612130ca5b46d98db227a44f689eb13e227cc0ed81e306fa39d236cc2c1039e1b645298a4b14c629a45238a5d0666130c33d83090a56114c39846d98086277456a8bf31846078c1be8a4c855f016c50582af146a290c51c8a37148228f451d89e7061219ec19b82bf098614ac22781cf0e610abe26786d9055e2aac5618ab71582020c69646d9899e07345018a071422281407d852b089e0df433d877a855f0b0c26781cd0db2115c157811b15ce2ac43ad8abf0cf60cdc18487308db30b0c26781cd155a2ae45638ad3061214ac229867b1eb10abe22b80411dbe277436986d90dae1c7434f80d3055e2acc0418ad6855f0b0c26781cd0cf60cdca64921d055e0a2455d4a0b955e2b745628ae1147e2b2c5058abd023607341618edf06121b5ca644a4fa1d643447d349f7949e27dc5124a4f808600fc5304a1b80b62c1c55a8a4f16062a7c50d8043022e2f245e783af178d46d60fe81ff1809317661f8c5d17e930fe0fe81ff187d363e5d883b31b1d19be19b866e8b53475c31885630ada)) (q (ReplayFast.packedGroup 6 0xf3c0ad800d0b2619642da8609284e0b7c9158e39255607d486d826f22b507d61e78e3902ba196430490430b26056c1ba83790c5e0dcc1bb86330c9a2d3c0b8841900f207d44e291b310a107d6a1383cf0cb2182495590430b26056c1bb8373169e106471c864d02e2158453c80b903ea00441b884e9021e0354315837507e20a1c35482948ac30b7c8ef43cf8cb2182482185930b6a056c1ba83790c5e0044a1382df0ac20f3c95a93bd0c95158609b813309d215843d8918c8ac30d2c2b085e50cf118be26d84b8879f509c32c860905be410c2c985b502b60f3c1bc837506ee164c32c862f0eea192c3bc87e3087a179c86d4779801a031c061826d19651dd61bb83730a7210641bc8011001a48ac32380c30a3202540bc462f801a463492a922b062a0d1406380c304da0bf21e7d0430b2619642da8609079e179431587b127e50f3e2c986590b6a1824a1382df079e09e43bc85ef227207d42e5864a879f196430490430b2616d40ad837506e60f3c3ba862e8ef3164c32c82af0b690f3e27283ce8eeb015c02c923509d21052317c15b06f20dcc00683772086164c32c85b50c12509c16f8159212a1dd429c84190a321de431782968eeb056c00885930cb216d4304942705be463492a8315068a0a5c17e810f0bce4d440c787748fdb012479147e789520ab449c47d58a5a11f483c865082b74c5c0ad46a98faa129c2548e3f1f1a1aa47d747d588b60b243ea84a521e62f247088df91c0e081c84947d597a6374c7108e0b0036405a188c7d506e1056e2c986590b6a1824a1382df02b6164c2b6804d03b20c4425093f508d2410c32c85b50c12509c16f82950c960c5414b87ed1cde1f9a3f6c17306e213a408747e785ee1f8c3ba8341219d0a5625093f508d2164c82186590b6a0fc4304942705be0a1c1b8862b09d213941578059071a0e94a3d87e70ce2179c17e82951b261ffc3f684ab18763ab47e190171f311ffe6e78ddd1c1e382480d8bcc8fdb3d5c7508fa91b3e4d7c76947e7a86617ba3f1c5391d551f362248e908eb71554224867d1d2117a62fb8f568623410c2c986590b6a1824a13875b0a720dc42c986590c12509c31984c109d2136c2f4831f0ada26a4188881f01f2213a2f4d4270cb218242f482df052d1d6e16f859302b7463492a8345062a056c17e45e98b2619642da8609284e0b7c14a875b09821f348c69255068a0bf42f486308fab01342b647cd8eb6130482187b18a720dc23adc0f32086164c32c86090c661d6c29c837109b60c442b647758bde0d8417b475ba84e0a542c986590b6a182416f918d24aa0d1417e85e70cf10c464d489c311ae0c4423dc52d08f51c7602289ef184607fc5f6470da51e1354352d0a7027d19be03290e282130b74084465fa212119232dc02f0762109c8c0462f831e29e22d6c2a503d50a76026838d0831077e32c865b0835011e00c8205076600bc25392f10e1a1cf4154829d0d4a1bdc3ba804721ce077c2be825f213e0c2493343e3877a0f8a2b3c14500a90ff606192f901890e1e00494d483030064886408b8d561cd404583870302493a044c22307fa02222a4c1fd040e3592164cd450592353a29dc6210cdd102e05d81c686b3158c8cb42e587261ef2171c1f504250b262528d488563102c36e90c481ff03fc3ce428f851e0ac4296852f15210ac61478a8f0a6a2cba147c52b0a6214cc54b421985e6192a0f7c0b92309062642087c112f505960b2831b03120b8c13c82b105fa079e19f92d88313180c0f380110312441c27284e909c2136c2b1816506ee0dcc121856706f2003402c828f04f6498407180a129b24b6c0b794e303de243446588a112d6204c4b789732316076c08c845d1b9d07be147827b0bde079c0c484e909ca498486f805909c20ddc1b982430c06159c1ba853b03120a3c13d860303ce0044883856706e613a427280590bde498486f84e106ea07bc404821905920a2c6c78d9485930dcc6ad89ef01f61ffa147c18909d213940f380590c06004488384e102ca0c6c1bb83730486159c006809f051e44141ac82e50592016431742c985b2524c0f88549112a1f543ff8833059216b2317c1f30a9222543ea88990ffe20cc15f85ad80824a322a4c37306ea0ed423c8ad5184511e602180450f990a3e006809f00ae00441b98375022244141ac82e5051e11e41be89dd00861f9a29dc28f08f20ed2172c0110222015c48688cb11421f8c4f6803f102506260b2831b031218c41af82f8831319642f8836b0c6105960f3837706e6090c301856706f200441ba800d02ca0f3c2d6860103120dc429d85490cbe196c0be92050be238c40f8827b123e22cc46e805703b627ba121c5450eb506260b285ad0312079c301856708f218bc17282d9048518be0b286308b5b0b8c318456784ea16b42f84479851e11e40ed891706fa244223cc8d506fa233a147c8ab06fa2292121c1f306e60dd481983b5048622520f7c37306ea236a0c4c1e706ea0dcc0b283cf0c0624344a48189125a09fc0f782e304f20a3c2f792df056107be1ba8373079e24b445081f316d207bc38e85f083df2284137827b11de015c0f18bea831315840b2c1e70022180c1bc83770ac6136c27084e909ca441c317881d02ca25bc4b588131292073416480fb08f2234c0c4827903de17c42f7828f11de) (ReplayFast.packedGroup 6 0xd54611400d8c66167432c94270b26182416f815b063a003407a85af04ea0bf4194836306220d141a18e6327ea15b414b822b071e0764026807903ea0dc45b285bb0bca13a426d947b05c6043c02c83a501260a54495889f12da20441ebc11b16d90a5623c83d70f860a544548a1b135224dc40d89f7252511e60ec88bb128a26b443043d78cda46f42ab887e852b1ecc3ac82950806264a1e7c04d03e90c462c986590c9619c42f7862b06210d8e1a783410c950d5656a89dc85eb115c22c844d16410b361a1817703890a7613285e281eb19642c985b30c1203d4315800d06e2013493f859305e906fe19f82b481eb19642c985b3001a509c0ad831d0c120b7c2ce86330c6215e49f69491098214341b181bf053a103ca6282910efe158407a904108f216ec33c8361045503d63bf81f700b60b341e781cd008a0f5c29e85e70bba155422480f506aa28ba2eeca930bba2cca1aac1cd0aaa03d454d8b0d0a5e03e405483548bcf2a6459c85dd8f2e1b743c3453d945a2a5459b8b351662115c33e85dc87af011429e43cf83ee016c1eb8457079e28cc5388a7314de29ac34085dd8aaa3a421e7c457039e177453b8a75079e29b22eec0430a7b15d44f442cd8efe0b341eb8a6114ce298c5328a5f039e14f22b0c27301be0bf4039854986a2031a166d2a305990a76a1386590c120b7c0ad838d0ac60a7420c834504510b360e6877f0a920b341a88e39241a0ad452742cd859a2c945128b23163e2c9c5838aa50d0214d42b042cd8a5e03e41668a2916562cb45908b09155219f42b0c3390232376a166c681059a285c5118a0108960ce40588a27039a155408c86be859b0994166803f153a116474e454993fe2a2c5428a89151a2a1c29ec459079f15541e74539972a2e840ff8b9288f314f429c8a0515a22b345678ac90a6a11e229cc5490a72115c33e8e931d221ee43ca927d15c6155456c4549941a28243ad8a0e8a7b29f453d89fd14fe2a0454185550892073c07a453995be2b9456d8ae90a5e11e2290c5550f9911e62aa90a087af27e44f289f513e21d6c4fd41bf8cb25244a13860927da15e416f86310b2616cc0df864d07ca0a76a13815b063a196430482df071a11e404c829720d6043c07383d6837f143432c8609284e0b7c31884c129224fb42bc85930b6600340ad831d0b3a0d142b2822905fa19e413985bb24fe016c9fa829703b20a74079810f056a51ec21c81bf0a7226b42908ca90fd6202a29cc8970fa622d43fe82c3154114864d68bbe8a1b509c32c860905be056c2c985b30c62192ca4882270a42509c32c860905be056c2c985b327da18c42b1918d2922089c286903e8a430d84a294227a31a19642c9864b284e056c30482df0a2a436c1c6822708f11436207925920d6146225cd3171a45127e4f0854916c10f3e26180f486af0294698411d835212843f5811d10150a56296865081eb19f429683ce801b509c0ad831d0cb2182416f859306ee0dcc1bc800d01ea0f5c14a8275044e0d5c2d944798ac6106214ac2df05fa0d1414a918c87af164c326829587ae14620f3c2750bdd06262af877a81eb1964a13860905be056c1bc8375063a1674319862b01ea16bc13a85830b020bf41158189068a0d0c73181e706824964079847909720a5223cc0f3093e0044250813708f1127e43e888b10ee21cc265837d0fa911e623c88ef114225fc496862103c604746f044798ab207240798479136e278c24f899488f313142ac81c901e601e43e083d111e621144528931020a024c23c81e3023a016c5e043d18cfa113c29883cf8e5e1ecc3284295910226244e289ab12de27240e4855f079d0626a13815b063a03d413a86590c120b7c115807905fa0ca42c085e50b5e18ac1bc83750b261674319864d0c96453491584b90d0607d492c85210a7a03cc0c48295110226244e289ab133607242ae83cf8cfa1dea14ac189098a0a5441781c90d510a563e0895f1286222c182815f1aad03d632c85930b661824315800d06e60ddc0ad942705be0a5407a822908320bd629c93f281eb196430485930b66509c0ad862b063a0d8407a42958cb2164c2d984150cb2164c2d9831d04560d8413485d320da514c5a7400d86e60dd41bb942702b60c7432c860905be164c2ce863302ba0a542d982f506c614341e7800d0ade18ac2c6822905fa0f4420c92e104a600f429085470cf216ec8e19259243e03cc05185610ca21e743dc88590f2a17722b0c9d904ce1fda286c31d001a15921b1c34f06c50f3e32c8609284e0b7c0ad831d0b260a542d982f506e60ddc006822906af0f5c20c400d802200341b0834506a208ac04c817885eb0dcc1bb85930cb2192c8c682f50a7208a420c42958b26196413a90db05fa193432586710a1a07d673785ee82b71964304942705be164c2ce8633208616d40ad8377001a0dd41b9801106f218bc1e781f5052a48ac1a885610c9a2d3c20c83710a3201e426084e909ca0574a7181710cf2026c2f380e105fa00f430b82ff0d5246cc4bd89b7134a271441487ad0a5e155422480f906ae4192354c84d10be214442088490cfa14b432885550892466a2b0c3cf2086056c1bb8379052a0d442c986590b6a1824a1382df062a0bf42f38682852b164c32c864b231a14e40bb851883eb0f3c2c9865903ea192c8f0918c83eb))) (q (q (ReplayFast.packedGroup 6 0xf0c1d2805900aa385413b8213057a0b6c2f384c902821b6c3d483550c4a221a2f3ce051022201c1d7828b1c16085c6a743558ab2132468e86d30ed20d521e1c401001e04dc083811d02c2381431785a082c300f42088401020e047400781370092058431783c318960a94435880b127e225c2ac84c905a2347402790d50bcd0f0e02683c320d918be007846d030644220b0c4010822188c083811d001e04dc02481d9074a016402a827704260b6c3178df9094a37f40b0846c8c5f002c152886b101624fc495890505161e3c2b8893d0bde172c2e488e9018e24cc0588cce8c4700f4083811d001e04dc02481d91ba6372c152886b101624fc44b855909920b4468e86d30dda179c13b804f04260e9416d90f30c16373c320846c8bcf21ac0ec800b0fba4884474834f0b9e09ac061824888231004083811d001e04dc0fb852d00b2179c6e4800f026e0474296803d03fe07ec7108dff054a21ac405893f0992104468e45e7801e100409b8107009a0dc40ec83c303061dca296c1d9177e179c296411d823a1fac3fd4401801e076420082d702660ae230fc50d0b1d179e0fe8ba68af3219c08c88048a5b07645df8dc7040a3742286c4df0c1d1006024834b060f076415a42bf8292138c28641078092003c0ec8107026e18d4099428383b20a0c102820719bd0a0e0ec8ce503fa33ba084d47128ba33ca083c10712a6076415c8939050604220acd47102af0a946f941098c66041c08489c1009205643208de312a6270c18381d9057224e443f8117103e13a48e680f30af20afc4d486110a5a055c329884f0f76057c200457983b20ae4197c37b127105660ec82b91272254c43f800f001626ec0bf81590bce15e2084c1d9057224e4083895310fe0124007800b065e042432089bb02fe05642f3c1691c790426311860b10fe076415c8939022e207c31181090c110cbe311832f020e254c43f8049001e002c2bc86410bce187c2f1817910a6213a30fc6230c15179e0ec82b91272254c43f800f001609fc48c85e302f2213c0af84c28bc70c7c84c82968af3076415c893912a621fc007800b137605fc0ac8169098736fc1528dc4865f21fc0838953065e0724024835f06d60d9415e8781138215e440f84c312320b4c16d89390fd622b413285e3060a0c0c183884f11ae270c1158093043a014c2c58b6c84cb076412b826511f231cc4df45e389aa19fc399872b0f5600f49398b6c8987076415c82870f02041c4a98049098624e22bcc781020e254c02482d705ba24e448c84c384fe05640b0c6410c1505664a9887f001e076400589bb02fe05a472c8dc3055a38da083c4c310fe01241a286471376058432181d9020e158449c929d02b1158680f9470820f51c4007800b0f024c7c49c87eb0546207c72084e9239a05ec0ab81070c21130e0248647001e11b4a098dea82c305740b082f70632213a0acce630c15012602485f702b112be4b0861912b50bc61788726884b12942548de68593076415c8937120a003c08e880b022203ec16441598092130c0ac84af001e04cc09b82d7037e15a432584a50cb251c47788e7b1dea00ec8b791f708d21094a468e411dde11bc6b58eeb21fe008c8b344af8956378a0acc4c3009205640ec84af057215e42ee85610b49177630c861d128916964ef8621127d15e60ec82b9001e37e42bc84a9023a25147ab861908d224fc0848e5f239912be0078133095e3bb22bcc1d91bf20ab47614561874a155e272863a857f03cc3008605020e270c48c884f057e0c3438d92368987271c024800f0c76130c0998555829214f627184e90a1b142c30744c383b2130a266c0671ddd130e15c861f127101260248ef8895f0e9423ec4e70c75012600780491e4647dc8b543ff801e01246818f2323ee532c79684a71e2d0c0618a829682b322340ac830110fe076415c886b0c4237cc1bdc2a328e10c0643f81d9057221ac3108ef882b3056443d888d10fe155c00785690c66045431681370266219c16b833b037e192c30088870c32131c6ae87c50ed6506c2574201843a174a0acc88d10fe003c0ec856908de11a410081590c9e220c22e8301057244540df430190fe003c0ec813710d618847b98edd0546387a100c88d10fe15a4319864b04021e040df886b066e1b943e187c50f661b5c0df886b1112130c2378611062a48dc14b882d01e6041483d87fa837f07640df420188de18220acc00f10fe130c446867b0aae002c319864510de0cc40ac88870c3235743e187c50f92408c3b2869d099a21a410092b10ff50806237804d0a1603cc082882d0cb2072c182852f0d42063423e807907fe0dec20e887482b32234007800b0c8a21bc198846f08d219ec43f81d90f02180c434830102b2188443582b9056a04cc1ae83610af2196411688650c2e08040a2850d1de23a041458d728a1b12942864201a8e21e040ec821123a6218c07981db04022f72286c46f257a45640a28efd08ea35ba0acc60310d2003c005864510de11bc234887f0a1a04dc435827f1c0a3dcc3f584a70ff63d7c2bc92bd02b1143600781d9057204cc274863a88f30df407a40998b62026411743558bfa12ba188c5a30b4a275a171c1d9116a25d446f866112410b7e64c829591fa170c2e089da82b71a0433f89d481eb07641da80f5040e07f476740f583b2) (ReplayFast.packedGroup 6 0x102c17b86090cf2137c92e85c90b1e10741eb80830b3e152c451440b878e1e04007813506be01240e380bb00a63e9c33e85a502a90f1e1af8049001e0b5409a881d08160d941b5822d0016012400782db021a207441780a105aa04d41af804d03b20dc47d381c70522035420b821524ba0f1a419c1d91232241423e8496905f1e0416a82db06d60d7c2b480e301be083c02780b9017617c42ea8679105b15a42ea83a50b4a0b7c3e6481d801e0b6c16a81350f020d941b5822d06be0124005809b1f4e45bc4148083103a169464d85fd195d20a63c0804d083a4974307481d9c72205e33e860a8f5b2dfc89e8b7c85ef0d941af85690c9619240bb82f68d7f1afc40c420598ba1eb473b82051d61204e3f294d8901315a43ff939d0ad216c43258649068605dca2948038ad247b4138864b064a0bf20f2c35d2741020e04181e511991ffe2b494368fef10a48c047e58ad205c40b7864e8faf0d2418347d583b202fc12647d1a1f607722eec1d9069245f22d2c5dd0b4a27023e6cf811d6e3ecc6dd87c38516519a30cc5890c311f0616f87b90c3322ec45b88ad062e18647e547b983b231743dc47bb801e04d42c488b70ffa0c5c2ee87b51c411ee62068eb08bbb17744e3861b12711ede1a487188c4707641a686228aeb1edc4ea857512ed1ede2b9857712e91ece2c588bb116e1f4c45687fd062e227c30c804118811eb60ec8be7187e2fd2391c0450e451afe40f88110d7e2002345c8b70fa61ff445188b109aa1a2a3cec00f00161904321817c8eff00fc91245cf83b208542b485b703ca322c3ba849f0b9e1de641a88c101ee20022e7c56900160fac2e78c870b460f6c4cf4775916a168c44741e58106079441a45cf9316272c2d18c8a8107020c03f85ce81071f3c04188428d17073c2804681916a225c44d88930d021a2a23cc38f130e25b423c89a88ee70ec40fe8ed48ed717f461b46e58ad205c437245cf83ca1f922cfc1f700ae16341c585690ed60c4457c85cf0fc90c46188859e8ed7076463f8c7b03fa2e2a0f2c1e5010e1f5a397c22f0e5e268a2a5c8311172223c0f2831304be0c442a547698fae0104400476583b209dc02582108eb720d43c68c848e5f270c47186bf12f11c9e2b488c912c620fc8ed89788e4715dc602471b915a223c45386bf113d0c7618e860a8e1b0764137824a828f003c0a3813505a60442371c1d90dc5010e4b6804311591b960b7864c8dc70b8402a82148b3f237c2cf88e28dbb1fbc3eb87e90fc21afe1c98c848d53046c0b04687898e15cc31491af24591896007813504ce22dc44b87fd0c3a046c6f9426783b2125c29686250ca224fc133893c87af003c09a87ef0fba1f4c1eb87ca8cc324bc4c7894b0cc2243a33ec00f0016399c320817c8cc31a04329c32b0e4519162bb8ee2853f0a7c933426783b215cc7718eb303fa099a177c049022a4aac051916f02ba07641a882b50c660d9c17f82f30426191449c8953138222b4162832b0cfe099432982ad054e0bbc5a6911e8ca7076432894251d9519461518e9903fe3de2322c11503b2125c31283fe8c6b3d7c2538f728c4b04543f384ab08fa3a847d481ff112d14a691b85350a51188e135824a8153188c43380a90fa1188e05880a70fb1160e44f82e5114d133e26787fc855f1e040ec8583055d185673c82071dc5173e02189e6880318944ad43558bfa34aa083c26d04910126083800f03b2100409b804906aa0e9431d84e92942125c2d0847d0c2a24fa2d0c1d9001e52841d284970b9e168470245cf801e528437184e3071a003ca5084e9094e3dcc7cc82a312560ec461d84a98c1e054428544978ee6125c76b84a71db9125e25484ab1da511f615282ad18950d5623e80488593139c1b8416183b21dcc6268df280930124026816105920e941e0906c85931004083811d001e04dc24b8355092e1004083811d001e04dc0ac862302c20b242c480490802041c08e800f026e38146fc8c4b033247dc9144497801e125c23684690902442224bc4011016188c49f82d1020e13244358559059224ac0b0858f0b1209e4024811d001e04dc24b89330b9e1724474867908860ce41af80a320b206d401e92890ddd125e1c993d71c1d0b263118049009a0b24320837109be1822164c107080204740ec804902c2003c09b862f0ee6188c2b7804d001615a4322906d07de0fb426f83c7079a173c1f882c90c8e328424b845d1042273447d82c30c3a078c70286351ba5125e4d984971036187416281fd1c0a18d638690931c150b260ec877310d624ec49b82c908ba0a1c6e78e0f1c1218d45e6464583b21dcc026800b1be6312c152886b1276191483685cf087a172421f84df079a162c06082c905b609dc82c46479c3e0a946fe464583b21dcc026886b12660dc426f83c7079a24dc164845d050e373c70b8e0f1c122f341ed8635804e406a1e1c1d900160f0a311c1610bcf013473743c38496093413680c282c3041c20081610f020474007813703b21a1ca548631074a13843b9838d0822085429683c3113e21b45e2441183b250b21e1c1d9042a14b444b87fd113e328415287b70762382a0b0c10708020474007813703b210440b08215112e22dc1aac61d1be505862008107023a003c09b81d927ca00f42088401020e0474007813703b2188c0b08e051c42)) (q (ReplayFast.packedGroup 6 0x3e32132c923100e249448a84f11071010e0a3804d0086102c00642618bb2127a07fc80710361fe407f88268087051c3c0800f0086066409a40438f02051c021819985a65212021c04d009209841b884c125561e040cc858f00b245bc0ae81470b3a0dac31982670cb21b94171804304ca038c03c82e5106246cc45c42e58f020af40ec849f0a5a32a45b4813b054e20943fc903b104d0b8e0a381990f021964024826125560d7c33c85bb0146163c02c916f0b3a0d941b5856905c5099e024826125560d7c3c086790b760664173804d06e213ac23784c10146163c02c916f028e16741b2836b0ad218cc249810b0cfa099c171cf130b920f5c2da822b00f24a6c4df82091169099e2c78059074a099413387fd115a227c45387b505c9099e0ec852d19522da4153935905463b8c7688e791dae446c9b74265927e24ac49c883b1266250433f852080870d7c3c086790b76028c2c78059074a0dac00580c507ae489c31282f5115a09940ed89bf008631c2130c14704c201220ccc14700920664130c65905ed06660a3804d06e2066426f800c833f10e4148419980920d7c3c082d50cf2003c09a92ab2202028c2dd82db028e0af41b281d9288a085437191b7017602e49708199103e20944088801100e206440588050cfe18741c9843306120ccc12a8b6f0e4906661b2878100920d7c16a8679028e5114371800f026a4aac0ec8215236e4b8405c80bb007a01341b884c12202028c2dd82db22de057415e86330332067c4958933072610cc3ae86d702820ffc2128f0e833f01341b8905b077106660e6803d05b60b543c082bd06ca003c4e089391232235c47c867f06120ccc12a835b0ca61b6c4a98143033e03dc42741478f020dac1af8049009a003c0058633078e06642f685f104c2489c2e4814706e20b5416d8585098204d47d392ab02ba45bc0b88291018a4ae482d82e3039a0fcc1dc826687e724fc49d892f0cfe140449943b9874e076424b847d023638546e98e050f8625c2171c00f026a0e9c40f88111032202c1c985611bcd0986024804d05ee204c82d8370828f1e041b581990be2163c31785ed078e0124026800f03b218cc91385c906e20e9c26084df2396051c0ae81710522105c30782d3026a0984171881f0eda125a171c3a7039a0b8c133c9c113762664133898685c707340ec849718ea1aa449f893b125e099e33f850084c3003c09a8266828f0d9402681a3028e38e20ccc3c706be0124007819905aa09843f28fa684c31e0416d860f001e0b5409a8365009201340ec92ab06e2416c26f81a70b1246dc10a4199878e0d941b5822d06be0124026800f03320b4c1498135034645bc3f2816f0cf24aac1b8910109820984133c7fd112e22b43da816084c30d7c3c0867902b60af464f82091382207c49c895311ae076c31481cd06060cac8334209801e04d495580a3220216ec2c582091e26014c13383d68413028c88085bb0b1615a42ea80b900a618941eb41db938215cc4df41998f02162c1b2836b045a183c171840d00b209842ba8c9f0f020af40cc820903b618a44df8975133e208c3d3804508921d2c1dc4209898e13444b64199874e27044bb88250332011461541db87e6259c48988d118d6076c10443f3857a18a43d387950e960dac1af81d9089617843c985bb049623b447c8805008a0ee2130c781057a1ff4453888f116e22d418b844b04c213541f98792881b0134205c4df06e10fce1b5835f03b216ec2e0824b11210b8e3c0860f0b160f1c1b2836b045a0124026837124ba130482d8481242e137c0d380590b9e01e417183d30ffa223c4498317113e1f4c130804119ce27741458c1687a701642c589ad10ae1dac2c581d9081a2b541f943c786ca0dac1168781009201340ec800b0ad20f1c1e982d30816107c1b8859f0c1e497490b84df00b2163c2e785f101361ecc4d6841d0106279c5c18b8516fe2df45c4807b1191173e05d92608b3f0134024840b06e20f4c16983c706ca0dac116878106be002c305860f09021e7426f81c500b2163c05d85f1013620a40418c8b21ba26b43ba88a28817003c1e982d3021a0f1c1b2836b045a1e0415e835f009201340058569074e102c305860f06e2071492e84df00b2163c2f882e30b3e190433c83ef0b76175420b80b9013e173c36e871b13221a1c4c3459f86d61e042c785f1074e0d7c0ec8569240e092c3e0454b8f020af442589b5136614d43d045418a821e0c40d440b80921e041e982d306d60d7c0ec82b9036e092440b804d0f020f4c1b882d3078e0dac0ec85690bae17b4307858b05be137c743805918ba18621e9c3c706ca0dac116835f00920134007800b06e23e9c205829107a6152c26f805901c6028492e84168a97003c09a835f0092071c1e980b91f4e102c1e3878106d607642b4810f0c1219f42d285d71be617b416f858b1f963e047738eb726be36ea1e9c04906be003c7d3840b05220e9c8b78135038e01341b88781078e0d941b5822d03b2002c04d8053018a106c12580830a96137c087838f07a6162c91385a518d2317c6578b8d19464bd4653454b86ca0dac116804d0522002c04d841b01060e9c3c080490ad2163c38d85f1240e19f42cf440b809a0dc482d83c7001e04d41af8049038e02ec029800b06ca0dac116809b014601341b887810c66) (q (ReplayFast.packedGroup 6 0xf4a178c049008e0e940b0804d06e20614270827d02aa02fc021808705e21e74305849524b10bc62b481cb0ba509f60218049001e076413e418582c2010c024800f03b2061413ec1b907fd0616043804302c2011c02483a502aa02ec02a822503b206ec15980a3001e043c92c804d06e213ac0ae862b001a18441eb822f0f3a0c9403c885d05fa115c12980cf0d761af481186d704fa150424f8185106109f640389151072224c2c3879682c3021c02683710086076427484e709c6058492c800d0c12052428481e50f3a0acc0c5c5a504c10586026837109c6003c089818a810f01341b880870aaa003c02480870372010c206408782c201341b88043001e021c1d2921709ce1394087827c810f01341b88043010e139c27284df05e209f63078275852e1974304408784fa0bc40058161008e01240aa80bb013645bc02683710086003c3eb808709c20e3418e817d05e60a5c0cf8083001a10720cfc0550016026c0ec8275033e106c41985411956315218ec04d06e2011c024816102aa02ec04384e1071a010c3eb827d00aa0bc4005809b22de076428a8419010609d40cf831d18fa106e41d88c3125624dc3ee845701f214bc0208f4a863b17d46334155808e003c005843f0a2a40ba043c049010e010c3eb85a504fa0bc402a815485df1fe4400807f0f95067e13a8c69171a04ec62f408784fa01341b884eb0092010c3eb8161008e45bc0ae800b0ad218cc1a8879d25563c4c33c809b00aa067c2e4808720aa16d42c482fd07ae106c177872701062de4020827485e305840268371001e126213ec161009a0dc4021804909d2138c3eb818b0a12098417a879d0c11098627484fd0b1e07642d089c1127225b44568b6d0aee1944771418b809a14f41b84161809a0dc4021804903be058427484e30e26183a0b0c0490fca062c026837104c2137c27280490fca0d4402181df05fa094c0b78171008e45bc0ae81d90c6606dc05d80bf056619e488085c90896056c10c827d02c2207a13ec2d104fa1aa446b895306060cac178427d9272230c49488e9127a24ec3ee893706060cb42a6852308b244a20b0c80b0ac2058213ac1d9103e202c23e84968433073c10c426180921f941a8804303be0bf43728047009a0dc40c580bb00aa021c275860304c1021e1a881d909c219e42e48589042a021a130c04906a201341b8800f09d604440d391b704c2172433c426183b201241a8804305fa01341b880870c56085210cc1cd0f95062e0218049001e4aac0a3c7d70269021e05d80bf04f9011e0218049028e06ec043804705fa109433c4047808601341b8804709d2062c024808703be1e74270800f021e4964308418b809a0dc402384e10092077c006818a83bf0c9c372418b852201341b8804709ca13841c6841705fe021c27483a702ba002c319879d01421cbc35f875b236614a407c8526810f011c024814703761f948dc865d009a0dc402182fd0cb2062c30184e109ca13a43158411010d062e005827304d20312043c1d9042a003c08783a721961c6c35f82610eb5011e0ec8049028e06ec02181b705660a448b7815d009a0dc42608633008e062c3f2821905fa432c8dc865903be021c4e0884f138e266446b8501130d08662b4865d0431062e02381d90092051c0dd8043036e0acc1d3916f009a0dc426086330cf2109417e910b05fe19740b8860b0c12138c26f818b042608442b791c7236e1afc3ad872f0a6a112c16887a0831701240a381bb008606dc33c842505fa1974304925d009a0dc426f84e3074e01642c782ef0a5a160c45640478092051c0dd8043008e19e421282fd064a0c72023c1d90092051c0dd8043036e0acc05183a722de002c2b485a51006072c0ad85d10b1620240c5822f018a0b7c03c80d51dce3ecc7148eb716e63f1c7e580471885072e2b4821d04ea436c3254087874e076424b85a50982002c050852109e2020c05c81cb11c2216c04389908397002c05083a703b2125c27884c10cfe0b142b988d1106a22f446688e50ab6072c19985c3088e14cc8314573874e32142b9878d09ce1aa43fc457383960c3c043898111e2265c2ad83330b86095438f4521927e24cc4a2883b118624bc280c67f0ab6111c827447d88fa13c663482a31935124e1518634889707644e0893f092e11f42b08df2884b002c2b4823f22b9051e02683710092051c9558425024e0e4a212c049028e4aac1a88043001e10360ec83ff856a04d21e7c23928e10f1e13d85ee833315042ec8806828f066402487e5009a0dc402185690fae0e4c0e38da906520d741b0834d0c960f1c1e78607009a0dc426f84e10ad2175c02487e5160a051c41643cf809a0dc4007810f052e0f3c272860e879f003c08785690bae0e9c026837109d61f340fac1f505bd0f1e26084e709c616844b689a9109e271c4cc88f9039614bc224855b0b8616a21c9c00f06b7155409a419980921f948b7804d06e2010c0ec8569033205dc3259477009a0dc417a83a7001e07642b481350b4a071c30184e1220e0d841a688330bae15041e782df1ace35343f38db085eb13a42ee85a48333003c005817d205e06fc09a84e90b49051ea4285ec8087010c3c082dd009a0dc4271860e80871e041af8049001e051c02181991f4d0b964d687d317c61ff2171c1d910da2da444f42678bee) (ReplayFast.packedGroup 6 0xbf486d81df02f901fe021804d1a6a01fa04fd1b90ad238e49bd864a80ff010c026807f05e60334210809e819b0c7c026810b0346181c372409f8332076402a82f3031608541728049013e0d8400685f103b6225c18b8982813f06640ec805505e6062c10a807f063e010c026800b0ad204bc3f2905d034a068c0e181c50c96193c03c80f3022a028c1b884c10e9a0334104810d043a1fd43f1809e819b0b943fe889f0fa604f422b90a9019904be007812f08d61904304412f8c7606641c681d900aa0bcc0c5821505ca00343048641025e2fea0c5d46928fd04be260807f05e60c7c0cc80550432012402681d9001615a4319821503a60bf4602818b0bd617241d1842507de2dec0e2841702ba04bc1f9418b8aea076410a87fd112e22dc18b82d10315074e0ec8055042a13041b582bd0be205443fe8897116e0c5c0c5c30f17e505462ba876a825f04bc2fe8bf0825f0a940ff8b3f02a10436005821d0b56027a04ec7fd025e22da03fc18b00fe1844021809b809a072a03fc18b001601fc04d809d00f206640248043043a0c942d8822d04a609c4a4f858d001e043402a81d902c2127c3fe8897116a227c3e986d9058611541b4418b801601fc04d809d001e03dc30185b103a6062c94a40f78086013407b81cb0c1105562ea8682825f13540aa408189b6182203fc07f05e6066402a812f001e079404086030c0e09f42c7810f252a17c2040c04300fe0bcc82e85690c9a0204a45860885e7010c177c04d06e20ace26b84db0c1d0a7e26b800c83cb010c026800d0397135c1b8412f809a003c0ec82db019e084494a86051f2901fe03f80f780860206026842080ff05740cc80550092003c0ec863303ca072c04080cf042a09e41b282db0ade08ac08682f5025e25dc408892b107e1f84485807f01ee35ac1598c50825f01240cc863302ba07940e5808100aa033c16d81d9042a15bc13c836504560bd409788250fe6216c179892304be1b02097c04903320154319815d03ca072c04080cf057a0b6c0ec82150ade09e41b2822b05ea0c4c007810d043219fc268829f063a1f2c177880704be194c40681771042189c415879d025d0c7602087cf0fb603dc6b582b328e10c4e40587dd1076241407b907e853f51c45fd84d10cfe086418787cb0ff2115c14f430f85460a949b842f5801e043402a81d911862384464877910021da45d58baf05670a8c3c7408180aa086445b8897113e1ff43e988310cfe0b440208457053e223c040822e853f0764187825f00fe034c5bf829f170102062ce821d0b5e22e4451853106261e1c040927a839707940cc80550ad207dc4d6858f03960acc1798577107e1f84040807f12c611dc46442f38fe6216c040807f132211dc47042f1927e15dc49542b3833201540fb858f135a30120f2c19900aa01242c4827d0b3a07940ec80550b12085444b889f0ffa1f4c18b88b50082421c5f98c170f320a8c36d8ede84fb076402a8589042a08bc13e889f0ffa223c3e983171062010403f8b8884fb1624104c05503cb26b40edc5751809072e0ec87ac8333010c02690608317181c08741618a82066441c41518d16229a097c82723661fe2041c1d9069a092a024c04303b204bc15c404789ae183a021c04d03b201240218371008e13a4a3b8082808f011c0268371008601243eb81cb03ca020c0a481511c72062a041c1610106011c024804d001e15a40c9813503b507960b08083008e01341b88049001e15a427391cf0326076e71c937b033e10e49c041cb8092010c04187d702c2011c0268371001e15a40e581db0cba45cc14b860f09c6064c09a84391c724e020edc00f0c12182c271829706ba3e9a0e5c393033f15a471c92d5038505860268371001e1d22041c049008601341b880870105055616886a52561033e0ec9055042a09e42c44087801e1f5c1ad4083809201341b8804726f615a471c864b03860d741b083490c9e021c00780cf23ee0554a4a87e302c2020c1f381e5030b08743ff4083801602741158083191d058671c804d001e002c17a85a509ca1384301811103462cf41158083033d055671c81c306920d341b081c1009a0dc4005856907fa0fac73f8e4d05be0554374800f05ea16942708603021e055417a85a5106613842a085fd1b6105560ec8f811c063dc43f38ec8819f01240238e390ad24dec327804d06e215ac00785190902417a04cc93311d2170c4a240878ad201240238e3926f6193c0e0804d06e215ac00792172996417a023c04902aa1f941a8867903b201240aa87e506a2010c02381b70566028c043832305fa09c413982530dca087404c816f22de05740268371001e18cc880816109d2139427086031d4a08642c681110cc20f5c0d3845300f2033c34f868108f226b424b8af710ad05860ec804902aa1f941a88043008e06dc15980a3010e0c8c17e827104e6094c3728099043a05bc8b7815d009a0dc4319858b0cb208bc03c818f24b24bbc3078ea504320f5c26f866108a6033c34f8681041214b44d6893903b632545f9404780920554372808701324d143f28351008e010c00781d9255610fc15a870e82ab021c02683710086003c0b0815509ca137c08792590c1d05560b08087008e45bc0268371008601241d2818509c209f40aa87d7037602ec02a822505e219e40e587bb24ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fe021804d20c201fa040c86b126602c4474407f80fe09cc04b8081020e0614208805906ca0b6ca42822c830b010c084c04d1a69041e08380428103010c026808108421622040c043009a087404040ffa412042447a409f879e035c45380b110c5025e07f807f0126025c13980790086013400781d90c660dc426b84db09ba043c04f858f031a127c0b08609030a1ce20c6c00f021e0e2c41888a90ffa227c45180f906fa35b204fc00f09ba135c08784db09820e2c0ec8215044a1a240cc809f0ade058410e85ed051e16741328d6d031a25dc1508978831b0a3c37d830b031a152c373837d0d3a0b2c4c8409f83b2085411287810b1101fe02480430c76135c26d84dd09b2015404f81a3029e002c11980c103b208540f3807f03a60f3c67e41a3808618ec26c84dd00aa136c26b81990b1e0b9460281d3043a182204fc0430c76136426e805509b6135c02481d9001606c40ef8199013e163c17281a317e5077e02a81d90402163c17281df17e5080602a81d9040106c602181b10c7508061388215044a1a242c4835f043a17b438689010b3a1f6447688f7100a239c02082b083bf163c0db82690bde074e2ba83168347068c0db85750b9a030c0e940a98bee310204fc0430c76136426d84dd00aa06642c780490016107c06181d3112202a40db809e83a707642b4929706c619c410e85d0836f23b447f8577112106c626c84dd00aa47e426d84c1036e06640d8858f05ca107c5fe83a317fd06de02a81d9036e09c410a82250d1215bc2c4835f043a45942f6870d1202167447888e711fe14c415041b780aa163c1728c0517ba07fc0f383168363136426e805509b606642c782e5180a068c8da8bdc8347229c44885cd062d066626c84db03b2085411291b10b120d940d84187807625920aad1bd0cd2221c30d886a82a317dc5d140ff81fe18ea09ec64927e21932083c78123b9036e03f80570b16002c06080db020e224445a85c1114d042e8fc8418820f15d404f40ff845e0a7c02140a5815221e43f480a511e9036e05483cf11e9035e0ec8204813f0a0c5d0407f8b1a015c0ec807f0aea3174758407f8b1a002c06088630fa6224418b8356809301fc026804301ae0334026837100f2027c02480d700fe010c026800f001615a426084d709b6137426c838d0746036c0ae851302e2043ca4d8115037203dc08380a122d209cc01e922f0aca0584085879d0cf20a3c2ea80ff0b3a17c42b78151027a2094403860d1035054636a86db20461ea40c388390596216a07fc28f02c203fc09e86d520461d640c3883f1086100c425410b83ee01fc06b80f70092144c04f81d90ad246e42eb8803043a083c16f8d671b7636d46cb8da11b1236c41d78e5c820f036c02184d709b20e3404f8291009a003420b40db8086136426e84db013e035c02482cd00fe01340058569038207bc0e2920d0966175c1af83610c96146407083eb082239342c4409f81ae0124166807f00860134005856906e2033404f81c103de0714906808d096612d41ae864b03461f8c22182010141027e026804300fe035c066906123f20dc4024800b0ad214540b88441087e12d4789809f25a2174c10e82430141012606b807f00860134007837109ae136c26e8049021e036c07080d9a52a183a024c04d008601fc06b8049019a0dc406c85690fca02547899285096a10fa06dc04d008601fc06b80cd01b60dc426e922f09b6135c06c800f001605f4a2190da810302041b840cd86e213740834049809a0dc402480810085012606b804900fe0d4402190d901b20134085909504f60dc4a4f922f019a043626d94428217012406b807f06a203dc2b48154809301341b8807f01ae15a4327834301ee010c86c804d0092041e06f80dd04ee48ba07bc1d9020d012606c87e5001e035c02185690c9e0d0c86c84d7021e13648fc84db0982002c1f7815d009201340ec86330bae03dc8b480a1021a48bc10e856505be05846c48dbb054a359a07bc04309ae13640268227082d036606b8569038a48341a1864e81af01fc021800b0ad202ec05c863b09b247e406c80f70c820fbc06b824302a9035e021863b0216137426c91b709b6135c06b814f8316183a06bc07f017615a400580d901ee19041f780430c76137426c810b236e47e426b81d9042a035c44f88a71152228c458837d07b63bfa06bc1d9008618ec26e84d9021646dc10a804900fe02e406c80d701ee190c320814f06a21d3426d84d7009a183c24f832124aa1ce42f8812f034606dc296813b02a2215a0a7c35109ba135c007810f0222065c14982fc825f1db4a38408189ae0202085c10b00fe010c31d804d017603641a8874d09ba136c26b800f05e609d47ca81b72935043640581cd07e5042e03f80430c76013426e84db09ae0dac0719443245d036603f80bb008618ec26c83a323f2137426d84d701721284026800f03b215a42eb810b245e035406c858905be10441b282db05ee053ca5681611b6a36ec6c48d671abe36846cb82a5287d036603f810b01b2010c31d80bb0ad202e42eb84d7001a17b2085c07f017615a405c85d7008618ec26c91f909ba136c26b8049001e002c085827b23a217bc2c7818b019e044417b8813043a3934050410b8ad2175c1d181d90b120b7c10a87b91176225c45b83170c363cd2066c00f0016) (ReplayFast.packedGroup 6 0x42921f3c03107cb019c34b43db806a019c3fb4281850207aa03ac07501de491a1ebd48d20620f4e25084ed1cad0eee11c938b076b1c1c18b43698762460202dc13900b50d8e34886990ea60d6e39d917886b30d045bb404b8096201c00941ed809604c20d9c55d036501c603880c6815f16448aa40ad86ee525a055c031015607b409286d10d9a02bc34940ab81561d1c1ce80b1015a1a547ea40ab8d36496c0558fd486af109c3d7434380720ebc8c04325a58a102a18ec3bb09620e9218bc06500624682189c019003e2e02185c03700663342181c5f71e110bde0ff80231fca4cfa17ac5f71f250bce2fe8f8885e34c347a442a1805a0a9415042cda2661b1ca4742cb8b1e50f42c442c788de0032158c04306ea49fa150c01903fa40d2096c34902590a7e6368c8105da3242148c5bd204d0a0e92983bf23f109f6161929084f300e49a440ff888a03fa132c26509850976163825c84eb018c7f6427380361ca2138c3bb208d09a622b86c284cb045471e416b80d205aa12fc0ed258d094e01091fe84970394a57424380124b8a117c03323dd06c619e81b0845b0d643d842198abe19aa107c0e920a108261378c6e83cb009c65641db81d6538a0dbc01129c105560769150813f03ac0994097805a4e1a03cc22321c901261a683470261010e0ec804d0086128431d84d709b6137426c860f012e107c024823300f2195c94a908f04ea173412482db0efa51a40e9843b245e0b946208bf3182e469461540798092025c021863b09b6135c30781e509b2137482d807f1eea033c172807880ff015420881990b9a162203cc18b019e083a024c097008618ec26d84d70c121974307807f03ca13648fc84dd09820134007800b0ad2012445e88ff100a23b4168809f11e2105c20e83e500f2055414b80f329a61f6422b825f06d105564768805009a0b6ca34922f112206dc0228c04813f010c31d84d9009223b426e880509ae23dc26d860f23f201340ec837d013e09d416d9469245e1c74448409f808618ec26b804911ee14ac26c88ed06fa137440284db11fe0b44079905b224200f402280cf1121012604b80430c76136c26b86090cba012426e81cd0c1e01fc0f284d923f21304026800f0c66027c16d8297019e03cc102803d00aa104413b856f0b1217b417e85bb0b920ca40d1818902aa0cfc0ed88cd10ea26444cb894b04aa46f433f821883b7076c4be89df041226e20edc67b03b621c44648977128e46f412a821985a20c0c75741db83b6221c43d820985a227aa0edc67b0abe46f43bd87c513661a741688628831307343fd881110361e8c41581891029068e04a841c82ab03f40a186d30db61efc3d481550c52277a07ec2c305a224fa04fc049008618ec26e84d909b601fc02681d90b1e48bc04f84b50eee0ae412a81a303a6076c07e88630ffa225c08b8dec81fb18ec60282550086136426e84db0092035c0f3804501f9079e0ec82b90ff6079c40541db834618ec02181d9096a0ae426e804d245e136c26c84c1009216ec09781db03a6227c45b88b505a211543c941db83b20ae42c781db008a20dc100c1e710e1068e31d804303b212d415c84db09b2163c26e804d245e07942f8827b05ca056ea388c0519420bc444b409f808618ec26d84d90b1e025c0f284dd0092003c005809f02b617c413d80c1087e491c3b3836b06c20c1a0adc0430c76136c26b860f0c121374024800f03b215a42e986710c8211ac25f813101eb0b4c15a409f808618ec26d84d90b1e012426e81cd09ae182403f81e5098217ac0ad81d3013e218c447889f116e1ff445a833904aa0b4431484550f561e4c399919d0606080204fc00f001618ec04b843d248e010c26d84d90b1e01fc0f285eb03a61374026922f23f21ee404f88c90346200204fc257008618ec26d84d903a61374026922f0b1e47e407e80f5013e2ffa07ec0430c76136c0ad804909ba073426b860909b21304438897512ee204419c85bf05a218a44be87ab0c861ccc1818946813f076407a87730769025e021863b09b6135c30781e509b21374024804d0ad2086410480a3012e03f42c7922f212a08b42ea809e845b163c47f880511da1c8c44840fd812e010c024863b03ca136c26b860f0c12197410c84d903b215a416d827704260bf42c4943d0ce2175a04bc04d008618ec02481e509b6135c30786090cba086410480a3019a13641d1828723f21374250800f001608cc7e9826d25520a5c9308097026208140c781f7248e0254a38803303d21c0c37b80fd16c63bf41168efe81fb51c46e48e2d01fa06aca6e422d8852061a07ec0fd1d32372c156892e8413010c024863b03ca136c26b860f0c12197410c84d909ba15a410485890b1e51a413c943d05fa19c42eb8247044f4ed46794209850e0134104922f05b61042104c1d90016085410480c7046648140e983a31d0651c47888e35180908260ec8215212a082210cc4d909ba136c0ec800b018601540c5821505ca08640528b968433076426c84db03160854107d20503a63012104c1d319f907360e481cd0ff5081626b8f908403190c44d41e783b214b4654811716d2209440882a7054619120efc1d90c7612d415c41b18abe06d20d1c04513d106660ec80bd049906360ec826b04220d7c125418584463ce2083cd35245d025e26e81312935)) (q (ReplayFast.packedGroup 6 0xe8628f82b902390ace2fe81df8b0e010c72482ed1e5d0466007800b0232203a0e2c04d0086146c046800f02d2064c024858705f6076415c811d0a3e2554494895304ca125c32382a509f238aa08ec7eb023a207a046c00f02d2064c024816300a2010c17d804d03b2002c21a83a51c762d94234867305721694241808d101e1fac6f9408d83b2093402481690a3e178c1e78578809305a40078561009a5334046805102d2003c1d08131038a0d841af804d20c2012430680430ad20dc42e784430aca135c26d85d30a36077a046c05102d2003c1d08131038a0d841af835d009a4184024905900aa02341b8829705650e86028804d009205a4306856906e2159425a84d709b6110c2e9825102c615a4005804d0086146c1f6837109b6135c830800f03b20ad41ae836103be42041028f9a85af00ec80c900c83bf058c2b4800b07da05a40ec80550422163c2f885ab0c1101260b4800f03b23f4c02481c52481058e0b48051009a003ca3881630ac2533421f416380a216442c3804d07420a8c0b1843f06e212c40ef82d682c7010c1d085870546164400781d92312058c27a441d857224a208cc953023221ba1d0c59100860bec28f860512a90b5e0b1893a84a30b4c30741d5a8e2014420f858700860bb42f1851f077634120b4c1690b0e010c738416982d2161c02181d505da0eda0eac4fb00860bec026895506e205a402182fb09ba138c4a9895108ba09420b4c04d001e0b5a028c5e100a207542c38043009a05a420e82ed1e4a3414214938907420dc220ec04d03aa003c16b841d0b0d0b3e013845482d3013402185e10a3a26740b1804d0086178428e8169133a01442c3800f08d6394c021800f001618fc31e89a713464754303893504fe244a0b4c99d0bc201440ea816902c60b3c43c45eb8bd634122f0c56900160fbc27d81d4865f161c00781370a3e0cbc25384ab1e5901460ea800b0ad201441f784fb80860134007851b05af52841b840518086013428e81d50212075400784fb08da014409b82d70016010c17d886f03b218b415a834b0bc113ee02182fb0b2225540ea8163059f003c0e0812908d9075602182fb0ad20754167860d0c32175c305894f010a16444aa8f411e4213ec7274619801e07642b4824d00921952305c2cf0c1a07542b4860b0bae178a306c043001e48348ea81308c17161c02194710c1a0bb47928d0519ba182a306ce4719b60f3c305c42d11e9178602182fb129e15a447585d7010a02c468042cf83aa010c17d804d001e002c167880f0bc214744aa45e1801e002c02182fb038221bc4a785e111d602c46828cdb09f633e22f0c00f0016010c17d81c110de178449481170c0b010c6f48dc109f637d2167c1c10b0e010c167851f0c0a1784a3882a310d605a4729863f1d8e25122f0c1d90bc1181628f81c10b0e010c2b4947105461814176863f19b602048ea85d712060f3c72746058a3e161ca3882a30382010c0ec8d050572020228fc587008637041768df4859f0b3c0e081d50a3e332c2c8899d1106029c3f88605016223ea302c1d90ad2093430291c501ed18167e981d920d2161c02182fb04de524c124891d2056423a28fc1d50086013428e851e8bd70bb466d45e38b0e010c72782ed1e8115e62bc88f88bc34a74901451f838207644108883022e13d615c893a859f07540e080518086147c17d805112aa058e0218163059e394a0b1d09d0086058a028c0430a3e161c02882ed1e4a3cbc6fa8d0509ee06ac4414051a8e2010c28f858703b239247298dc11c8e336c27a82a3133a220c49d80b1253a01420eac1d50bbf010c87e45d98fd60a8c08e8a588907177c2c341d5809a07541b8445383b2127c5dc8bb3234e2ec2207c2e5172107562b4800b07d6010c026800f03b2060c2b281c10bb2075410284831f2a044426d81972102103c02a94a30316178c22982150bd63f4c06d45d98ad2002c1f785650382060c1f58043001e120423484db0c1e182494a832124160a5c8c985ab05b63f4c06f85d501b5173637589328b87002c02182fb001e203c2c3804305f6003c0ec848108d2254426d82b90c1224a4a6c8cab0b8303e441e450183b2002c9cf80550a0116c6005836104f64e7a2d7c48106e116a62c4858f0b9a06340cc8054859716242d582ca8b4f186c70245a191e223dc1be88ec864b002c2b483248b3f13e44aa454b801e002c2b4854a8b23010c026851c8b0f010c9f44583929e269c31c89a28aeb01342b9d061071903fe2b485d701fd159600794a1096615860c981328a9711ac8f2846c812f00ec1d99013012d15060ec927e88f34c5c0ce84788a7b35cc0118e808a6b0d1433b4531808642aa297cc35027636b2294c37109b6529a293ceed27123912290c48b08c9146605d80548a2b30b409d8da28a1341841d1450186be084227ed3ef0a8a3faa242c1d90429104e2428412877b0ef48a344f19fd651ac8a344eb8086533a22fc48b00190f863ab873b07c2117c7ee435b8eae0d6a206c40d0749130e2538e5689330064a24447d806200ac5cb44799f8a3dba23bc2231911115678590451c85114e9038ec70cea17541b085f088970ab4a0b4447888e007c00a8be0888f31e400c8b82883b17f4724441ba61e3c02206c3c106e1102e203925d071d100e1fb85a687ff0b440a043f3894a) (ReplayFast.packedGroup 6 0xe82055c04d06e201440248043001e0764055843b0a4e0cbc15c82bf026502ae02680430a3609ec1b88051001e07642f785ed081a149c21e832f24ee0ae48e8814b0265014e0288587009a003c029408580a2010c026800f03b2138426d84e9081a11a4099852705720cba029c5290565014602880490b0e010c17d804d001e15a402992ad12c2021447585d706760dc421c80bb098216443ef8955039e0964055892924c61f5c4a99189057a1e041698e2f12b612bc0e089088157010c17d8053255a25840288569010a175c02484390b2225542a888eb009a0dc4260833b0ba616ec2c39471054a0a6c0f1902511361f14157869d08010216029834d010a04540e1408580860bec0298049017e253c05c87df089a028c007800b010a17743eb87b7101e1e0444d895b04c61dfa042c04305f6014c02480bf129e02e4956896100a216ec051804d001e002c49483fd06e2473c4a3808512a614ec3af8432810b010c17d8053255a258419b800f001604a4055880e80a7010c17d805312c23b1c02182fb00a62584007800b10de01440248587009a23ac06380c108721724836859123aa19d44ac84c112aa24a41af836104b6154c1bd804305f624a4475833900a216ec02480a30b0e003c00581b50dde1bc436b8715047a0a6c0f1889b0eca41642a7880e80a7003c005804305f621bc02885bb0092028c02681d90ad2199c2af833d00a6021449482b9022a06c437786f10de61b5c38a87c90cda058c47580c70ba610e42c8837112aa18dc4ae821d118e095411e812b12a604cc27484ae82570134028804906e2130402182fb087216444aa843b022a24a4007800b094204ac83084db0966203c8fc895b1c5e3994168814106de38c20b1c00f0016010c17d886f0092028c0ec8053010a24a415c811503621bbc36b86f3067a19ec0e48051068e18b411f82b50e3204ac1b2878105a6226c407895b121213541ff825d216a00fc463883d0fbe024c115408580860bec02686210c36254c210895a80a7003c005804305f621bc19e855f00a216ec02480a30b0e076481287c90de606c408a82b912520a8c04640518092161c02182fb001e01444a9816300a619cc4b08085023224a409b8621024d021602182fb0ce625840288953010a12bc31087810fae24a2042c0430ce6014c17d894f0092161c0cc81bd1f9e258404285bd0e1a25620ccc0430ce60bec029894f02c638a40e1834d010905a6021800b0cee4b342a4405380860bec028895300a624a433989610c4206640b4804d06e2010c17d892902c601442c3804d001e076427484e1026a11a41328e2b1c3e146c2cf419980860ca419b867712c105a602182fb00a6256c0b4880d00a2254c494861d058a131c0248587009a003c0cc8137017e02ec47587df039e3a2412c81c106e224240e2c4e30292142a0e0c67f051249a20ccc04305f601444a98053125218740b181270b0d05a602182fb00a2254c494861d02c6161c0078139026a049e2fd8e2a80a7058c02182fb00a2254c0248587001e07640058169017e02ec1a494ed11d61f7c33b812704b22584407867b06760ad438c878105a6226c029895b095e242401f872b05122fa20b6c00f03b2445c15c416980a2003c0ec82b90266155431d416380860bec2c381d9022a51c4151841c8233002c063834707850146026837100860bec02888eb259a25842c3800f03b2002c26084dd09b61364407895b128e0b4408c8929066e02ac0b181990faa16a43ef805510de47ac0208215022e074c1878bc082c7010c17d800b001e1374407805111d64b344b0811912520cdc05584d7009201342b483fd293607bc23583c30a3a0d742e183eb2102081208cc04305f6014447583470231014602480a300860bec026800f03b2002c2b4823300a247549318961018e0304437863b20c2130426e84d709b6203c4a8895b05a204641ae82b9022a068425981b1087a146c37783ed0dae42042e0813e8233136c26b81d904a20ad2028c04305f60144084880c80a3010c17d892906660124026800f0272014409881bd0cee25841b880ab822a161c02182fb009a076426084b50966135c26d84d90a3615d44ad894712aa186c0558163023239847d084f91f31058e7358fb509f23eaa08cc2c307620ebc18740ab84fa3b441d88ed680a3010c17d89290b0e076402882a3054e02362fd8ee880a3161c02185fb1be9012602182fb001e0764005816900920704055880f10de05b4494811700a2093408c405180860bec055808d009a01440b1837109ae254483091f900164b240b4800f101e01240e0886f02da24a408b89470b0e076425f8df30a960a94a4e8dd906fa252a0b6c04929d902ae024851f0b0e0764a3882a302da02ac12685e304725162055c1c51c5a05b4024851f0b0e51c4151804d011a418425081630086002c964852723f20b3c05541c582da012428f858728e20a8c04684a102c6014420f80430016075417681ab25921b4478c416d8b0e010c2f5411991d6332c1e78df0811b058c0b4805100860bec007800b0326073404681c508b6152c23484ed293a0c941c5843512a621bc4a58119128e1564227816900860bec005800f101e1324024858728e2379c6658dc11bca2d1c01d806506fe1a4436f85f702da14cc9354435801e05a40c9804903b2))) (q (q (ReplayFast.packedGroup 6 0x7dc02b8109135a3282028c0bd009e0e4402181d9010a042402882e517f22faa028c1d9090a09ac2d487810421013ea388043009a07642b4805100a607441b8843b096209c4027921709b6137429a8517057214648db808311d2219c08588ff100a240c08b861b0b42382a029c05100a6028c024815d0086021447588ed0212201428c805900aa46dc269863b10ce09dc25684db117a23fc64282d1013210442b791b10a6a240c91c91630ddd02660218098810b02f4042805480a353b4021804d0ad20dc426e805103a212c40278517010623b440288e91942011402088910fb209dc82a809986be0d9417c4083808602fc3314051809a0dc426b84dd09b653b4029808311d624a405e8050810701341b884d7001e12fc23584dd09b647e4a76804903b205cc102814f042a026405e834101050266476880511d21ef4156851480a7076415c805281070b94104808280a70ba40278053010b137425e4053809a0dc4174804f1bce076426d84d700a623a4495880b017a16a402a87dd23d60854020808383a630aa029c051017a02ec402811710cd014602a805105ca053c242405198220a8c5e4404f8092010c026800f03b215a40e883710962145c26e82b920e202fc05d851911da201447487d900823282024c04d03b2161c024805128e2014c02780bd0106147c15180c501320dc426e82b900aa1f74495880b0082021204cc0c528e2161c02880830a3e0a8c029804f083e08cc021804d001e0e942938b1b094e077c2d784688107014c024804f017e0134007808320c20b2409940838092014c02780bd083e02ac119947100a2010c0d08527010612840c381f703fa015c04240838092014c02780bf0c59013e06294710106026405581ff009e014402183a3113e149c1d789cf23f21152062c0510b0e01340628370810b01442c380430299013e04180530092013c123823f28e201442c3800f03b2084c16a82e102963e9c09a8084829701341b881d900a60124027823f0106084c17082db05aa0d94242823328e201442c38043001e128426c91f909ae0e8c37191b708aa044429381ef03da0a7c0d2851f0042058415190ef1aea50fc6274083809a0dc404181f700a60124027824728e201442c38043001e057c1d185270296172c157871902ce173413f82a328ce147c0e2813482cf010c0288053046651c41d18527255e1c2c3a2803b009e16ec25091f909ae0e6c0c3845502461124250947100a2010c02982330092028c2c3804d001e147c25f82a329ba11ac4a289370aba14741c083d921de10c40b387630d4648e20a5c0430ad2052a0afc0430ad216140a5c6750ba1020e021804d01061e042c783710233060c87e4083809e0134041819f06e2014c0248247001e076408c858f09b613a415a8fa68233003c3eb91ce8107014c024804f048e01340ec8371056a014ca3880510b0e020c26d84e90c5a02162ec851e81070144021804d0295013e02980510092010c026800b009e09bc386808306ba0d7c1a380c30bde0dc404281190297163c1e0906103060cbc293411980a651c402880490b0e0134007818d0eca00f409880d50a3e0694151811d1076202c49f886b09ae0c140af87a5126d013e02980510092013400781d90016066408c83c301860d7c1b0814b031a084c3b28131009e147c1b8858909b604720a5c04902d201440a585e2833301240b480510bc6014c311814b829651c402680ab03fe02642c58b650b1905364e88bd4829722d445d85bd114d026602885870086392c1768f3680a70144024856900a602642ea85e302d20b7a04cc58700a2026415940ab80a2161c021814c8133010c026800f013216448c481cb08d502660288043013201341b8854b030652741c58455015612042d040ab80a2012421c85e3009a0dc4a3885870086003c0ec85bf013611a425986730a3e0ae41518944813701342d7409980a60144021804d0132052c04d83710a96060ca4e8975131e0e2c22a837d090226c204dc0430296003c2c89189013611aa04cc05300a201242b485d5133e178c0b4829480a701440248043001615a404c851f0156031c0de80530cea175a0a6d3eb1c5903160c182b280a70144055819900160124062827b018e026428f804d06e2014c00785ef029a163c8e784df04a21f5a0a6c00f0f6e04d40a6876482570c8430440ab80a2026428f804d00920dc4029800b025603040a584b3015504ae02880990a3e01340248371008606c421c812300a2010c0079189025506c602880990a3e014c0cc804d06e20afc0268371001e04d43eb87b706d60b4c30f85ee8333014404c851f009a0dc40b1c043024712cc87e4099809a01241b880510086003c2b48099083e048c29381d1242e1644235814a813351c42c382a3022a0144024800b018e067c71c81c30bc60d2404c4123a8e2161c1518115009a0dc40288043001e002c09184a1094e077c23694a1030614740b194ed1269058e02481150b62014c0ec84390bde0ae42c7811d01761402091d4710722161c1518037022a0134024837100a60144021800f03b2002c0b1839d0da207dc3a181a90d9a031c060814b024602aca50818323f20ae402c858f08aa24ac41b89d117ad058e15182d682970144095c2b30b0d04a62e48672815701341b88051001e076405594a10266) (ReplayFast.packedGroup 6 0x38c1a3834f048e00f4208856f0596062407e81430da61b6c37687a90c5226840d98886813b011c024818309b202fc04f80c500e20d1c1a7811d0b4a033c04e40c58092027c023836101be4d4c062834f0696029408e93cd19a50316024809f03b20ae408e85a5018a027201fc099009a0d741b0835f0082012400781bb06e200fc06c84df017e183ca77935281b30d24020835101b21694023803f009a010c1ae8665009206ec04c836100aa037c8c987ec81b300fc026804906e206ec04c835d06c20d7c020800f09b2527c02a860f29de037a01fc04d06a20d340248371069201040dc81bb01320d841af81d90422038401f84d901b100fe0ec8211008e0e9c2d280d9030604bc6f987b5181600fc74487ef03fa125a06cc2e501550266026804901b20d440dc837109ba139c04c40d98082036207dc4e309510366024804d001e002c1b884dd09c6139c30781c50a16041404c834502f101060268b65009a0104274837080830134737804080af011c1d180850b9a2f22020c603001e18040888057021652b402680430cca1e040ec863108224774242816528f6036408682b900820b94042893701f6202a086c569012a024c2db410b8c0618040b0804d06e2036600781110f02011c0ec84db0c5651ec2348411090a127c15c88ad0ffa0ee444b40578c02180c3c08049009a003c0ec800b064e0c6c089817906e2139426d84e90c560584a3d87d70822121402b4047809a0dc406c8047001e076426d947a82132e2c61283f918610366023863b02c603640238049001e0e9408481db087e492c2ef41098c760afc023410786c20d9c17c40d9809a0dc40238049009a4184273809f0372003c8e781d901ea1432068c043062a0be2067c1d91bc2374c06281ff079a3882066c63f08ba3f22062c1d91bc2374c0fe8bd2808f01341b8804700860462060c1d90926125a041c043010502fe0ec835f06c208441e68212817b26ec49c804303b202f44a9863f1f0a3ba41518e2a817b01240b780a1823a37ca04dc4e306e102660ec84e909c60ae42d284a904c1010602a89051216201c3ed80410109011e021804721f9020e0938e04808f003c023809b08d101fe6de85fb1b15014e456881f008a25b2025c2e500b22f0a023c049009a003c023804b06e2136c26e84d700b2014c06680e125d20362029c04b009a0dc426e805900860b94891404b809a34d4025404f8ad216dc1889486809701341b880470092013400784db09ae012c9748111019a0b6c02a80ce8097135c26d80470096013c04181c6809f010c26d804b019e10442c48129009a011c02a80cd041a01fc26b94ed009e014c041c35d1f35014e0248043001e002c17e91ed063205ec0509053096208b2027c049001e002c0bc83530131012e26b810c808f076415c8047009e028c02683710982136c26e84d70096033c2c7808300a602ac05d8333017a079c3fe40bd819e02ec2c7804902ba03f405e88a910c6045c0d786ef0dae04fc07980fb0602224a05ec045040102ee41b880a8157163c0ad4083808e01341b884db0096033c26e804f014647e405d82e501060e44042889704ae02aa042c1d9194202145f540ab925624fc44b82690fb9020e26d80cf0b1e135c26e8049001e12fc2358171040a114ca44816080a7012c026837109ae137426d8047009e08cc0248043001e002c2b480c120e205e402990f90a2210f404186750ba609ec8e88099832a0bf2041c00f00920d741b080e325d23e6a025c04d06e2137426d8047009e08cc02184110a321624025808302520d4a041c35d009a0dc426d84dd0822162402c820d0ade46dc01e84d70982028c024815d068a0bbc14b860901e638cc0c480fd02861b4c36d86ed0f5218a44ef9239110d012e026837109ba01640238411041a15bc8db8519007a135c26d84c101460124021800f001619d417e82ff00960c5418d831902f60584029845b0a22042c14781890092057407e80992172014441d404b808e01341b884dd00b2104410682fd008619d42b791b70a3200f426b84db0982013c11980a323f201240ae800f001641c40bc8ea5063e0c9c029845b21f2144421e810b25020e7c02580fd0132014449f8905126e020c4a04099801e002c443886925ba2224041c0fb0f35012e02a80590ad6003c005880d1022202c40d804b06fa09fc7754053808601342b484bf03a2145a023c049009a003c00583650132011c1b884dd09ae146402c91b702f20b6c08881a6808f1e040848047104a202c1af804f0466010c026867510560dc430d84d7288607642c7876d0ffa18545fb404782121e0402382e70b1e014c149805783b2127c44b805728e1014e02380530f02163c1af80430cea020c042892b127e251444b85770c263102042c1d919422f6c5e04083906e04ec0ac405381e61e042c7835f03b2014c0428b69106e020c45b40859942215c44b408381e6014c0218675194222ec09d85a6808f1e0402682db008e0dc202bc84725da25c2029c1d91bae2fac09d8d62809f013ca384051866a045ca5c8dde809f013c250841f009a061c0fb81070942107c027818703ee2c6c02888ed009a0424402805301760dc443384db022e163c2964053808a134c16080a30fb2115c13180d10d7a1b5c0a082a317f5014602784a1083e02f40288b1b030e)) (q (ReplayFast.packedGroup 6 0x15e258848b09fa0dc2029c0332851014607685370de9013e282857e809b002c056404b87920dc2024c48b1fd60e341f883a9154d011e0128342808b002c81c40438752451a020c28b0df900fe8a48054801f151c04881a48017002c026809b001600fc026837109d21822005c045001601040ec8781001e179c109400f8086041a005c041008a00fc023804d00160dc427080490096031c007404b8682034430840498092010c0b7817705561842007c00f008a01341b884db00821e040df813509c201440258059008e0e8c02481d91b52047402b82e500a602ec06e80e1092e4ba4136876d252a0ee2025c55700890106022804d00820dc43c084e500f90106022804d03b201047378214808301341b8800f0092002c020817f02fa15a402383ef008a00fc021804d03b2139426d84e1074611b41c6804b00e24ba40c8862b08324ab415c81e10b721fd435f839f009e042402982e30176125c08d815680e31e0476d84e10c21012e00784db0092002c0bf8781028d01060228781009a10840208371010e01240208171001e0114026837109c2043c210803f009601c432b861080e30114026837109ca1e04038807d8c561042038c03f008a01342108041009205c41b8804b0016011c2b4804309c2014428b83eb09ca0e343c08071055e415411282770b6a4852038c00f09c2043c023804303b2184494a862b0bde4ab415c82df025e035c3da8df08097011c1d380430ad2012c95685d68097003c270810f09ca0e343c0804703b20d3496880b9263e109402a821105ca18ac0428453101624dc07c883a8083012c02680450842012404f878100824c7c08e8047008615a41b884e509c2014428b86750bae174431582af04de17c4208852d2326038c267404b809a01142108049013e1e04020931f023a002c0078179008e010c2b483c3018e0dc427284e100a2145c31583eb08221214025809501b90106024800b001e05e4023836100fa01c412380470016030c020804d008a00fc021856906e213942708051071a145c31583eb23fa068a03ec361009201340228421013e011c021856900fa0d2c1a78371023a139433985d5055e498402c80a5081d01f61b08049009a0114210809f008e0e9c0ec856900fa0d1c12685d1008a0abc3c0811d1d16498402c82e500ad01f61b0835d0016003c0248179008a1e0401f804703b20d4c03e80a501be063c14b8611291602fa03ec0470ad2175c1b08045009a01f40fa8d1280fb011c2b485d706c20114024804d00fa14441b8862b06aa17bc16f407d86a6011c2b485d706c2011402481d900fa17f415c8d2b013e118c028407d808e15a42eb8045007e010c16f82af0bde160402c926105ca2e945cd8b9d084e160a028c04d001e10842344045809a0dc401f804301021822020c32301264b8201fc043007e19d40208043009a0114028809d00fa0dc426c84dd0246011c1d185750092003ca4d846b02e2043c03f94710c1e04ac14b808328d2016405580bb054a0b8a041c12b05b60a5a03fc08d1d12003c0878083008601fc007810f02c204ac14b82db00b202ac09d81fd0ff901f605080510082169404e800f08d2011c1d38045007e01f40248043009a0dc4053860f016205c46f980bd018224a44a28937019a24ea05ec0bd138d02c60268043025619940238049001e002c2b4817d021e145c14b83eb08160b6c2d5858b231e195c16f8d7b1c523f1c7cf8fb325ee3f2a053c5a501890286028804d07260dc204ec043009a0dc4040c48121f9014601f8041009a0c1c12883710902177a022c03f008201340ec83710142527c30780f50086002c007804900fa05e430780a109ba13642608685008e04c40678081014e014402289a10c36269a022c04703b215a402280a30162027412492d304990146443861b111901161958051009205740d992cb0089029e4ad861b12c101464bb861b12f9011602383a300920574053882500a200f4022818b090a22da053c04902ba186c16286291056045c02883b31bcd02060e680430016003c024807d02f21a14023815d1266202c49f8929128a21ac49b892b0ab603f433f8449010239b437786ed0d3a1cb4314852b0ae20362040c86b008e24cc05180a7010203dc3ee40cf801e04c4021800b009201f40bc81cd008e1a1404680cf1266202c49f8929128a24dc495855b0cfe4ac419884490f3e1ea435087bf0a560a4406cc92f0b5624f2046c04303b2023476540cf9df2010c15181268143003c0b681370b4a0284062c4e701f6098203ec04300f900fe026803f06e102fe04f82b8813b240c47f861b11d102661458d68807f00fc04c804d00860d74332836106be01040238049001e002c04e921709be135c24a86070902027c05f91930a2e05fc1ac833f068a031c07f811d0b4a374c70a87c31a9d02fe04c803f0092027426b809f009a0d7424a836106be0104023800f0016069c0bc8359067e0d14063811d0b4a037c0528cd6813b130401f8099009a010c1ae866506c20d7c02080470092003c0ec860f052e03cc974809d017e037c02a821103160b94062834f23aa029429c84ce818b07641af836100aa08441728047018a0d1c86785ef01b503160078131015502fe04c8049001e0d741af80410c1e0a5c97480f3007e0d84194804702ba002c05180c300e2) (q (ReplayFast.packedGroup 6 0x4af405d8f14837f4f141bc81bf1be2165c04d80cf0bee385470590c31c4d06fe01980650d1a1c14a118df2834b01949e2825f038a06fc27581a483ab4ca438586cf03a204920e9c18b03a3128474a41cf80ca00cc3468705039e053c9948fbc839f386470d82a5263506c63468705036207fc2d682f71b5906f69e3934b029e06f20e6c013038703049db41bd81763efa009c01300ee03040e181bd004e2d4c77541bd818201dc00981c3037a072a03dc1ff08520ebc03d87d1206d06f6032803306f22d4c0dd8de3037a4d2c04d8ef68397030477741c38386019401981411ddd071e25582ad0da1071682691c1248a0dc20c9c42900ca00cc0794141885203ca009c013004e01dc0a081c303263baa0e1c0231ad5064e246912a8283004c011802700ee3d145a98d808027050403b83791dda064c1c380128327030403b8eef00ca00cc34687051de6468ca2e82b10379051625b8145032612dca6d414180ee05040e0c48b22b1050603b80c10281069e1b18f5a828300cc0328699034e3bb412f84eb257a12840e0835b0281070679d844b1bdd06fe1ad8efc837b3bac1b18ef4837703841078370834f3d5412f92bd094237ec2258f6880ef01dc0d393088373109c69541a780ee4c120ccc429020d05ae0d5934e810741dc1e581a680ef06640b58019180603040b5819900ee009c7808f1b037210a400f80030a7a3224041809781ae3caa041c37304720eec6f58013012e020c79341b982d606640138f011e1e1c4429e407782d6066403b81b901823d84214800300020216083853c80ef06640b5801902ba06e460a80c10a7a02147ab83bf01860e5c03b824324a506e60138f48836b0a940118da71a8e06ce994870904f106b621783ba810741341e58082833306b40b580d7033106b60b581b3282a061e2fe81868333009c987418789ee006400f8003000252d411c842d045e1d440d581ad202a1c143c580b5233e402c2e2845903f607e406985f524da1ae20bcc23901b2425c2e280b507ea0fdc279908482d705ac99c409783fe00ec8d18097030e1c2c60184a10d6e516ca6d416ba60a03040a384672821051e0b58147261105ae060814727ee05ac0198ef1013e3c9a0b5d3f71e1e3c6c1ba817900661a3480a8239085a048c9d480b5180607dc0b0c0c90ec1051e98281af03321c8403280330d321d5c34986e10d2e1e1438586ff018206d40b594b502c206e47fc8423085640141f883fb218246d40ee821f0442168c0a391a3013e15ec2be81eb046a2d5426882c50e6106e606b8f3882c303040da806500661a643ab81b91ff6058477541b980ca00cc798809f1de906d603280331e3a027c777419980661c840d98199297e450a0ccc06500661a643ab94b506ea066403280330d321d5ca5a81b483333fec0cc41b581763ce20d9c0c1282106c62fb8fbc835f065439041a7842e367a0d2c5f71f61068e9d38f6328463ef20d0c5f71f7d067e7d285f71ea906661ba81588117022c0034197861a11ea0cac3750089064668585f71a4d063e0918f66831b11bc0068f2882b7143c00491e302b610142b9846483170a8ca0b4189954651920c1c027003e324a0c0c2ad09560b5a0bfc0271e0105f66b982f71e4d05ee66082f71a51052e05d814a82f302ec79541779a2a4d2c7c04173a71e37c20b8c0271dd505be0b781ff05ee43b477a416f803e3bcc798828b26b505b62fb8c8e82d3166c9964167858e35da02dc3a900b5059601d801f0d1a1a9c0fe83b10932513c139416381763e5a0b0c09f1e05057e2fa8c9a8253143c094415b8a7e101c8df415981763c1a0abc027007607f498083b117b104ae0958c08829f12ac225408b81163f8a0a6c0bb1f8d052e7788f2d28463caa0a4c46f26a9051e2fe8ef2828704ac799408b850e022a0a0cf090896379209fcbfd1e0e048c67a4137a75e344a099cd091822019409141318bee30b2097c027269904ae0328052825313c429041279afa12f432f412383fa0604a1c411d804e007c641411b8bd23eaa08cc427200211848014117891e0032020c1390081044e245912a81ff523407f9030822340ac07f8e94821f109c079410d876203d2085d14707520f6a084c3f11fd5041e24e8217071e04161d483f11fe103fe25084ed1fed003e10b849d01ca002c042838f07aa158c0a4824b1f2a065c00740fd877a015a07dc3f707c103e610591f5078a08c48c3858c81ef4a7c39b8753084e45ec002919081eb43dc1cc846f0e8211ac3a9912481e7400489f900281c711bc16640e18a0a122206fc06700520d8a06ec019040e00a47f340db871a124495340d9a4b64d9a005c00b21a5035e005913081a3002c83a40cf80164332066c00b2965031e005876e818b002ca2b40c3801611c2060c00b24dd02fe0058fde817b002c95940bb801640a205cc00b216102c6005906e815f002c86b40ad801642fa055c00b2165029e0058770814b002c82440138016004a050c00b0ad9027e0ff809d8d2e3f9c385828080e3122c89d405780ae01c204dc00b24fd0256a1893b1015d024e1fb94c2812343e41d2408f8752080a028c4b700a1023601983e4810f1294941408580160dcc0a292b301ca12741c790c902220c7c0074083811e159a040c42f0472061a03fc3b121e901f6237908c80e314847f5831d0f61) (ReplayFast.packedGroup 6 0x14c407480ed0ade18cc019868d0d9604ac05a8df10356062c15184a1023e17dc6dd813b18124af478a40b580d200cc348902d0d321d5c1f287910e1608e421681232752508c0ea80b7016a17142e381f9043211443e3869f0f2a034c857829c825701a401986990a6203b40958f5d07c613ac7a790c31ef904ae03480330d2240b411c842d02464ea418b80b503ee04fc0b08df88243004c01e853101d203b422d80c1024204ac0118cbf1a8e36ac0d6938482570304009803d0242064429880ed08b600440de937f26963d9a090c0ed061603a467c8121004e008c6ce83e31b21048629880ed08b6019434b86910e1640b4099812b1e42048c9c58e0d02423f4495e413380ca3d540b9937f039a3d9a01ec013018200f4a6880110266008c0b1842902f206fca0f81db02d605320dfc1790852008c9b081ab038e3dca0bcc02309ee130c2394163826600640118027282236947c794c1185d04ce04184672671046e1ed9231098a10a401d80650d2240b434c87570d2e1e440bc4083a822502201ec013007a046c84d83e325e500f6009811b010600f41f1841a807b00f49ea8011017604ca041c013018206fc08d801103a6008c04183e303ba17f46d781db02c507767a48187019a3d3a041c1d30046077417985fd010630a20eecc111e8a53046c041d3806601a434c875703a60f8c70e8c0f1e9208c420f8ff883a700cc9ea81d283ab10b483941d398223d147ab94bf2099046e98b8011023607460228478837f06fc0e883e30a8507469bb8f8e839b08c40d58239242506fe00893171f4606740228fb8834f0ec400c8699216e1cec250917100fd03d621380f4834b32d465c93291985055e65f8cd11a4a4d7c685414583fa00b404e4143997a2d4c68c41418bee335a009c013044d02a668a8d0f199a07fc01b86951fd101de81583d31d29004e054801300ee05045a98019004e2ff20a0c0130152008c00c8bac827f2f1412f8c108243309c12f8bca815304840098077028602a403280330d1a1c1435386990e8e03045a9813f03fa055c2d681411f2504fe01980650182050401980650d1a1c141bc80bb1866508c61a40a98286004c03b813f015200cc03281a081530194019868d0e0a051402880a903fe4ca42d68bd2828b0194019868d0e0a30ac0ff85ad185904fe0a1806500660484009807701822d4c0a28123034a13ac1bc80bb027d069603280c1028a048c1bc80c101763c820a2cb53006601940a284eb031d0516613825f03a62f2a0a1c121002601dc060814300ca00cc34687050d4e1a643a38b53028a055c0a08f46828b019401981411825050e03280330d1a1c1403b81431dda07f402881928287030403b80130242050c03280330d1a1c140a2414380ca00cc346870516a6050c0d281fd034e13ac12f81bf06c63d447f48df6837f38047f48f7e834f0de40998f450136069a09fc13f06c63ce20d2cb53028601940198c0f09d60d8c60c418f97fa0d8c603414380ca00cc3468705182607f47aa825f1bf63fa47b441218242004c0a180650066063c0d0c1fd0139063e03280330bee310417b8bbc82870194019814300ee050403b818f1dda014403280330d1a1c140fe81939df23fa46f1418f80ca00cc34687050242004c03b81459822305c0ff805103d631dc5e2414381820484032803303623bba090c01300ca00cc03b80c1024205140a08142828b048403b8193028902068cf80810e1612843aa846d09da425a0a2c01300ee0de405d8065028905ce0c78c12828b03040c780c118250486009807706f203040908143028a02ec038825f09d6019401985f702e60d8c70581db1f3d05ce03281a503b63f320a2c379017601942fb8144828701941bc80bb025630d409181a0825700cc346870528460682090c01300ee03040908173028601c403b801306f204ac05d8065027e0194019836309d63dfa095c07700260de405d84eb0066019409581a506c63792095c06500661a3438282ad1fd207f409541a597a2048c7124143828601da0b9c0c100ee097c0a1c5310285051661681231f65050e009813382663d72090c06500663d5412f81431c3606ac34986cd20fa12842978120828701940198dfb0d1a1c147f481fd1825004e032803300ee004c0e681a501c2050c0138145085206ec2fb8173091a408423484ed09423fcc025838882e710a40df8e0a828b01dc00981cd034a050c0a28027037617dc5a980331c1606ac0ed8173018653947cf4173854607547c54145804e051421481bb0bee05cc0dfc1ab05460744368417396a6382a0a2cb53004e17dc0dd81dd018608c4a72841f1f3e0eec7054143839a01940198077028201dc00981cd034a06fc0ae85f7028a05cc06194e5028505ce03280330d1a1c140ef414380ca00cc346870502e60a8c994814282e705cc6f641df9e224ca46f34145828a3c5a0dfc065006605040dd81be83bb2d4c7c641a5802606942fb8065006607620e2cd6d01ae35e20d2c1a50046009c00980770bee07146cc41db885a0eea0d2c1cd002601940198077018206940a085f703b60194019868d0e0a077499482f71a9d07767d78e210316128483e41db80ca17dc01981db05ee01446d141db80a23eba0eccf3505ee35ea0d2c03300ca05040d281bf80ca00cc346870506f206fc0c5938b0942))))) (q (q (q (ReplayFast.packedGroup 6 0x1e602a80c10102015403c80330116019c34c8747011a1bfc14585f700264e8c05580b5016e3bf485284a122de3e6205bc28b00660dd47f1804504463c1205ac5fd00a902ae1fc90112232088c237847523060632045c1c300a901e602a80c100f202066418c8700ce00cc2fe8c8906c613ac645407980f2015418180c100264e8c02a808100be00cc34c873b0c660fe48d4911908de460c0458b5b099600cc34c8757085248c41d583dd0a9a117429184ff16ba4072045c01327460fe488c846f2306015404582230bfa3c3c0ca8f2881033eb49e1407980f201542fb8c5e80f302ac02f8ea70dfe01e46b68165010235ba055c05501824eb4a0280550156017c01985f703b102ae02a80132746017c01980ab1ade48c4250916f26c902ae34c87570462107c857808186ea01146bb405580264e8c02a8023010232e49ca8fad1a1902060608013274601540b883730032008c6b58eef010202d477981ff00da02ac0618de31dda10a40c08ef8816b2d4c036837317f63bc405580c3209a378c77680a987e2129c8884081803e320202accf300aa030400993a31dde4c5477a8ef12306019c019848b06c63baa03dc42d09da400a02ac05500264e8c03d8d0f260a34348c1846f22de128428994b10562117c684908b1a0d01ee0e5805500264e8c98a8ef3016a3bc4158845f1dd601ec7764055810201540e58013274602a405b93950a62343205bd315016e165c778916f019e128477583f7222102de2148067007603cc7b740a981020334776408180aa072c00993a3015233cc98a8ef71dea3bc48b78081094207f48888bfb07e20fdc8268eea815333cc0e5805501824c54a2e80671dda3bc477a8ef900e2097c7758de306b61a6c89640558396004c9d180550a6202a477893050bca164c006865901ae11bc2d983f11df23bac84483f28153004c9d181cb00aa14c42c981af01a23d5a02ac055272a0164686405580aa02a405ac0591de102a677c84a51cae13b4a5840598a2652c202ac59301a23bb201ed39b1ec1004e0608013007a034c22d80ed01d202d405480590006009c01180b700aa069465d870b1fd6122c3a2875507e2444c15d40558032008c001803b08520394a0f82a3035605ac994870b0e8a1adc36790370166495c1d480c9027201545de40e58852352c0b58db6816f008c0ab81b51b59016601d80b700d2016404f8cfc80b300ec03486970e16046c1ed83a9007601a434686cb2802053c15181ab232a047c0fb81fd0272016462040b78266055a054c0a900464e1465c8d8726c210a40ff81811b1502a67778069015200ec03486970e1604847b6814f1ef102d600980d301d200f406080e5016a009c0118019016e048c5c78cbb022632f2091c0e908b6507c0ed81c4816f36745da81131b2102d607480ed016a055c0348d3303fe46540a040b581d203b40198065016e1a5c38580b502370bdc9948d3e816b17dc31980b502463f2a072c01301a603a422d803d01820394013802300324d345d782831b01039607480ed01ca055c03480a881cb03b4008803300ca1a5c3858eef01ca046c090c1ff0325046e05d8f7681a700f400980c101a6046c9bc9307024200640119379007601a421485fd026e507c15181ab265205ac38587450d6e1b3c81b80b324ae0ea4064813900aa30ea09bc4291a9605ac7e14121a6f200ec0348121013e17f4694412180d200ec34b870b26f2119c09b411b8182004c01e80d300d2051c00080270032046c0908d211a1a05ec68d8711173d0486982811b828e006401180270182004c01e80d302ba046c2fe941f022a076c07893d3284230e43888f968237051c01180c1002600f4069811b1b0e4d840ff81211ee203347ab4121885a08e41da919e8237051c01180c1002600f40698187024207fc09d81ab02363d7c0668f808277510406693188243051c0608013007a034c0c385f5024104de99e82f726524daa090c03d0242048e0668fae824300f47e540e580d200cc34c8757296a4e9c21682390d6a3db2069c12301a612e40118121026e3edc6d280e51c2e3eec15181b2826f008c2fe8120826700ec03281cf01ca06c2091c0d30046048c0138023003217f46d28fa31f1e1c4461741239a1604867b1938526fa07fc0d58f69023744bc7f440d39dde02dc2fe8d22816f02dca108f20816f00cc03286970e16068a01ec013018200f422d80ed01d214c409080b701a6009c0118019023604ac0918cb6825703a46cb81c11775048e0ed941e82370e44034934d241232e46a08d89175e0f2c1c5823907e20c5c359917a81a702dc0908013007a14c407680c101a6046c09b845b01da03a4298811b007601a400386c50d2e1c5c92d8747084e03647eb92652006113c25084c509da13cc277846508de048c15187af198e0a2c081828482472d0c5a085f724d5046e01d80690d1a1b2c2b7863307b602d41d49403054606ac8ca811f03ee07f409c80591811034e03483910a6203b422d920901a63334874817681a715bc0699175029e05da069c06924b61d5c3a3934b023642f49c140b78242004c01e853101d203b422d80c1016e009c01180d3024604ac0ed814307c632ea095cd9707c63682091cd4307c64f62069d34d07c6360205bc0b7276a03b46848ccd07c613ac01b92c31a0e430c68840b780d2) (ReplayFast.packedGroup 6 0xdc3198697229e3f9c3858b5516a20c2414681e922c23fa412a82a90bfd0076009801d004e007c046401d80aa0074046801280ab015400780111de607fc1d791ab1df1023e05f8c82811732240528f0080ab4de4009808f004e007c011805516a6022a047c013015e00769bc8097001e00dc00980c11dde023c05b8eea801f4c5c08e8de301524de404b800f00260de405f8c80801f0de400980ab072200440ae80bd003a003c05e8eea803b018401d80111ad6007437f816f08be3baa05ec0610076072c1fc9134815702b49d140a9a6f23bb40288de281471bd4282847e812f0044779408f83fe00dc08a80a51902018c34b870b0325021605f8c6480ab02a47a2402d81d202aa008c11b00aa004400c8023004e030c01d80e5005a021404b8531025502160118427010a03a49d940858006021202ac0110046009c016811b26e50046061801101ca00b400980550236028c9d180ef01d6028c01d8d531bd60a8c28381f703fa300c82683cb07e2080c644806301b2023a051c03b00d2496c3a38757023e023e04b853101f50156009802d01ca0044061811b011e4e8c07780e700aa03ac01d8d531bd6322414580d10546035481a81f7264e4bf40a991cd0179023e04785312671023e30b803b00d21a5c38b925b0e8e028c04782a3026243bc8ca80e903f607e40818b591ada3c1c145842701b23f5c11b828520064604227854d09460bac8a5410380d246540fc81fb00761a5c38b90ef0546185c091828b050a0cb4175810316be431c11d4103807601a400386c5084e0364801918106fa040a091c0e91af203649fa83f71aed023e034803b26ea4dac9e493390cb60a2c21380d901da2f0c1fc808f18c5046e2fe80108187004401680c302360f8c9d5411ba75603c40ce830281e313ac9dd40c39aa20046091802d01ca4c5c08e81331fea004405d8037022a01a407880e91fd6122c92283f1071a45641d48aa70cbe362460d8f810942030a078c06902ba3dc408d80f0826700b40728123262e0474097937901de4e8c01b92c30e8e004405d8ef706ae3be2098c0370d1a3f6c79583571e59048e09183e31dd9048e7759317005a039408e812f0022048c9d180ef03a23d5a091c03725863bc477690c3024313ac77a411f884e45ec85d8398823b176c99c40cf9e4617dc0e5409ba6ae3612016c02d26763eb404d40c3855a443a04dc02d2676144c8188013005a4cec1bc9183017e033c06080c3023e026c031816c81374cec1bc8013017e047401d810f0136056205bc063016d047e6b58eeb004602fc2378c81015a018c1fc93911bc5033e067933b023e4d0c0488d6f05160a8478b40cfa67604841e280ce82434cec9d5811f81223bb208dc427020d034e2fe8c2e81a350346b9828b05423cb2055c5f71b31015602a8ef11e0200ec0318d7305163f9405540558bfa4c3403183f900a902be77680c51901023e7f3808f2301020e060808280ab00ec92d8055223100b60169317002602bca6a8013005a4c5c0578379017e0472057c0190046007c0bf8c0306e6456405f849d18b501c606093ac805b00b49d180d100e2030400980af00d200ec298810f023502be01d8b531dde35c414581c118022c5c03080ae80e300b406880c100e24e8c0cf80691dda070406940d181a200ec016931701824e8c08f8f1b00d23bc40d08c02823f413400583f100ba3c6c06c809681a303049d19317005a3c6c06880691de2051460140d1a0ee3c3a016c0d1267600b49d1803b01823bfc034810f06f20562068d33b005a4e8c072803b00d2043c04dc379002602fc06883790136046e77b80fb8bee3cfa072c0c101874edc77740bd85ba502a035c06b0179023e0fb808e816b164c006865908de52f42d9402d81ca00b4048c04f228a0242016c0e5018602d498b9331262e4e8c1ba8c03005a0114034869921863ca2072c0c3274602d4776806901a7051409840c3a62e030c06983c5019e3c02069c0c304ce3d12061d31701864eac1e280cf2681034605b83631915030e05a8eed078a030c067c04f0121030e118841f002603149d1931700d218cc644819507f209d479493a5218611dc37f878904a61ac4808840309963f840cb40b78d321d5c1fc948322ee446205ad31701824e8c0098eff1e363c340ca8155018a3c7c6f48c87006e052489d40af814a321a054c0c51925023677580a51901022e6bf80a518a901b66b680a518a5015607d847502cd004e0368013274601540779309260a01b604580c100264e8c02a931701de3c6c033806d2421022e06080132746015407380ef0116008c6aa80190046009c07380eb0bfa35fc6c18baf1a820f8c82680a91ca9022e06080132746015498b921101de022c03393c0811700cc07780110d2e1c2c0a5406d8066039c077817c80ab022c00993a300aa01b405a80af0046007c2fb8c5f1ffa32ba045c06d00264e8c05a801f004e020664180b91e0101b6045806d00aa004c9d185fd010233ea045c0132746015404685fd0bee02dc0459230816f0304791408d80da015400993a30bfa17dc04680711e59023678780818916460a036c06d276a015203cccf719f60554665406d80f2015400993a30102019c01986990e8e17dc2fe806d1e2e4294045c4a122de3cb2036c06d0185020603c80c100264e8c05a80b91e35)) (q (ReplayFast.packedGroup 6 0x460c250807c80af00d402b4085806a4caa041c6990e8e1d5c08f407b80d24e8a03cc4071fd5015e217932080a314440779030809f10247f540378bf23632019d3150065008601092008067003c99b8f2d001f0144007402580c6323a007c00f004a4fa41f184eb1dea01e477540258bee00949fd80051d11003e02b800e804b00cca36400f804a003c018cef927ce001473d4025801e00cc75c400fa79601ec012800f00e610dca2385090a06121c02783e8804b4edc01993fd06ea011404185f71d7e39447848d7b006e01a401280308107038487c8e948103090415b407b8162003a03cc19d0121013e2a293ee806703f401d804f254a164c0198f09033a3cea019c033033a17dc77a404fa0fa12c4027837080bb0c0c77540338bee3baa007c00f27d2003c9fe4013a7f200462fd85f71f81003e060800f019d002e0058baf00323562005c0230015003e009853100220f64007402b8056009c6b0402ba65e3a7a008c011005600ca02dcce3004e341a015c02b0021014e68f802719d100ae01583028037014c013801b17bd01565fe80191cf9014e7468019181d005600a8019003e2dd200acb93002a3112019c1711cf5004e07e80331fb2004a019c011004e39ec015c027277d0046008803b000a00ac671801100760014674802b8022015401d800500ce00cc01580531ba63adc03d86f480a7001473d8067054a014c743402b8022015401d800500ce00ac008803b00aa0ab4033800500a617dc74b402b9d3200ac75b4055819a00ea020ce9f06b63ad2018cf0900aa3cea007c00f00ad00ae11c90ee80530fdc014401d87ee3d42008c01d007600440158cf3276a00ae02b945500a200ac77a8de300ce00c402a8eea8057015c02885310bee37cc2fb8067006200ac02a8f088057019c01886990eae0f9c37f868d28aa17dc7e68f9d1d6a3b6473484ed196240ac6dc933f03ee07cc0f89393053208cc33793a2805347c41c1401d805239cc008801d00ba00ac02b8ec08057019c2fb8ed102262fdc5a9809901b9007600e802999e233b200ece731d7200a400e8011008212dc015803127c900ae03380550056045c9dc404180223a54015803100a24f92015c06707ca015434c86930dfe1cec36385f71dca35a400682b105164cfc23780b501ba07dc87a8101078e016c5fb402980ba004601d804100520f8c01580791dd60674008836280f3019c679401189d603e40aa801080570484014c02b09d603e41f18155072237bc03c93a31bca01a40aa84eb01f237bc0ce802906c501e622d80ef00f2379406f8bc2805713ac07c83e3005602049d18e851cfa01a41fb819d06b6454c9c69398810303bc742847d19c239f40338362805703c41f184eb01f202049d1830300d213ac07c83f7033a0d6c8a9938d00560542040c08100ce4ed2040c47d01de116c3488363031e1ab467a80890101010601d83e302aa13ac04193a31baa13ac1f180691d7a3aec0208cea8107460c2378ebd1d76375467583f70062019c88c407186f21502036c4051d5101ae0f2844680c3006c32d405d9d8a17dc771401d80ba0074766405d8bf64f8202ac19d06c501069c6819d06b500ee01d8f430bee3bea01dc5f30bf63be2014c5f717a600a466b401d8bee3ba200bcc1f0be63072009cf510be63d4a008c011173200c45e24011805200ac666400f8882449a005c01717bd00160058011001e001400983790046007c013806d16a6023a008c013262e001400780e901da0064011801f004e2eb49b98c530826012c06d400f800a007c01393170026022c0ff80190046009c6b98c031e024dac38882171e1e0ea48d58f2c800b0014005c00f00224ffa002c03b003a06ec002800b00e2003a01dd317018200149e0800e800b003c009806106f2001401d801d008202aa002c061003a01ac25b8e950026018400e806b0dea144c25b808d0a0a03041bc905f014611bc276805d000a002c00785f700aa3fbc6cc406ba756003a02ec01d00c207fc007805d0dea144c9d180690139017600e806106f2002c00780131ade01ac78b82a527b6045c642401d803a4f2c0074055818a317a020c069013d002e046801d03fe003c00980c105164cfc2fb86ff0d92020c02a8097001600ec7e8916f010a4e8a005c1ff267e1be47ed85f70a0e0bdc14c805d008212847e892c100163e4a020c469026a11bc0204097801e17dc0608e1a80ab0154041c00f0bee023400e81ff0026018404b803b01064e8c2898df30dea3c5a041d33f0dfe1b24357828b0106021678b84b708d211bc80380c5191d020e1bc8083018a31a47f09007058e389a041c0830109025e0308379001e17dc00e801305ee01a49d180ad1be50236007801d1ffe0182041cfe1200e0b1c70940619aa2003a02ac00f262e03049e0401d83fe003c00980c1232a4d7c00e80550106025c9d18061011a321a04bc513205635c2046c379017d020e0418055801e4ca438586cf006e0a8c8cc828727b6086c0ff919500ba4d7c98b80c100d2018c9d1805522de128409281a9237617dc82b8fad18a501566b98c8916ae2d9c24a849b093a105420b401d801e045498b8011018200749e080e90e010076007935f03fe465498b80691aa5003e98b801d001e008c9f18ef0801f0044779801d001e4c5c060937901de4e8c9f190ff03fe) (ReplayFast.packedGroup 6 0x10bc1d88f4e80c31cf439a80611dd501d65fd807500fa3d1a028c02500a2001c04080af004a014401d8067006a3bc408c941880a3001c043848b00a2460c0094087810e43f2046cf6b1ec1021e01d944d007900ee01d8007004a021c983808d1a2d023e0388058811b2e5c03e8cf4810f00ec043848b000e460c68b4087a60e00ee00380251aa201fc01d408181de0f5a01dcd51000e00942fd80810076023421780871e490236040803b006a004c077851108d63c2c97d8c0c810f022c7a0403b80ea00ec77f408180a2122c8c1801080ff10a4033807b806a01e607780f280c31444077915700fd015625d8c8c805f017c9ad4007800e00bc00d800b00322d4c58e402988520ec4014402f800e39040038cf3000e0094017803500ca3bbc21480551dd60da45fd405580aa4c9402187571dee017406b8efa80ab119c778402f804a001c5fd802f1dd6015477883b100ca00d402b809d1ded01560178eeb264a1d1c0438ef8805f4c54778808b00863bda003c0070032008c0138055175a2d4c8d6400d8032007c807807a800f0034012807919f22e5c975802f000e1cd42fe8cfb00c233d40408d3a80c301841d88d01019601c467f408181ae020c6804079801a513469d400d804a01e49d18081006a497c39d875700ca023c006808d00ba30341d88097019601c479e408d80ca00d492f8011001b1cec3ab8747013e10a404680a101220ec403f9421019611bc0068f38814314c4604408d811a07541fb84eb180d027e600808d0a623c82047c03524be1d5c047801100ba042c785408f86f200d492f875700ca023c214809f01763c1c08483de813f116c01a925f0eae01940888043010a425c0878bfd1ada128427693750516038c232408f9dfe010c06b8f208103009403c80352746497c3ab808f2746020401a925f0e764f0c2fe8c03076201fc065818c810300d492f87570102023e9e1805d076d02069e180811c3a035c2338f2a810300d492f87570e8e4bfc85e8f0080f301e4040408b86ee022a040d44d1cb501e6012803500ca497c39d8081011e01e403f827308de0fc48e48097013b16640db81a6812f00d492f8747011a3f3a03cc02500f251347ec407980ca0ddc01a8b53009e01e4021808b1af2323414581851fc5010e0218056811f51348bf408d885e4c02045c599014102062fe85fb289a3cba03dd0e1018101ce2fe80b680c717f45cf405d885243c2023c37901d2518a019c5fd1a5d00960128eed004a00ca004c00906da10240c483ec8083122c1ca84a10cbd00ee03e8c00803b009c00f8ca4801f4cec007801d1dda0074012d33b001e4eaa00ec0732676009407793a300d200ec29880e908b64f74023801d000204bc01180491b11007699d803b09d6011c020933b00760094298807301de4e8c03480ed00f601746f180970e8e1d5c00e8f811e9e3ddc25581d6803b0d5c8bd801d1efd017699d803b004a14c4023807301de4e8c03485db00720172023c03b267613ac039803b004a4cec29893dd0082018c07793a301da01ec2fb8f3f00d203a407685f71be6109c9d98f09008e3cd203dd1f5289602740404063a67603bc9d180690a62018c000802301d217dc0248dba80c74cec29880ef274601a407685f71be600e40418f3e80834cec01d80250a6201cc07793a300d203b4074845b00824c44005868d1fb6018c03d8c1d18360d5c5e2407b80f63e048ba80a31e9d01ee21380611fae027c255938280c703b4988853100bb020c77b4041a67600ec012853127ba01cc07793a3008201a42fb805d1e7e01846054041a67603bc9d180690a6203a42fb8041004600645de40419e7e302c0178082804b4cec00780251dda00ec99d8531004a4cec1bc8041017e320403994d51dd60fe40318e7b003e00ec0588ef72746109c8bd80f704ea1d3c3ab8ef307521aac04b84eb0416378c77a911d1fc235aa020c025267600ec0398e7b17f600bc0208ef7019a035c9d18eeb00d2069a020c0251cf62fec00c933b007601cc0208eeb011a01f403d4041804a01cc99d80a51902018c0454025a676003c9d5933b00e60de42fb8025048a437c0fb8041017e47d49df8c8f1e6a53540388f091e760fe41d782232121010699d803b004a17dc03980cd2746023c0348041181600bc0d380d71e1101062fb8be9005e035c0388699008100962fb803b00e64cec1bc93dd017e02c401293a31e7e323c21394d5003e03cc784803904a60fe46f9846f22f600343a78f3b03761aac7f093b2811f4cec1bc94d5011d0336058933a8117109c00c808a818b03342f98f791ea2031464d40cd9ef632747a980c587f203da061c0c30be6307400c802f011a03fc7a840c3983e006401780ff183e02347a940a986f20282039c03b00e602a4777407d876200bc03e40a980764edc039d33b001e166c2878075226e01cc8f180a9205603b4093848108ca04f426d865d0c1e0a5c1af867922d902a605490a2816f009c05b40c1803e00645c340bd804600645db40b780323082057c0d721f902b6607801b005e0462055c01f00463182054c24523f6490c21c94ab02ea04b2051c3b12281027e60e93011ea10276a25820b23ea0b64a0e409981de535204bc039258502463a387570e760e12047c0bf00d5023601783b101e9022e01780f281130ec439f407da2de))) (q (q (ReplayFast.packedGroup 5 0x3a4076868f0a4a4e8c00b83af090200fc06483c7016602d40d58e22802f113c250846d01da03a423284c5075217dc22d8481007e032405981c903562d24935401189d60042006c0290032002c0038025002e17f42fb841b001a00d434c873b1f760f6c1d78fc30416512c8fa94312542025416c8347075208a40108c88802f00a400c80250722111400b85fd001a00d434c87570bf617dc2fe859d21fa3eec5b880450cb210a480194c324620f6c4d2854d075a0f42014c5f70bf651347a1401980524cec012800b0032006c77a80350d321d5c77580931ddd006677a808b1dd600d400c939300de00bc0b493e880330064775804127d100e677b90091de500be0328e408037019400d943480534eec01c85f7267600940178029006a1a643ab80931e4500be99d80250bf617dc7a1850f0bee00bc81593b28083166c01a81b7009a47dc7b284a108de021402a402f806a0a2c017859b036e0134647403ba056315a01cc00b060500a6032806700be4e8c9c98c8680374e4c9d140178016106a006c0671e35002e0068cf300160034012801701160264266803501ae02342149001200611847784017801600340128391002e482400d8eef272650d403d401b802e00d400d869900ce00f200dc7470eae42f47774017802a4de2005c00d004a002c9d180171ddd002e003800b001a4de200cc05f1901003600680190bf6035c6824019801a35440038019013217ec01293a300d2122ca6a838d01da0ea41e4801b19b2010466a401b80d200e495d80830942197c69c40199aa200342fb8d270bf65354027815b1a090036012800d0852019c01a8d51002e01e49d14017a6d242ec1ed400d801a022c06b8010802b03bc063400d9aa2026401280071aa2002c9d180431e41002e245806d00960e32003c007002e00640058b99002a02e4031400b802e001c006801b00160c4c1b980a6801b005c003800d005202e40354029800e0264006c00d00e6005a006c025001a10a400b8003000217f408380bc801b005c00c800d01a5005e01d8cf3002e00a40388051004a01842148067006a00ec1b48b1c80a3014401d82f080530094030800700fe0094003803b00a2005c03080290852019c04480671e9e02b47a44029806a019c60d8119182a03bc02c80c2802f014401280350076001c0308067085201d40778017005204347a64029804a001c01d805100c201d400b80291dd5005e6078c1907ee530c3a78735033611bc8c1801680eb10a40338035163a01d41b48f4c80eb00a41784061807601840458eee80c3014401d8025000e021c03a8bfb002603bc01a851108da1284030839d0736) (ReplayFast.packedGroup 4 0x9c20d80118016001c011801f004a0044009804f002a116c9c294d480272d4c62a40118016001c0118003000200940088429020e026a008c00b000e008c00f8011007a002602684090012166c84180371b0900460af8c968017001c012800b0022004c00b85f700ee00aa00bc02705e9004e0088007004a004c00ac429000600042458feb020a0e32009c0110016001c01185f716a636b2008c0070022009c20d40118016001c0118003000200942fe85f71b6606647dd400b800e008c0138d510016004400a804d01d2004a00ac5fb0039004e2fd8d9a8023013c006c5fb16a602aa005c023004e04a4005802d0099002e01380230a1e007c01d4007800e33cc9da8007803200440388017004a001c0058019001a004400d8015011e03bc1c892090026082ca2591f5068e093c137858d07520082009d3930025008601a90f708de11a423584a109da395c7774013a7be0314009401b8032004403880170022003400c8025006a001c010801b27461a643ab80290416512c8fa84eb068e093c137858d0752015c7c1805d1ecd00a601a86990e8e00e2010c5950151005e006800b1dd500469bc800d801a0064038800d0052006401280350016001c2fd801100ce10a4801923107b61a6434684ed0a9a12841d48757202a11b423294c301de)) (q (ReplayFast.packedGroup 2 0x1c029800b000e008c0018001004a00342fd801100262d4c66440138016001c0118003000200945a980d700923312008c5fd0066330406b81b9020d0036005800700464c1c006804f16a632fa006c00b000e007c62481290019002e0038023004e00940058011030635fc009804700de01dc7a34013800e) (q (ReplayFast.packedGroup 1 0x42fb85fb000a3d0a000d46f001e4f7401280070002000c00f80230016003402d8c4719722d4c65c83911a1a00249818d0b020e035c904400d8016) (ReplayFast.packedGroup 0 0x8031277e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31787 : (runProg 6 (evenMask 217) (s31787,get4 s31787 0) p31787).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 58] [63] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [63] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6479 := (m.poolC false [20, 54] [63] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6693 := (m.poolC false [54, 58] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h57 h66 h67 h82 h85 h89 h104 h111 h114 h115 h122 h123
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s31787 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4062,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z995,Z4774,Z995,Z995⟩,⟨Z1943,(R (R Z6821 u21 21) u85 85),Z1943,Z1943⟩,⟨(R u122 Z2984 122),(R Z7348 u89 89),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z262,Z4232,Z262,Z262⟩,⟨(R u57 Z1258 57),Z5082,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨(R u122 Z2165 122),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7505 u21 21) u82 82) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z483 u9 9),Z4414,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u32 Z1520 32),Z5522,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2319,(R (R Z7114 u21 21) u85 85),Z2319,Z2319⟩,⟨Z3496,(R (R Z7645 u21 21) u85 85),Z3496,Z3496⟩⟩,⟨⟨Z671,Z4590,Z671,Z671⟩,⟨Z1727,(R Z6720 u89 89),Z1727,Z1727⟩,⟨Z2671,(R Z7239 u89 89),Z2671,Z2671⟩,⟨Z3793,(R (R Z7728 u89 89) u123 123),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4102,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1113,Z4839,Z1113,Z1113⟩,⟨Z1978,Z6841,Z1978,Z1978⟩,⟨Z3018,(R Z7386 u123 123),Z3018,Z3018⟩⟩,⟨⟨(R Z298 u66 66),Z4276,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1373,Z5248,Z1373,Z1373⟩,⟨Z2189,Z6996,Z2189,Z2189⟩,⟨Z3337,(R Z7532 u82 82),Z3337,Z3337⟩⟩,⟨⟨(R Z534 u9 9),Z4454,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1558 96),Z5764,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2348,Z7138,Z2348,Z2348⟩,⟨Z3589,(R (R Z7663 u21 21) u85 85),Z3589,Z3589⟩⟩,⟨⟨Z719,Z4638,Z719,Z719⟩,⟨(R Z1812 u115 115),Z6742,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z2749,Z7261,Z2749,Z2749⟩,⟨Z3859,(R Z7768 u123 123),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z159,Z4152,Z159,Z159⟩,⟨Z1191,Z4946,Z1191,Z1191⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z6872 u123 123),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z3134,(R (R (R Z7423 u21 21) u85 85) u89 89),Z3134,Z3134⟩⟩,⟨⟨(R Z347 u67 67),Z4318,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1418 32),Z5353,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2242,Z7046,Z2242,Z2242⟩,⟨Z3397,(R Z7578 u89 89),Z3397,Z3397⟩⟩,⟨⟨Z590,Z4506,Z590,Z590⟩,⟨(R u96 Z1600 96),Z6105,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2386 112),(R Z7177 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3645,(R (R Z7684 u21 21) u85 85),Z3645,Z3645⟩⟩,⟨⟨(R Z772 u111 111),Z4682,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1852,Z6766,Z1852,Z1852⟩,⟨Z2797,(R (R Z7295 u21 21) u85 85),Z2797,Z2797⟩,⟨Z3881,(R Z7817 u123 123),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4186,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1216 32),Z5014,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u57 Z2095 57),Z6916,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u122 Z3202 122),(R Z7451 u123 123),(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩,⟨⟨(R Z404 u104 104),Z4358,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u96 Z1456 96),Z5402,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2280 112),(R (R (R Z7083 u21 21) u82 82) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3446,Z7619,Z3446,Z3446⟩⟩,⟨⟨Z622,Z4550,Z622,Z622⟩,⟨(R u96 Z1645 96),(R (R (R Z6485 u21 21) u85 85) u123 123),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2471 48),(R (R Z7213 u82 82) u123 123),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3686,(R Z7705 u89 89),Z3686,Z3686⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4730,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6796 u82 82),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2865,(R Z7330 u123 123),Z2865,Z2865⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4072,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1015,Z4791,Z1015,Z1015⟩,⟨Z1957,(R (R Z6825 u21 21) u85 85),Z1957,Z1957⟩,⟨(R u122 (R (R Z2993 u114 114) u121 121) 122),Z7355,(R u122 (R (R Z2993 u114 114) u121 121) 122),(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩⟩,⟨⟨Z270,Z4246,Z270,Z270⟩,⟨Z1312,Z5151,Z1312,Z1312⟩,⟨Z2169,(R (R Z6975 u21 21) u85 85),Z2169,Z2169⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R (R Z7510 u21 21) u82 82) u85 85) u123 123),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z501,Z4426,Z501,Z501⟩,⟨(R u32 Z1530 32),Z5547,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2329,(R Z7119 u89 89),Z2329,Z2329⟩,⟨Z3503,(R (R (R Z7650 u21 21) u85 85) u123 123),Z3503,Z3503⟩⟩,⟨⟨Z694,Z4600,Z694,Z694⟩,⟨(R Z1759 u114 114),Z6725,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7244 u89 89),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3816,Z7734,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4116,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1141,Z4864,Z1141,Z1141⟩,⟨Z1990,Z6849,Z1990,Z1990⟩,⟨(R Z3078 u58 58),(R Z7393 u123 123),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z310,Z4286,Z310,Z310⟩,⟨Z1377,Z5273,Z1377,Z1377⟩,⟨Z2205,Z7009,Z2205,Z2205⟩,⟨Z3359,(R Z7541 u82 82),Z3359,Z3359⟩⟩,⟨⟨Z545,Z4470,Z545,Z545⟩,⟨Z1572,Z5773,Z1572,Z1572⟩,⟨(R u48 Z2352 48),Z7152,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3615,(R (R Z7668 u21 21) u85 85),Z3615,Z3615⟩⟩,⟨⟨Z724,Z4650,Z724,Z724⟩,⟨Z1818,(R Z6750 u82 82),Z1818,Z1818⟩,⟨Z2762,Z7267,Z2762,Z2762⟩,⟨Z3863,Z7776,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z165,Z4160,Z165,Z165⟩,⟨(R Z1195 u85 85),Z4967,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2035 48),Z6893,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3152 u121 121),(R (R Z7427 u21 21) u85 85),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z353,Z4330,Z353,Z353⟩,⟨(R u32 Z1425 32),Z5374,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2249 48),Z7052,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3418,(R Z7584 u89 89),Z3418,Z3418⟩⟩,⟨⟨Z595,Z4516,Z595,Z595⟩,⟨(R u96 Z1604 96),Z6255,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2390 112),Z7181,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3654,(R Z7690 u89 89),Z3654,Z3654⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4692,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1859,Z6770,Z1859,Z1859⟩,⟨Z2821,(R (R (R Z7308 u21 21) u82 82) u85 85),Z2821,Z2821⟩,⟨Z3885,(R Z7832 u123 123),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4202,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1229 96),Z5020,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2133 u121 121),(R Z6930 u123 123),(R Z2133 u121 121),(R Z2133 u121 121)⟩,⟨Z3233,Z7455,Z3233,Z3233⟩⟩,⟨⟨(R u65 Z441 65),Z4374,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1466,Z5413,Z1466,Z1466⟩,⟨(R u112 Z2287 112),(R (R Z7093 u82 82) u123 123),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3455,(R Z7632 u123 123),Z3455,Z3455⟩⟩,⟨⟨Z634,Z4562,Z634,Z634⟩,⟨(R u96 Z1651 96),(R (R Z6489 u21 21) u85 85),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2517 113),(R Z7225 u123 123),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3716,(R (R Z7710 u89 89) u123 123),Z3716,Z3716⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z4736,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1919,(R (R Z6804 u82 82) u123 123),Z1919,Z1919⟩,⟨Z2879,(R (R Z7335 u21 21) u85 85),Z2879,Z2879⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4082,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1036 u82 82),Z4798,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1967,(R Z6830 u89 89),Z1967,Z1967⟩,⟨(R u122 (R (R Z2997 u114 114) u121 121) 122),Z7364,(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩⟩,⟨⟨Z282,Z4258,Z282,Z282⟩,⟨(R Z1333 u58 58),Z5163,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u122 Z2176 122),(R (R Z6981 u21 21) u85 85),(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨Z3321,(R (R Z7514 u82 82) u89 89),Z3321,Z3321⟩⟩,⟨⟨(R Z509 u66 66),Z4436,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u32 Z1534 32),Z5589,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2339,(R Z7123 u89 89),Z2339,Z2339⟩,⟨Z3531,(R (R Z7654 u21 21) u85 85),Z3531,Z3531⟩⟩,⟨⟨Z703,Z4610,Z703,Z703⟩,⟨Z1765,Z6732,Z1765,Z1765⟩,⟨(R u113 Z2708 113),Z7249,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3824,Z7743,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4126,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1146 u82 82) u85 85),Z4911,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z2001,Z6858,Z2001,Z2001⟩,⟨(R Z3103 u123 123),(R Z7404 u82 82),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z320,Z4294,Z320,Z320⟩,⟨Z1385,Z5321,Z1385,Z1385⟩,⟨Z2217,(R Z7029 u123 123),Z2217,Z2217⟩,⟨Z3380,(R Z7553 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R Z559 u67 67),Z4480,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1576 32),Z5819,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2362 48),Z7159,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3619,(R (R Z7673 u21 21) u85 85),Z3619,Z3619⟩⟩,⟨⟨Z747,Z4658,Z747,Z747⟩,⟨Z1822,Z6754,Z1822,Z1822⟩,⟨Z2780,Z7274,Z2780,Z2780⟩,⟨Z3873,(R Z7789 u123 123),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z187,Z4168,Z187,Z187⟩,⟨(R Z1200 u85 85),Z4979,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u48 Z2044 48),Z6904,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3179 u58 58),(R (R (R Z7432 u21 21) u85 85) u123 123),(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨Z378,Z4338,Z378,Z378⟩,⟨(R u32 Z1432 32),Z5380,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2259 48),Z7060,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3430,(R Z7595 u123 123),Z3430,Z3430⟩⟩,⟨⟨Z606,Z4526,Z606,Z606⟩,⟨(R u96 Z1608 96),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2404 48),(R Z7188 u82 82),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3663,(R (R Z7695 u89 89) u123 123),Z3663,Z3663⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4706,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1866 u104 104),Z6774,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2834 u115 115),(R Z7314 u82 82),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3982⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4214,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1238 96),Z5038,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2138,Z6939,Z2138,Z2138⟩,⟨Z3252,(R Z7488 u123 123),Z3252,Z3252⟩⟩,⟨⟨(R Z455 u89 89),Z4386,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R Z1490 u21 21),Z5444,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2307,(R Z7105 u123 123),Z2307,Z2307⟩,⟨Z3464,(R (R (R Z7636 u21 21) u85 85) u89 89),Z3464,Z3464⟩⟩,⟨⟨Z648,Z4570,Z648,Z648⟩,⟨(R u96 Z1658 96),(R Z6645 u123 123),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2645,(R (R Z7230 u21 21) u85 85),Z2645,Z2645⟩,⟨Z3756,(R Z7714 u89 89),Z3756,Z3756⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4741,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1924,Z6811,Z1924,Z1924⟩,⟨(R Z2892 u104 104),(R (R Z7339 u21 21) u85 85),(R Z2892 u104 104),(R Z2892 u104 104)⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4090,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1041 u82 82),Z4817,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R Z1972 u104 104),(R Z6834 u89 89),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3005,Z7371,Z3005,Z3005⟩⟩,⟨⟨Z293,Z4268,Z293,Z293⟩,⟨Z1360,Z5179,Z1360,Z1360⟩,⟨Z2180,(R Z6987 u89 89),Z2180,Z2180⟩,⟨Z3327,(R (R (R Z7520 u82 82) u89 89) u123 123),Z3327,Z3327⟩⟩,⟨⟨Z519,Z4446,Z519,Z519⟩,⟨(R u96 Z1548 96),Z5671,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2343 u111 111),Z7128,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3564,(R (R Z7659 u21 21) u85 85),Z3564,Z3564⟩⟩,⟨⟨Z715,Z4626,Z715,Z715⟩,⟨(R (R Z1788 u33 33) u51 51),(R Z6737 u89 89),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u113 Z2719 113),(R Z7255 u123 123),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3831,(R Z7752 u123 123),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4138,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1167,Z4940,Z1167,Z1167⟩,⟨Z2019,Z6865,Z2019,Z2019⟩,⟨Z3109,Z7415,Z3109,Z3109⟩⟩,⟨⟨Z334,Z4306,Z334,Z334⟩,⟨(R (R Z1410 u89 89) u123 123),Z5342,(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,⟨(R (R Z2236 u111 111) u123 123),(R Z7042 u89 89),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨Z3392,(R (R (R Z7567 u21 21) u85 85) u89 89),Z3392,Z3392⟩⟩,⟨⟨Z565,Z4490,Z565,Z565⟩,⟨(R u32 Z1580 32),Z5858,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2376 112),Z7169,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3639,(R (R Z7678 u21 21) u85 85),Z3639,Z3639⟩⟩,⟨⟨Z762,Z4670,Z762,Z762⟩,⟨Z1843,Z6758,Z1843,Z1843⟩,⟨(R Z2785 u114 114),(R Z7285 u123 123),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3877,Z7798,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4176,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1209 32),Z4996,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2050 48),Z6909,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u122 Z3189 122),(R (R Z7442 u89 89) u123 123),(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩,⟨⟨Z385,Z4348,Z385,Z385⟩,⟨(R u96 Z1446 96),Z5393,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2273 112),Z7067,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3436,Z7605,Z3436,Z3436⟩⟩,⟨⟨Z616,Z4538,Z616,Z616⟩,⟨(R u32 Z1640 32),(R (R Z6455 u21 21) u85 85),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2408 48),(R (R Z7204 u82 82) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3672,(R Z7699 u89 89),Z3672,Z3672⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4716,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1871,Z6787,Z1871,Z1871⟩,⟨Z2840,Z7322,Z2840,Z2840⟩,Z3994⟩⟩,⟨⟨⟨Z247,Z4222,Z247,Z247⟩,⟨(R u96 Z1245 96),Z5055,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2158,(R Z6949 u82 82),Z2158,Z2158⟩,⟨(R (R Z3262 u111 111) u123 123),(R (R Z7499 u82 82) u123 123),(R (R Z3262 u111 111) u123 123),(R (R Z3262 u111 111) u123 123)⟩⟩,⟨⟨Z472,Z4398,Z472,Z472⟩,⟨(R (R Z1514 u85 85) u89 89),Z5464,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2314,(R (R Z7110 u21 21) u85 85),Z2314,Z2314⟩,⟨Z3489,(R (R (R (R Z7641 u21 21) u85 85) u89 89) u123 123),Z3489,Z3489⟩⟩,⟨⟨Z665,Z4582,Z665,Z665⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6715,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7234 u21 21) u85 85),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3761,(R (R Z7721 u89 89) u123 123),Z3761,Z3761⟩⟩,⟨⟨Z990,Z4745,Z990,Z990⟩,⟨Z1931,Z6817,Z1931,Z1931⟩,⟨(R u57 (R u49 Z2910 49) 57),(R Z7344 u89 89),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4064,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z997,Z4786,Z997,Z997⟩,⟨Z1950,(R (R Z6822 u21 21) u85 85),Z1950,Z1950⟩,⟨(R u122 Z2985 122),(R Z7349 u89 89),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z263,Z4234,Z263,Z263⟩,⟨(R u57 Z1267 57),Z5086,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨Z2166,(R (R Z6972 u21 21) u85 85),Z2166,Z2166⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7506 u21 21) u82 82) u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z484 u9 9),Z4418,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1521 32),Z5525,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2326,(R (R (R Z7116 u21 21) u85 85) u123 123),Z2326,Z2326⟩,⟨Z3498,(R (R Z7646 u21 21) u85 85),Z3498,Z3498⟩⟩,⟨⟨Z676,Z4594,Z676,Z676⟩,⟨(R (R Z1735 u33 33) u50 50),Z6721,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨Z2672,(R Z7240 u89 89),Z2672,Z2672⟩,⟨Z3794,(R Z7729 u89 89),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4106,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1114,Z4860,Z1114,Z1114⟩,⟨Z1981,Z6842,Z1981,Z1981⟩,⟨Z3052,Z7387,Z3052,Z3052⟩⟩,⟨⟨Z300,Z4278,Z300,Z300⟩,⟨Z1374,Z5269,Z1374,Z1374⟩,⟨Z2198,(R Z6999 u123 123),Z2198,Z2198⟩,⟨Z3339,(R Z7533 u82 82),Z3339,Z3339⟩⟩,⟨⟨(R Z536 u9 9),Z4458,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1559 96),Z5768,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2349 48),Z7145,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3591,(R (R (R Z7665 u21 21) u85 85) u123 123),Z3591,Z3591⟩⟩,⟨⟨Z720,Z4642,Z720,Z720⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6746 u123 123),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z2750,(R Z7263 u123 123),Z2750,Z2750⟩,⟨Z3860,Z7769,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z160,Z4154,Z160,Z160⟩,⟨Z1192,Z4951,Z1192,Z1192⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z6879 u123 123),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z3135,(R (R Z7424 u21 21) u85 85),Z3135,Z3135⟩⟩,⟨⟨(R Z348 u67 67),Z4322,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1419 32),Z5354,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2243 48),Z7047,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3399,(R Z7579 u89 89),Z3399,Z3399⟩⟩,⟨⟨Z591,Z4508,Z591,Z591⟩,⟨(R u96 Z1601 96),Z6107,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2387 112),Z7178,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3647,(R (R (R Z7687 u21 21) u85 85) u123 123),Z3647,Z3647⟩⟩,⟨⟨(R Z773 u111 111),Z4686,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1853,(R (R Z6767 u21 21) u85 85),Z1853,Z1853⟩,⟨Z2807,(R Z7296 u89 89),Z2807,Z2807⟩,⟨Z3882,(R Z7821 u123 123),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4190,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1218 32),Z5015,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2110,(R (R Z6920 u21 21) u85 85),Z2110,Z2110⟩,⟨(R u122 Z3203 122),Z7452,(R u122 Z3203 122),(R u122 Z3203 122)⟩⟩,⟨⟨(R Z405 u104 104),Z4362,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u96 Z1457 96),Z5404,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2281 112),(R (R Z7084 u82 82) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3451,(R Z7621 u123 123),Z3451,Z3451⟩⟩,⟨⟨Z627,Z4554,Z627,Z627⟩,⟨(R u96 Z1647 96),(R (R (R Z6486 u21 21) u85 85) u123 123),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2477 112),(R Z7216 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3688,(R Z7706 u89 89),Z3688,Z3688⟩⟩,⟨⟨Z941,Z4732,Z941,Z941⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6797 u82 82),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2866,(R (R (R Z7332 u21 21) u85 85) u89 89),Z2866,Z2866⟩,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4074,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1025,Z4792,Z1025,Z1025⟩,⟨Z1958,(R (R (R Z6827 u21 21) u85 85) u123 123),Z1958,Z1958⟩,⟨(R u122 (R (R Z2994 u114 114) u121 121) 122),(R Z7360 u123 123),(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩⟩,⟨⟨Z272,Z4248,Z272,Z272⟩,⟨Z1315,Z5153,Z1315,Z1315⟩,⟨(R u122 Z2170 122),(R (R Z6977 u21 21) u85 85),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨Z3317,(R (R (R Z7511 u21 21) u82 82) u85 85),Z3317,Z3317⟩⟩,⟨⟨Z504,Z4430,Z504,Z504⟩,⟨(R u32 Z1531 32),Z5550,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2330,(R Z7120 u89 89),Z2330,Z2330⟩,⟨Z3505,(R (R Z7651 u21 21) u85 85),Z3505,Z3505⟩⟩,⟨⟨Z695,Z4602,Z695,Z695⟩,⟨(R (R Z1761 u66 66) u114 114),Z6726,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z7246 u89 89) u123 123),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3820,Z7735,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4118,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4867,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1992,Z6850,Z1992,Z1992⟩,⟨(R u122 Z3092 122),(R Z7397 u123 123),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z314,Z4288,Z314,Z314⟩,⟨Z1378,Z5315,Z1378,Z1378⟩,⟨Z2209,Z7011,Z2209,Z2209⟩,⟨Z3372,(R Z7545 u82 82),Z3372,Z3372⟩⟩,⟨⟨Z548,Z4474,Z548,Z548⟩,⟨(R u32 Z1573 32),Z5775,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2359 48),Z7154,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3616,(R (R Z7669 u21 21) u85 85),Z3616,Z3616⟩⟩,⟨⟨Z735,Z4652,Z735,Z735⟩,⟨Z1819,Z6751,Z1819,Z1819⟩,⟨Z2774,Z7268,Z2774,Z2774⟩,⟨Z3864,(R Z7780 u123 123),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z184,Z4162,Z184,Z184⟩,⟨(R Z1196 u85 85),Z4969,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u48 Z2038 48),Z6897,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3153 u121 121),(R (R Z7428 u21 21) u85 85),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z354,Z4332,Z354,Z354⟩,⟨(R u32 Z1426 32),Z5375,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2253 48),(R (R Z7056 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3424,(R (R Z7586 u89 89) u123 123),Z3424,Z3424⟩⟩,⟨⟨Z600,Z4518,Z600,Z600⟩,⟨(R u96 Z1605 96),(R (R Z6393 u82 82) u123 123),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2399,Z7182,Z2399,Z2399⟩,⟨Z3656,(R Z7691 u89 89),Z3656,Z3656⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4694,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1860,Z6771,Z1860,Z1860⟩,⟨Z2822,(R (R Z7309 u82 82) u89 89),Z2822,Z2822⟩,⟨Z3974,(R Z7838 u123 123),Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4206,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1232 96),Z5029,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2134 u121 121),(R Z6932 u82 82),(R Z2134 u121 121),(R Z2134 u121 121)⟩,⟨Z3234,(R Z7459 u123 123),Z3234,Z3234⟩⟩,⟨⟨(R u65 Z443 65),Z4378,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1472,Z5421,Z1472,Z1472⟩,⟨Z2292,(R (R Z7095 u21 21) u85 85),Z2292,Z2292⟩,⟨Z3456,(R (R (R Z7633 u21 21) u85 85) u89 89),Z3456,Z3456⟩⟩,⟨⟨(R Z640 u9 9),Z4564,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1652 96),(R (R Z6525 u89 89) u123 123),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2520 113),(R (R (R Z7227 u21 21) u85 85) u89 89),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3719,(R Z7711 u89 89),Z3719,Z3719⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z4737,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1920,(R Z6807 u89 89),Z1920,Z1920⟩,⟨(R Z2887 u104 104),(R (R Z7336 u21 21) u85 85),(R Z2887 u104 104),(R Z2887 u104 104)⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4084,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R Z1037 u82 82),Z4801,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1968,(R Z6831 u89 89),Z1968,Z1968⟩,⟨(R u57 Z3000 57),Z7365,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z287,Z4262,Z287,Z287⟩,⟨(R u122 Z1349 122),Z5168,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨Z2177,(R Z6982 u89 89),Z2177,Z2177⟩,⟨Z3323,(R (R Z7516 u82 82) u89 89),Z3323,Z3323⟩⟩,⟨⟨(R Z510 u66 66),Z4438,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u32 Z1535 32),Z5591,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2340,(R Z7124 u89 89),Z2340,Z2340⟩,⟨Z3536,(R (R Z7655 u21 21) u85 85),Z3536,Z3536⟩⟩,⟨⟨Z704,Z4614,Z704,Z704⟩,⟨Z1770,(R Z6734 u82 82),Z1770,Z1770⟩,⟨(R u113 Z2712 113),Z7250,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3828,(R Z7746 u123 123),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4128,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1148,Z4914,Z1148,Z1148⟩,⟨Z2002,Z6859,Z2002,Z2002⟩,⟨Z3105,(R Z7406 u82 82),Z3105,Z3105⟩⟩,⟨⟨Z322,Z4296,Z322,Z322⟩,⟨(R Z1407 u89 89),Z5326,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2219,Z7030,Z2219,Z2219⟩,⟨Z3384,(R (R Z7555 u82 82) u123 123),Z3384,Z3384⟩⟩,⟨⟨(R Z560 u67 67),Z4482,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1577 32),Z5833,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2363 48),(R Z7161 u123 123),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3620,(R (R Z7674 u21 21) u85 85),Z3620,Z3620⟩⟩,⟨⟨Z748,Z4662,Z748,Z748⟩,⟨Z1828,Z6755,Z1828,Z1828⟩,⟨(R Z2781 u114 114),(R Z7276 u123 123),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3874,(R Z7792 u123 123),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4170,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1201,Z4981,Z1201,Z1201⟩,⟨(R u48 Z2045 48),(R (R Z6905 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3181 u58 58),(R (R Z7433 u21 21) u85 85),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z379,Z4342,Z379,Z379⟩,⟨(R u96 Z1440 96),Z5381,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2260 48),Z7061,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3432,Z7598,Z3432,Z3432⟩⟩,⟨⟨Z611,Z4530,Z611,Z611⟩,⟨Z1624,(R (R (R Z6450 u21 21) u85 85) u89 89),Z1624,Z1624⟩,⟨(R u48 Z2405 48),(R (R Z7190 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3665,(R Z7696 u89 89),Z3665,Z3665⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4708,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1867 u104 104),(R Z6777 u123 123),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2835 u115 115),(R (R Z7318 u82 82) u123 123),(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3986⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4216,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1241 96),Z5040,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2141,Z6941,Z2141,Z2141⟩,⟨(R (R Z3258 u111 111) u123 123),(R (R Z7490 u82 82) u89 89),(R (R Z3258 u111 111) u123 123),(R (R Z3258 u111 111) u123 123)⟩⟩,⟨⟨Z459,Z4388,Z459,Z459⟩,⟨Z1502,Z5445,Z1502,Z1502⟩,⟨Z2310,(R (R (R Z7107 u21 21) u85 85) u89 89),Z2310,Z2310⟩,⟨Z3465,(R (R (R Z7637 u21 21) u85 85) u89 89),Z3465,Z3465⟩⟩,⟨⟨Z654,Z4572,Z654,Z654⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6693 u123 123),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2646,(R (R Z7231 u21 21) u85 85),Z2646,Z2646⟩,⟨Z3758,(R (R Z7716 u89 89) u123 123),Z3758,Z3758⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4742,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1925,Z6812,Z1925,Z1925⟩,⟨(R u57 (R u49 Z2904 49) 57),(R (R (R Z7341 u21 21) u85 85) u123 123),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4094,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1095,Z4819,Z1095,Z1095⟩,⟨(R Z1974 u104 104),(R Z6835 u89 89),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3006,(R Z7375 u123 123),Z3006,Z3006⟩⟩,⟨⟨(R Z294 u66 66),Z4270,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1362,Z5188,Z1362,Z1362⟩,⟨(R u122 Z2181 122),(R (R Z6990 u89 89) u123 123),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨Z3328,(R Z7525 u82 82),Z3328,Z3328⟩⟩,⟨⟨Z522,Z4448,Z522,Z522⟩,⟨(R u96 Z1549 96),Z5757,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2344 u111 111),Z7130,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3566,(R (R Z7660 u21 21) u85 85),Z3566,Z3566⟩⟩,⟨⟨Z716,Z4628,Z716,Z716⟩,⟨(R (R Z1789 u33 33) u51 51),Z6739,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u113 Z2724 113),Z7256,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3841,Z7753,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4142,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1172 u21 21),Z4942,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2022,(R Z6867 u123 123),Z2022,Z2022⟩,⟨(R u57 Z3112 57),Z7416,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z335,Z4310,Z335,Z335⟩,⟨(R (R Z1412 u89 89) u123 123),Z5343,(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,⟨(R (R Z2238 u111 111) u123 123),Z7043,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨Z3393,(R (R Z7568 u21 21) u85 85),Z3393,Z3393⟩⟩,⟨⟨Z567,Z4494,Z567,Z567⟩,⟨(R u32 Z1581 32),Z5977,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2377 112),(R Z7172 u123 123),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3641,(R (R (R Z7680 u21 21) u85 85) u123 123),Z3641,Z3641⟩⟩,⟨⟨Z764,Z4674,Z764,Z764⟩,⟨Z1846,Z6760,Z1846,Z1846⟩,⟨Z2787,(R Z7288 u123 123),Z2787,Z2787⟩,⟨Z3878,(R Z7801 u123 123),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4178,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1210 32),Z5001,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2083,Z6910,Z2083,Z2083⟩,⟨(R u122 Z3190 122),(R Z7443 u89 89),(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩,⟨⟨Z391,Z4350,Z391,Z391⟩,⟨(R u96 Z1450 96),Z5395,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2274 112),(R (R Z7070 u21 21) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3437,Z7611,Z3437,Z3437⟩⟩,⟨⟨Z617,Z4542,Z617,Z617⟩,⟨(R u32 Z1642 32),(R (R Z6465 u21 21) u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2409 48),(R Z7205 u82 82),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3674,(R Z7700 u89 89),Z3674,Z3674⟩⟩,⟨⟨Z894,Z4718,Z894,Z894⟩,⟨Z1873,(R Z6793 u82 82),Z1873,Z1873⟩,⟨Z2841,Z7323,Z2841,Z2841⟩,Z3998⟩⟩,⟨⟨⟨Z257,Z4226,Z257,Z257⟩,⟨(R u96 Z1247 96),Z5078,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2159 u58 58),(R Z6954 u82 82),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z475,Z4402,Z475,Z475⟩,⟨(R (R Z1517 u85 85) u89 89),Z5511,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2315,(R (R Z7111 u21 21) u85 85),Z2315,Z2315⟩,⟨Z3491,(R (R (R Z7642 u21 21) u85 85) u89 89),Z3491,Z3491⟩⟩,⟨⟨Z666,Z4584,Z666,Z666⟩,⟨Z1712,Z6716,Z1712,Z1712⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R (R Z7236 u21 21) u85 85) u123 123),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3762,(R Z7722 u89 89),Z3762,Z3762⟩⟩,⟨⟨Z991,Z4749,Z991,Z991⟩,⟨Z1932,(R (R (R Z6818 u21 21) u85 85) u89 89),Z1932,Z1932⟩,⟨(R u57 (R u49 Z2911 49) 57),(R Z7345 u89 89),(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4066,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z999,Z4789,Z999,Z999⟩,⟨Z1955,(R (R Z6823 u21 21) u85 85),Z1955,Z1955⟩,⟨(R u122 Z2988 122),(R (R Z7351 u89 89) u123 123),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z265,Z4236,Z265,Z265⟩,⟨(R (R Z1275 u9 9) u17 17),Z5149,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2167,(R (R Z6973 u21 21) u85 85),Z2167,Z2167⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7507 u21 21) u82 82) u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z497,Z4422,Z497,Z497⟩,⟨(R u32 Z1522 32),Z5543,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2327,(R (R Z7117 u21 21) u85 85),Z2327,Z2327⟩,⟨Z3500,(R (R Z7647 u21 21) u85 85),Z3500,Z3500⟩⟩,⟨⟨Z692,Z4596,Z692,Z692⟩,⟨(R (R Z1736 u33 33) u50 50),Z6722,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z2673,(R Z7241 u89 89),Z2673,Z2673⟩,⟨Z3799,(R (R Z7732 u89 89) u123 123),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4110,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1119 u21 21),Z4861,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1988,Z6843,Z1988,Z1988⟩,⟨(R Z3075 u58 58),Z7388,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z308,Z4280,Z308,Z308⟩,⟨Z1375,Z5270,Z1375,Z1375⟩,⟨Z2203,Z7000,Z2203,Z2203⟩,⟨Z3351,(R (R Z7537 u82 82) u123 123),Z3351,Z3351⟩⟩,⟨⟨(R Z538 u9 9),Z4462,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1560 96),Z5770,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2350 48),Z7146,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3613,(R (R Z7666 u21 21) u85 85),Z3613,Z3613⟩⟩,⟨⟨Z721,Z4644,Z721,Z721⟩,⟨(R (R Z1815 u67 67) u115 115),Z6747,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z2754,Z7265,Z2754,Z2754⟩,⟨Z3861,(R Z7774 u123 123),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z161,Z4156,Z161,Z161⟩,⟨Z1193,Z4954,Z1193,Z1193⟩,⟨(R Z2029 u111 111),(R Z6887 u82 82),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3141,(R (R Z7425 u21 21) u85 85),Z3141,Z3141⟩⟩,⟨⟨(R Z349 u67 67),Z4324,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1420 32),Z5356,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2247 48),Z7049,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3412,(R Z7582 u89 89),Z3412,Z3412⟩⟩,⟨⟨Z593,Z4510,Z593,Z593⟩,⟨(R u96 Z1602 96),(R Z6225 u123 123),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2388 112),Z7179,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3649,(R Z7688 u89 89),Z3649,Z3649⟩⟩,⟨⟨(R Z774 u111 111),Z4688,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1854,(R Z6768 u89 89),Z1854,Z1854⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7305 u123 123),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3883,(R Z7825 u123 123),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4194,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1219 32),Z5017,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2130 u121 121),Z6923,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3208,Z7453,Z3208,Z3208⟩⟩,⟨⟨(R u65 Z434 65),Z4366,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 Z1458 96),Z5406,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2285 112),(R Z7089 u82 82),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3452,(R Z7625 u123 123),Z3452,Z3452⟩⟩,⟨⟨Z628,Z4556,Z628,Z628⟩,⟨(R u96 Z1648 96),(R (R (R Z6487 u21 21) u85 85) u123 123),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 (R (R Z2487 u104 104) u111 111) 112),Z7221,(R u112 (R (R Z2487 u104 104) u111 111) 112),(R u112 (R (R Z2487 u104 104) u111 111) 112)⟩,⟨Z3708,(R Z7707 u89 89),Z3708,Z3708⟩⟩,⟨⟨Z944,Z4733,Z944,Z944⟩,⟨Z1899,(R Z6800 u82 82),Z1899,Z1899⟩,⟨Z2867,(R (R Z7333 u21 21) u85 85),Z2867,Z2867⟩,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4078,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1034,Z4793,Z1034,Z1034⟩,⟨Z1959,(R (R Z6828 u21 21) u85 85),Z1959,Z1959⟩,⟨(R u122 (R Z2995 u121 121) 122),Z7362,(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z275,Z4250,Z275,Z275⟩,⟨Z1321,Z5155,Z1321,Z1321⟩,⟨Z2171,(R (R Z6978 u21 21) u85 85),Z2171,Z2171⟩,⟨Z3319,(R (R Z7512 u82 82) u89 89),Z3319,Z3319⟩⟩,⟨⟨(R Z506 u66 66),Z4432,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u32 Z1532 32),Z5582,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2331,(R Z7121 u89 89),Z2331,Z2331⟩,⟨Z3506,(R (R Z7652 u21 21) u85 85),Z3506,Z3506⟩⟩,⟨⟨Z697,Z4604,Z697,Z697⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z6729 u123 123),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z7247 u89 89),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3821,(R Z7739 u123 123),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4122,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1143 u82 82) u85 85),Z4885,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1993,(R Z6854 u123 123),Z1993,Z1993⟩,⟨(R u122 Z3093 122),(R (R (R Z7399 u21 21) u82 82) u85 85),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z315,Z4290,Z315,Z315⟩,⟨Z1380,Z5317,Z1380,Z1380⟩,⟨Z2211,Z7017,Z2211,Z2211⟩,⟨Z3375,(R (R Z7550 u82 82) u123 123),Z3375,Z3375⟩⟩,⟨⟨Z550,Z4476,Z550,Z550⟩,⟨(R u32 Z1574 32),Z5784,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2360 48),(R Z7156 u123 123),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3617,(R (R (R Z7671 u21 21) u85 85) u123 123),Z3617,Z3617⟩⟩,⟨⟨Z738,Z4654,Z738,Z738⟩,⟨Z1820,(R (R Z6752 u21 21) u85 85),Z1820,Z1820⟩,⟨Z2775,(R Z7270 u123 123),Z2775,Z2775⟩,⟨Z3866,Z7781,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z185,Z4164,Z185,Z185⟩,⟨(R Z1197 u85 85),Z4970,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u48 Z2039 48),Z6902,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3156 u121 121),(R (R Z7429 u21 21) u85 85),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z375,Z4334,Z375,Z375⟩,⟨(R u32 Z1430 32),Z5376,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2254 48),(R Z7057 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3427,(R Z7587 u89 89),Z3427,Z3427⟩⟩,⟨⟨Z601,Z4520,Z601,Z601⟩,⟨(R u96 Z1606 96),(R Z6405 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2402 48),Z7184,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3660,(R Z7692 u89 89),Z3660,Z3660⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4698,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1864,Z6772,Z1864,Z1864⟩,⟨Z2823,(R Z7311 u82 82),Z2823,Z2823⟩,⟨Z3976,(R Z7844 u123 123),Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4210,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1235 96),Z5032,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2135 u121 121),(R (R Z6934 u21 21) u85 85),(R Z2135 u121 121),(R Z2135 u121 121)⟩,⟨Z3235,Z7460,Z3235,Z3235⟩⟩,⟨⟨(R u65 Z447 65),Z4382,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1485,Z5422,Z1485,Z1485⟩,⟨Z2295,(R Z7096 u89 89),Z2295,Z2295⟩,⟨Z3460,(R (R (R Z7634 u21 21) u85 85) u89 89),Z3460,Z3460⟩⟩,⟨⟨(R Z643 u9 9),Z4566,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1654 96),Z6543,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),(R (R Z7228 u21 21) u85 85),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u121 121)⟩,⟨Z3733,(R Z7712 u89 89),Z3733,Z3733⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z4738,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1922,Z6808,Z1922,Z1922⟩,⟨(R Z2890 u104 104),(R (R Z7337 u21 21) u85 85),(R Z2890 u104 104),(R Z2890 u104 104)⟩,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4086,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1038 u82 82),Z4803,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1970,(R Z6832 u89 89),Z1970,Z1970⟩,⟨(R u57 Z3002 57),(R Z7368 u123 123),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z288,Z4264,Z288,Z288⟩,⟨(R u122 Z1352 122),Z5174,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u122 Z2178 122),(R Z6984 u89 89),(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨Z3325,(R (R Z7517 u82 82) u89 89),Z3325,Z3325⟩⟩,⟨⟨Z512,Z4442,Z512,Z512⟩,⟨(R u96 Z1546 96),Z5665,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2341,(R (R Z7126 u89 89) u123 123),Z2341,Z2341⟩,⟨Z3540,(R (R Z7656 u21 21) u85 85),Z3540,Z3540⟩⟩,⟨⟨Z705,Z4616,Z705,Z705⟩,⟨(R (R Z1786 u33 33) u51 51),Z6735,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2713 113),Z7251,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3829,Z7747,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4130,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1165,Z4937,Z1165,Z1165⟩,⟨Z2015,(R Z6861 u123 123),Z2015,Z2015⟩,⟨(R u57 Z3106 57),(R Z7410 u82 82),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z323,Z4298,Z323,Z323⟩,⟨(R (R Z1408 u89 89) u123 123),Z5333,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨Z2224,Z7037,Z2224,Z2224⟩,⟨Z3385,(R (R Z7559 u82 82) u123 123),Z3385,Z3385⟩⟩,⟨⟨(R Z562 u67 67),Z4484,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1578 32),Z5839,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2364 48),Z7163,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3632,(R (R (R Z7676 u21 21) u85 85) u123 123),Z3632,Z3632⟩⟩,⟨⟨Z749,Z4666,Z749,Z749⟩,⟨Z1834,Z6756,Z1834,Z1834⟩,⟨(R Z2782 u114 114),Z7279,(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3875,(R Z7796 u123 123),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4172,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1203 32),Z4992,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2047 48),(R Z6906 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3182,(R Z7435 u89 89),Z3182,Z3182⟩⟩,⟨⟨Z380,Z4344,Z380,Z380⟩,⟨(R u96 Z1444 96),Z5384,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2261 48),Z7064,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3433,Z7599,Z3433,Z3433⟩⟩,⟨⟨Z612,Z4534,Z612,Z612⟩,⟨(R u32 Z1636 32),(R (R (R Z6451 u21 21) u85 85) u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2406 48),(R Z7191 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3668,(R Z7697 u89 89),Z3668,Z3668⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4710,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1869 u104 104),(R (R Z6781 u21 21) u85 85),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2836 u115 115),(R (R Z7320 u21 21) u85 85),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3988⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4218,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1242 96),Z5043,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2145,Z6945,Z2145,Z2145⟩,⟨(R (R Z3260 u111 111) u123 123),(R Z7491 u82 82),(R (R Z3260 u111 111) u123 123),(R (R Z3260 u111 111) u123 123)⟩⟩,⟨⟨Z470,Z4390,Z470,Z470⟩,⟨Z1508,Z5447,Z1508,Z1508⟩,⟨Z2312,(R (R Z7108 u21 21) u85 85),Z2312,Z2312⟩,⟨Z3467,(R (R (R Z7638 u21 21) u85 85) u89 89),Z3467,Z3467⟩⟩,⟨⟨Z657,Z4574,Z657,Z657⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6713,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2647,(R (R Z7232 u21 21) u85 85),Z2647,Z2647⟩,⟨Z3759,(R Z7717 u89 89),Z3759,Z3759⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4743,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1929,Z6814,Z1929,Z1929⟩,⟨(R u57 (R u49 Z2907 49) 57),(R (R Z7342 u21 21) u85 85),(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4096,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1107,Z4826,Z1107,Z1107⟩,⟨(R Z1976 u104 104),(R (R Z6837 u89 89) u123 123),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3009,Z7377,Z3009,Z3009⟩⟩,⟨⟨(R Z295 u66 66),Z4272,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1368,Z5225,Z1368,Z1368⟩,⟨(R u122 Z2182 122),(R Z6991 u89 89),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨Z3333,(R Z7526 u82 82),Z3333,Z3333⟩⟩,⟨⟨Z531,Z4450,Z531,Z531⟩,⟨(R u96 Z1556 96),Z5759,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2345 u111 111),Z7133,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3572,(R (R Z7661 u21 21) u85 85),Z3572,Z3572⟩⟩,⟨⟨Z717,Z4630,Z717,Z717⟩,⟨(R (R Z1791 u33 33) u51 51),Z6740,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨Z2734,Z7257,Z2734,Z2734⟩,⟨Z3854,(R Z7761 u123 123),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z141,Z4146,Z141,Z141⟩,⟨Z1173,Z4943,Z1173,Z1173⟩,⟨(R (R Z2024 u104 104) u111 111),Z6869,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z3115,(R Z7421 u123 123),Z3115,Z3115⟩⟩,⟨⟨Z336,Z4314,Z336,Z336⟩,⟨Z1413,Z5345,Z1413,Z1413⟩,⟨(R (R Z2240 u111 111) u123 123),Z7044,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨Z3394,(R (R Z7573 u21 21) u85 85),Z3394,Z3394⟩⟩,⟨⟨Z587,Z4498,Z587,Z587⟩,⟨(R u32 Z1582 32),Z6005,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2378 112),Z7175,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3642,(R (R Z7681 u21 21) u85 85),Z3642,Z3642⟩⟩,⟨⟨Z767,Z4676,Z767,Z767⟩,⟨Z1847,(R Z6762 u123 123),Z1847,Z1847⟩,⟨Z2795,(R Z7292 u123 123),Z2795,Z2795⟩,⟨Z3879,(R Z7806 u123 123),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z194,Z4182,Z194,Z194⟩,⟨(R u32 Z1212 32),Z5012,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2084,Z6912,Z2084,Z2084⟩,⟨(R u122 Z3191 122),Z7445,(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨(R Z401 u104 104),Z4352,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u96 Z1451 96),Z5397,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2275 112),Z7075,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3439,(R Z7616 u123 123),Z3439,Z3439⟩⟩,⟨⟨Z618,Z4546,Z618,Z618⟩,⟨(R u96 Z1643 96),(R (R Z6467 u21 21) u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2410 48),(R Z7209 u82 82),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3683,(R Z7701 u89 89),Z3683,Z3683⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4722,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R Z1893 u33 33),(R (R (R Z6794 u21 21) u82 82) u85 85),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2862,Z7325,Z2862,Z2862⟩,Z4002⟩⟩,⟨⟨⟨Z258,Z4228,Z258,Z258⟩,⟨Z1250,Z5080,Z1250,Z1250⟩,⟨(R Z2162 u58 58),(R Z6960 u89 89),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7502 u21 21) u82 82) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z477,Z4406,Z477,Z477⟩,⟨(R (R Z1518 u85 85) u89 89),Z5512,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2316,(R (R Z7112 u21 21) u85 85),Z2316,Z2316⟩,⟨Z3493,(R (R Z7643 u21 21) u85 85),Z3493,Z3493⟩⟩,⟨⟨Z669,Z4586,Z669,Z669⟩,⟨Z1723,(R Z6717 u82 82),Z1723,Z1723⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7237 u21 21) u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3763,(R Z7723 u89 89),Z3763,Z3763⟩⟩,⟨⟨Z992,Z4752,Z992,Z992⟩,⟨Z1934,(R (R Z6819 u21 21) u85 85),Z1934,Z1934⟩,⟨(R u57 (R u49 Z2913 49) 57),(R Z7346 u89 89),(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z4070,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1005,Z4790,Z1005,Z1005⟩,⟨Z1956,(R (R Z6824 u21 21) u85 85),Z1956,Z1956⟩,⟨(R u122 Z2991 122),Z7353,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z267,Z4242,Z267,Z267⟩,⟨Z1307,Z5150,Z1307,Z1307⟩,⟨(R u122 Z2168 122),(R (R Z6974 u21 21) u85 85),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7508 u21 21) u82 82) u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z498,Z4424,Z498,Z498⟩,⟨(R u32 Z1523 32),Z5544,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2328,(R Z7118 u89 89),Z2328,Z2328⟩,⟨Z3501,(R (R Z7648 u21 21) u85 85),Z3501,Z3501⟩⟩,⟨⟨Z693,Z4598,Z693,Z693⟩,⟨(R (R Z1737 u33 33) u50 50),Z6724,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨Z2674,(R Z7242 u89 89),Z2674,Z2674⟩,⟨Z3813,Z7733,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4114,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1137,Z4862,Z1137,Z1137⟩,⟨Z1989,Z6848,Z1989,Z1989⟩,⟨Z3077,(R Z7390 u123 123),Z3077,Z3077⟩⟩,⟨⟨Z309,Z4282,Z309,Z309⟩,⟨Z1376,Z5271,Z1376,Z1376⟩,⟨Z2204,(R Z7007 u123 123),Z2204,Z2204⟩,⟨Z3352,(R Z7539 u82 82),Z3352,Z3352⟩⟩,⟨⟨Z544,Z4466,Z544,Z544⟩,⟨(R u96 Z1561 96),Z5772,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2351 48),(R Z7150 u123 123),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3614,(R (R Z7667 u21 21) u85 85),Z3614,Z3614⟩⟩,⟨⟨Z723,Z4646,Z723,Z723⟩,⟨(R (R Z1817 u67 67) u115 115),Z6748,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7266,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3862,Z7775,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z164,Z4158,Z164,Z164⟩,⟨Z1194,Z4956,Z1194,Z1194⟩,⟨(R u48 Z2032 48),(R Z6890 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3147,(R (R Z7426 u21 21) u85 85),Z3147,Z3147⟩⟩,⟨⟨(R Z352 u67 67),Z4326,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1424 32),Z5373,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2248 48),(R Z7051 u123 123),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3417,(R Z7583 u89 89),Z3417,Z3417⟩⟩,⟨⟨Z594,Z4514,Z594,Z594⟩,⟨(R u96 Z1603 96),(R (R Z6247 u21 21) u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2389 112),Z7180,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3651,(R Z7689 u89 89),Z3651,Z3651⟩⟩,⟨⟨(R Z775 u111 111),Z4690,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1858,Z6769,Z1858,Z1858⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7307 u82 82),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3884,(R Z7828 u123 123),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4198,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1221 32),Z5019,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2131,Z6925,Z2131,Z2131⟩,⟨Z3211,Z7454,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z437 65),Z4370,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1463,Z5407,Z1463,Z1463⟩,⟨(R u112 Z2286 112),(R Z7091 u82 82),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3454,(R Z7628 u123 123),Z3454,Z3454⟩⟩,⟨⟨Z632,Z4558,Z632,Z632⟩,⟨(R u96 Z1649 96),(R (R (R Z6488 u21 21) u85 85) u123 123),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2516 113),Z7223,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3710,(R Z7708 u89 89),Z3710,Z3710⟩⟩,⟨⟨Z953,Z4735,Z953,Z953⟩,⟨Z1912,(R Z6802 u82 82),Z1912,Z1912⟩,⟨Z2870,(R (R Z7334 u21 21) u85 85),Z2870,Z2870⟩,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4080,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1035,Z4797,Z1035,Z1035⟩,⟨Z1960,(R Z6829 u89 89),Z1960,Z1960⟩,⟨(R u122 (R (R Z2996 u114 114) u121 121) 122),Z7363,(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩⟩,⟨⟨Z277,Z4254,Z277,Z277⟩,⟨(R Z1330 u58 58),Z5158,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u122 Z2172 122),(R (R (R Z6980 u21 21) u85 85) u123 123),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨Z3320,(R (R Z7513 u82 82) u89 89),Z3320,Z3320⟩⟩,⟨⟨(R Z507 u66 66),Z4434,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u32 Z1533 32),Z5588,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2338,(R Z7122 u89 89),Z2338,Z2338⟩,⟨Z3515,(R (R Z7653 u21 21) u85 85),Z3515,Z3515⟩⟩,⟨⟨Z702,Z4606,Z702,Z702⟩,⟨(R (R Z1763 u66 66) u114 114),Z6731,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R (R Z2678 u114 114) u115 115),Z7248,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3823,Z7741,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4124,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1144 u82 82) u85 85),Z4899,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1996,Z6856,Z1996,Z1996⟩,⟨(R u122 Z3094 122),(R Z7403 u82 82),(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z316,Z4292,Z316,Z316⟩,⟨Z1383,Z5320,Z1383,Z1383⟩,⟨Z2212,(R Z7020 u123 123),Z2212,Z2212⟩,⟨Z3378,(R Z7551 u82 82),Z3378,Z3378⟩⟩,⟨⟨Z557,Z4478,Z557,Z557⟩,⟨(R u32 Z1575 32),Z5800,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2361 48),Z7157,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3618,(R (R Z7672 u21 21) u85 85),Z3618,Z3618⟩⟩,⟨⟨Z745,Z4656,Z745,Z745⟩,⟨Z1821,(R Z6753 u89 89),Z1821,Z1821⟩,⟨Z2776,Z7272,Z2776,Z2776⟩,⟨Z3868,(R Z7785 u123 123),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z186,Z4166,Z186,Z186⟩,⟨(R Z1198 u85 85),Z4972,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2041 48),(R Z6903 u82 82),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3157 u121 121),(R (R Z7430 u21 21) u85 85),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z377,Z4336,Z377,Z377⟩,⟨(R u32 Z1431 32),Z5378,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2255 48),Z7059,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3428,Z7591,Z3428,Z3428⟩⟩,⟨⟨Z605,Z4522,Z605,Z605⟩,⟨(R u96 Z1607 96),Z6425,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2403 48),(R Z7186 u123 123),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3661,(R Z7693 u89 89),Z3661,Z3661⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4702,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1865 u104 104),Z6773,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2833,(R Z7313 u82 82),Z2833,Z2833⟩,⟨Z3978,(R Z7851 u123 123),Z3978,Z3978⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4212,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1236 96),Z5036,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2136,Z6938,Z2136,Z2136⟩,⟨Z3236,Z7473,Z3236,Z3236⟩⟩,⟨⟨(R u65 Z450 65),Z4384,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1489,Z5424,Z1489,Z1489⟩,⟨Z2304,Z7101,Z2304,Z2304⟩,⟨Z3463,(R (R (R Z7635 u21 21) u85 85) u89 89),Z3463,Z3463⟩⟩,⟨⟨Z647,Z4568,Z647,Z647⟩,⟨(R u96 Z1656 96),(R Z6593 u123 123),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2628,(R (R Z7229 u21 21) u85 85),Z2628,Z2628⟩,⟨Z3735,(R Z7713 u89 89),Z3735,Z3735⟩⟩,⟨⟨Z967,Z4739,Z967,Z967⟩,⟨Z1923,Z6809,Z1923,Z1923⟩,⟨(R Z2891 u104 104),(R (R Z7338 u21 21) u85 85),(R Z2891 u104 104),(R Z2891 u104 104)⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4088,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1039 u82 82),Z4816,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R Z1971 u104 104),(R Z6833 u89 89),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z3003 57),Z7370,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z289,Z4266,Z289,Z289⟩,⟨(R (R Z1354 u82 82) u89 89),Z5176,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u122 Z2179 122),(R Z6985 u89 89),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3326,(R (R Z7518 u82 82) u89 89),Z3326,Z3326⟩⟩,⟨⟨Z518,Z4444,Z518,Z518⟩,⟨(R u96 Z1547 96),Z5666,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2342 u111 111),(R Z7127 u89 89),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3560,(R (R (R Z7658 u21 21) u85 85) u123 123),Z3560,Z3560⟩⟩,⟨⟨Z714,Z4618,Z714,Z714⟩,⟨(R Z1787 u33 33),(R (R Z6736 u21 21) u85 85),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2718 113),Z7253,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3830,Z7750,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4134,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1166,Z4939,Z1166,Z1166⟩,⟨Z2016,Z6863,Z2016,Z2016⟩,⟨Z3108,(R Z7412 u89 89),Z3108,Z3108⟩⟩,⟨⟨Z326,Z4302,Z326,Z326⟩,⟨(R (R Z1409 u89 89) u123 123),Z5340,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨Z2230,(R (R Z7041 u21 21) u85 85),Z2230,Z2230⟩,⟨Z3388,(R (R Z7562 u82 82) u123 123),Z3388,Z3388⟩⟩,⟨⟨(R Z564 u67 67),Z4486,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1579 32),Z5848,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2375 112),(R Z7168 u123 123),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3635,(R (R Z7677 u21 21) u85 85),Z3635,Z3635⟩⟩,⟨⟨Z761,Z4668,Z761,Z761⟩,⟨Z1840,Z6757,Z1840,Z1840⟩,⟨(R Z2783 u114 114),(R Z7281 u123 123),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3876,Z7797,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4174,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1206 32),Z4993,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2048 48),Z6907,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3184 u58 58),(R Z7437 u89 89),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z382,Z4346,Z382,Z382⟩,⟨(R u96 Z1445 96),Z5389,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2269 112),(R Z7066 u123 123),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3434,(R Z7603 u123 123),Z3434,Z3434⟩⟩,⟨⟨Z614,Z4536,Z614,Z614⟩,⟨(R u32 Z1638 32),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2407 48),(R Z7202 u82 82),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3670,(R Z7698 u89 89),Z3670,Z3670⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4714,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1870 u104 104),Z6784,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2839 u115 115),(R Z7321 u89 89),(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3990⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4220,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u96 Z1244 96),Z5052,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2157 u58 58),(R (R (R Z6947 u21 21) u82 82) u85 85),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R Z3261 u111 111),(R Z7497 u82 82),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z471,Z4394,Z471,Z471⟩,⟨(R (R Z1513 u85 85) u89 89),Z5455,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2313,(R (R Z7109 u21 21) u85 85),Z2313,Z2313⟩,⟨Z3488,(R (R (R Z7639 u21 21) u85 85) u89 89),Z3488,Z3488⟩⟩,⟨⟨Z660,Z4578,Z660,Z660⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6714,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2648,(R (R Z7233 u21 21) u85 85),Z2648,Z2648⟩,⟨Z3760,(R Z7719 u89 89),Z3760,Z3760⟩⟩,⟨⟨Z989,Z4744,Z989,Z989⟩,⟨Z1930,(R Z6816 u123 123),Z1930,Z1930⟩,⟨(R u57 (R u49 Z2908 49) 57),(R Z7343 u89 89),(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4098,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,Z4828,Z1108,Z1108⟩,⟨Z1977,(R Z6838 u89 89),Z1977,Z1977⟩,⟨(R u57 Z3012 57),(R Z7381 u123 123),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z296 u66 66),Z4274,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1371,Z5228,Z1371,Z1371⟩,⟨Z2184,Z6994,Z2184,Z2184⟩,⟨Z3335,(R (R Z7529 u82 82) u123 123),Z3335,Z3335⟩⟩,⟨⟨(R Z533 u9 9),Z4452,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1557 96),Z5761,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2347 u111 111),(R Z7135 u123 123),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3575,(R (R Z7662 u21 21) u85 85),Z3575,Z3575⟩⟩,⟨⟨Z718,Z4634,Z718,Z718⟩,⟨Z1796,Z6741,Z1796,Z1796⟩,⟨Z2748,Z7258,Z2748,Z2748⟩,⟨Z3858,(R Z7764 u123 123),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z158,Z4150,Z158,Z158⟩,⟨Z1184,Z4945,Z1184,Z1184⟩,⟨(R (R Z2025 u104 104) u111 111),Z6870,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z3121,Z7422,Z3121,Z3121⟩⟩,⟨⟨Z346,Z4316,Z346,Z346⟩,⟨(R u32 Z1414 32),Z5346,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R Z2241 u111 111) u123 123),Z7045,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3395,(R (R (R Z7576 u21 21) u85 85) u123 123),Z3395,Z3395⟩⟩,⟨⟨Z588,Z4502,Z588,Z588⟩,⟨(R u96 Z1599 96),(R Z6023 u123 123),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2385 112),(R (R Z7176 u21 21) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3644,(R (R (R Z7683 u21 21) u85 85) u123 123),Z3644,Z3644⟩⟩,⟨⟨Z771,Z4678,Z771,Z771⟩,⟨Z1848,(R Z6765 u82 82),Z1848,Z1848⟩,⟨Z2796,Z7294,Z2796,Z2796⟩,⟨Z3880,(R Z7813 u123 123),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4184,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1215 32),Z5013,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u57 Z2089 57),(R Z6915 u123 123),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u122 Z3201 122),Z7446,(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩,⟨⟨(R Z403 u104 104),Z4354,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u96 Z1452 96),Z5401,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2279 112),(R Z7082 u82 82),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3445,Z7617,Z3445,Z3445⟩⟩,⟨⟨Z621,Z4548,Z621,Z621⟩,⟨(R u96 Z1644 96),(R (R Z6479 u21 21) u85 85),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2411 48),(R Z7211 u82 82),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3684,(R (R Z7703 u89 89) u123 123),Z3684,Z3684⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4726,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R Z6795 u82 82) u89 89),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2864,Z7326,Z2864,Z2864⟩,Z4006⟩⟩,⟨⟨⟨Z261,Z4230,Z261,Z261⟩,⟨Z1255,Z5081,Z1255,Z1255⟩,⟨Z2164,Z6966,Z2164,Z2164⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7503 u21 21) u82 82) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z478,Z4410,Z478,Z478⟩,⟨Z1519,Z5514,Z1519,Z1519⟩,⟨Z2318,(R (R Z7113 u21 21) u85 85),Z2318,Z2318⟩,⟨Z3495,(R (R Z7644 u21 21) u85 85),Z3495,Z3495⟩⟩,⟨⟨Z670,Z4588,Z670,Z670⟩,⟨Z1725,Z6718,Z1725,Z1725⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7238 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3764,(R (R Z7725 u89 89) u123 123),Z3764,Z3764⟩⟩,⟨⟨Z993,Z4758,Z993,Z993⟩,⟨Z1937,(R (R Z6820 u21 21) u85 85),Z1937,Z1937⟩,⟨(R (R u57 Z2916 57) u58 58),(R Z7347 u89 89),(R (R u57 Z2916 57) u58 58),(R (R u57 Z2916 57) u58 58)⟩,Z4060⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31787 ok31787)
