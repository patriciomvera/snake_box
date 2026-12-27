import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s29081 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342675) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 8043483061248158040088) (lf 1368103) (lf 1368103)) (node (lf 43435608825863) (lf 9150566947541339553850) (lf 43435608825863) (lf 43435608825863)) (node (lf 62129453998121) (lf 6272631652368769122316) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 42334217707533) (lf 810737552788455440) (lf 42334217707533) (lf 42334217707533)) (node (lf 95119232770189) (lf 9371702679952213475356) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465169) (lf 639588115115261964) (lf 5436465169) (lf 5436465169)) (node (lf 9372063017957968363702) (lf 78072305303566) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 82209907429036952849072136) (lf 981877088682983464) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 29140480991253) (lf 8043699237328807100446) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804653068487) (lf 1125991174495322145) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227907) (lf 9076689887159191650340) (lf 3227907) (lf 3227907))) (node (node (lf 12416393365) (lf 1117009266760155220) (lf 12416393365) (lf 12416393365)) (node (lf 4094009373) (lf 9371873826633658515502) (lf 4094009373) (lf 4094009373)) (node (lf 6376054863) (lf 9076437670186895654920) (lf 6376054863) (lf 6376054863)) (lf 3309863))) (node (node (node (lf 1006706695) (lf 3473761) (lf 1006706695) (lf 1006706695)) (node (lf 22542605918217) (lf 7895963151853741735960) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874311) (lf 9372026963314640552008) (lf 57729796874311) (lf 57729796874311)) (node (lf 16174932143) (lf 765688909446594572) (lf 16174932143) (lf 16174932143))) (node (node (lf 112710479126669) (lf 774708756306296856) (lf 112710479126669) (lf 112710479126669)) (node (lf 25841409253391) (lf 7379535384781250838556) (lf 25841409253391) (lf 25841409253391)) (node (lf 16174948497) (lf 765700456868823054) (lf 16174948497) (lf 16174948497)) (node (lf 69827377979483) (lf 6272640663966070390804) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 46731190542357) (lf 1144009973803499566) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639143) (lf 9372080983420424912926) (lf 12416639143) (lf 12416639143)) (node (lf 16711885015) (lf 1107978977626996778) (lf 16711885015) (lf 16711885015)) (node (lf 3260681) (lf 91266444836902) (lf 3260681) (lf 3260681))) (node (node (lf 1286173) (lf 6641512492847125954576) (lf 1286173) (lf 1286173)) (node (lf 8523341883) (lf 7600878312461798129716) (lf 8523341883) (lf 8523341883)) (node (lf 9371950412022486253726) (lf 738665112659066888) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3457327))) (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (node (lf 97318121808009) (lf 9298059816646293913624) (lf 97318121808009) (lf 97318121808009)) (node (lf 22146564172) (lf 9372081013107238862932) (lf 22146564172) (lf 22146564172)) (node (lf 2056435) (lf 1125976880844701708) (lf 2056435) (lf 2056435))) (node (node (lf 43433863536647) (lf 783715955829489692) (lf 43433863536647) (lf 43433863536647)) (node (lf 12819226791) (lf 9298122869240100470812) (lf 12819226791) (lf 12819226791)) (node (lf 51132995624981) (lf 81370840047636) (lf 51132995624981) (lf 51132995624981)) (node (lf 2072701) (lf 1107966880112853012) (lf 2072701) (lf 2072701))) (node (node (lf 117108525703317) (lf 1080963977066709046) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120639513) (lf 9150566937645734903848) (lf 8120639513) (lf 8120639513)) (node (lf 1007707) (lf 1107994368642302022) (lf 1007707) (lf 1007707)) (node (lf 3178773) (lf 7748524317148222898218) (lf 3178773) (lf 3178773))) (node (node (lf 10551960982613844549646) (lf 6346391609265000529936) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 17114325151) (lf 9371909858729212428340) (lf 17114325151) (lf 17114325151)) (node (lf 2105567) (lf 891787497708077064) (lf 2105567) (lf 2105567)) (lf 3440961))) (node (node (node (lf 110511187435657) (lf 3441021) (lf 110511187435657) (lf 110511187435657)) (node (lf 102815948431499) (lf 6346391615862070296604) (lf 102815948431499) (lf 102815948431499)) (node (lf 6375989319) (lf 725156514947497992) (lf 6375989319) (lf 6375989319)) (node (lf 138555109834932) (lf 9076536752677232869390) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 6420178585566483398790) (lf 927831144039825438) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879702697) (lf 7822203200455068467230) (lf 11879702697) (lf 11879702697)) (node (lf 1745045) (lf 1107975676205760545) (lf 1745045) (lf 1745045)) (node (lf 17114816703) (lf 747687705076613156) (lf 17114816703) (lf 17114816703))) (node (node (lf 14429905049) (lf 981894680869027912) (lf 14429905049) (lf 14429905049)) (node (lf 138001394393259) (lf 9371900847131911159852) (lf 138001394393259) (lf 138001394393259)) (node (lf 8389369933) (lf 5460866824533992112136) (lf 8389369933) (lf 8389369933)) (node (lf 3391773) (lf 135247849914418) (lf 3391773) (lf 3391773))) (node (node (lf 1351717) (lf 8043618164838932889616) (lf 1351717) (lf 1351717)) (node (lf 1548449) (lf 9372026953419035902006) (lf 1548449) (lf 1548449)) (node (lf 860197) (lf 6051171644292049518604) (lf 860197) (lf 860197)) (lf 3195211)))) (node (node (node (node (lf 1335431) (lf 3473749) (lf 1335431) (lf 1335431)) (node (lf 1324087979945549830) (lf 6420178589958019465240) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1468216364308684806) (lf 9372026955618059157562) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 16174915757) (lf 9076536751577721241612) (lf 16174915757) (lf 16174915757))) (node (node (lf 9887652997286160605188) (lf 918823943845543952) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11611234445) (lf 8043555121041219354652) (lf 11611234445) (lf 11611234445)) (node (lf 7583965257) (lf 765700456734605324) (lf 7583965257) (lf 7583965257)) (node (lf 9372058511608756486326) (lf 945833994053369870) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 114908697059465) (lf 1144006675268616232) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416622741) (lf 9298086841542593069086) (lf 12416622741) (lf 12416622741)) (node (lf 1777753) (lf 141298653085738) (lf 1777753) (lf 1777753)) (node (lf 3318163) (lf 9224317882944665042980) (lf 3318163) (lf 3318163))) (node (node (lf 101715094446217) (lf 1135024764781297750) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685107373) (lf 9371900848231422787630) (lf 12685107373) (lf 12685107373)) (node (lf 6375989279) (lf 6272559592575707807752) (lf 6375989279) (lf 6375989279)) (lf 3506473))) (node (node (node (lf 4764852231) (lf 3424613) (lf 4764852231) (lf 4764852231)) (node (lf 57727112241161) (lf 7600842268271616311320) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877768) (lf 9372081008709192351820) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 139654084739246) (lf 945832893065084940) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 918820095555379338) (lf 837759151089598488) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11142112669538808283150) (lf 8855274910680699322396) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 185823505580115) (lf 78072305164302) (lf 185823505580115) (lf 185823505580115)) (node (lf 1702429936701104218) (lf 747678908983590932) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 46732801187861) (lf 954862087988478004) (lf 46732801187861) (lf 46732801187861)) (node (lf 16577388711) (lf 9371765736944066543656) (lf 16577388711) (lf 16577388711)) (node (lf 14564368537) (lf 1157562554597195818) (lf 14564368537) (lf 14564368537)) (node (lf 3293453) (lf 891803992664358950) (lf 3293453) (lf 3293453))) (node (node (lf 6241624093) (lf 7600743184681767469072) (lf 6241624093) (lf 6241624093)) (node (lf 4228243487) (lf 7896107282434980642868) (lf 4228243487) (lf 4228243487)) (node (lf 1056863) (lf 747672308289945608) (lf 1056863) (lf 1056863)) (lf 3195187))) (node (node (node (lf 40134926016521) (lf 3473785) (lf 40134926016521) (lf 40134926016521)) (node (lf 792726454291169416) (lf 7896161310237346398232) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1495245659191222284) (lf 9372081014206750490710) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 16846315731) (lf 666610813532012558) (lf 16846315731) (lf 16846315731))) (node (node (lf 9961593105864873598982) (lf 918823944650850332) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1450033) (lf 9298140883638609985564) (lf 1450033) (lf 1450033)) (node (lf 1531274456545771540) (lf 747687700647411745) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 14020102025499227422780) (lf 9076689878363098628116) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 954848893111279762) (lf 900822190994817082) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16711622839) (lf 9372026945722454507560) (lf 16711622839) (lf 16711622839)) (node (lf 122060556427474) (lf 141301337882706) (lf 122060556427474) (lf 122060556427474)) (node (lf 3293461) (lf 945849387216158762) (lf 3293461) (lf 3293461))) (node (node (lf 1318945) (lf 7526983229984559317008) (lf 1318945) (lf 1318945)) (node (lf 499745) (lf 9372080995515052818484) (lf 499745) (lf 499745)) (node (lf 2105565) (lf 1125974681821003784) (lf 2105565) (lf 2105565)) (lf 3547567))) (node (node (node (lf 900803498022609030) (lf 3359103) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 837764100167843978) (lf 7379409283991684235292) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14027448519) (lf 747672307484598280) (lf 14027448519) (lf 14027448519)) (node (lf 66528440148023) (lf 7305658328797149446158) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7600842271574581174406) (lf 1134996726899245086) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11879686289) (lf 7600869293167915466782) (lf 11879686289) (lf 11879686289)) (node (lf 65427317907527) (lf 1157562554194542628) (lf 65427317907527) (lf 65427317907527)) (node (lf 2105473) (lf 7305676355290286866468) (lf 2105473) (lf 2105473))) (node (node (lf 14429905055) (lf 1144024267454660680) (lf 14429905055) (lf 14429905055)) (node (lf 137451705696443) (lf 7896017207143898185774) (lf 137451705696443) (lf 137451705696443)) (node (lf 14832853197) (lf 630578717978099720) (lf 14832853197) (lf 14832853197)) (node (lf 3359007) (lf 9076743949046417866822) (lf 3359007) (lf 3359007))) (node (node (lf 29139809902597) (lf 9298086833846011674640) (lf 29139809902597) (lf 29139809902597)) (node (lf 2105529) (lf 9298059835337991585850) (lf 2105529) (lf 2105529)) (node (lf 1892519) (lf 639588119879991308) (lf 1892519) (lf 1892519)) (lf 3342667)))) (node (node (node (node (lf 89070240874630) (lf 3408215) (lf 89070240874630) (lf 89070240874630)) (node (lf 127005875314855) (lf 7600770210677578252312) (lf 127005875314855) (lf 127005875314855)) (node (lf 113812943986823) (lf 8043744296414825070664) (lf 113812943986823) (lf 113812943986823)) (node (lf 16107798700) (lf 7305658327697637818380) (lf 16107798700) (lf 16107798700))) (node (node (lf 81000834017453136398098436) (lf 981874338628845584) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12684992677) (lf 9297942725255005323292) (lf 12684992677) (lf 12684992677)) (node (lf 14027448521) (lf 891801246301208588) (lf 14027448521) (lf 14027448521)) (node (lf 13872528070710259286072) (lf 6125057704176870785044) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 7674638256168252850316) (lf 918828892922937388) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12148056213) (lf 9298122870339612098590) (lf 12148056213) (lf 12148056213)) (node (lf 5973401625) (lf 1157533967294447658) (lf 5973401625) (lf 5973401625)) (node (lf 3449251) (lf 765703199473877030) (lf 3449251) (lf 3449251))) (node (node (lf 6107160605) (lf 1117024659922944112) (lf 6107160605) (lf 6107160605)) (node (lf 12685058205) (lf 9298122879135705120814) (lf 12685058205) (lf 12685058205)) (node (lf 17114587355) (lf 666607518621007880) (lf 17114587355) (lf 17114587355)) (lf 3260715))) (node (node (node (lf 11208302727) (lf 3441009) (lf 11208302727) (lf 11208302727)) (node (lf 89462576903014139050622984) (lf 7896017195049270280216) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 13490512009) (lf 9372026966613175435342) (lf 13490512009) (lf 13490512009)) (node (lf 1974385) (lf 7748524300655548481548) (lf 1974385) (lf 1974385))) (node (node (lf 1171471) (lf 954852741401444376) (lf 1171471) (lf 1171471)) (node (lf 11879702695) (lf 7896107269240841109532) (lf 11879702695) (lf 11879702695)) (node (lf 133605361377491) (lf 765693303332282388) (lf 133605361377491) (lf 133605361377491)) (node (lf 139105067229371) (lf 7305676346494193844244) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 10182981059645553180693) (lf 1144013272338382900) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 3825655849) (lf 9371846801737359360040) (lf 3825655849) (lf 3825655849)) (node (lf 9150562459341049888920) (lf 6979731489) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3244303) (lf 9224317884044176670758) (lf 3244303) (lf 3244303))) (node (node (lf 846764701413179532) (lf 5829873768000938803216) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12819325103) (lf 9298086853637220974644) (lf 12819325103) (lf 12819325103)) (node (lf 761889) (lf 9076545756577952743432) (lf 761889) (lf 761889)) (lf 3326259))) (node (node (node (lf 79791760605864921497911300) (lf 3219847) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 8043744270026546003992) (lf 1400875) (lf 1400875)) (node (lf 1810637) (lf 9298276025712291807322) (lf 1810637) (lf 1810637)) (node (lf 16980582613) (lf 9076464695083194810382) (lf 16980582613) (lf 16980582613))) (node (node (lf 96217938927759) (lf 1134996726765027356) (lf 96217938927759) (lf 96217938927759)) (node (lf 7583703087) (lf 6420223629252828135454) (lf 7583703087) (lf 7583703087)) (node (lf 1745107) (lf 90170758414372) (lf 1745107) (lf 1745107)) (node (lf 2089087) (lf 9224317874148572020756) (lf 2089087) (lf 2089087))) (node (node (lf 10671562899) (lf 963872585778118714) (lf 10671562899) (lf 10671562899)) (node (lf 12416524441) (lf 7896017206044386557996) (lf 12416524441) (lf 12416524441)) (node (lf 137453853434066) (lf 1157562557281550418) (lf 137453853434066) (lf 137453853434066)) (node (lf 3490073) (lf 1125993373519118378) (lf 3490073) (lf 3490073))) (node (node (lf 270353) (lf 8043492064049366286352) (lf 270353) (lf 270353)) (node (lf 96718788214909369626001440) (lf 9371846809433940754486) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1777825) (lf 9224263824355973709832) (lf 1777825) (lf 1777825)) (lf 3293511))) (node (node (node (lf 9597722763) (lf 3473791) (lf 9597722763) (lf 9597722763)) (node (lf 33538124898317) (lf 7895918118056491204636) (lf 33538124898317) (lf 33538124898317)) (node (lf 122609439662223) (lf 765700456466169864) (lf 122609439662223) (lf 122609439662223)) (node (lf 1684415537855774774) (lf 9224119712466432475150) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 26939175854093) (lf 810740302842593320) (lf 26939175854093) (lf 26939175854093)) (node (lf 16174686353) (lf 7600896314765679738910) (lf 16174686353) (lf 16174686353)) (node (lf 119311441748167) (lf 91270270042150) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056881) (lf 9224137738959569895460) (lf 1056881) (lf 1056881))) (node (node (lf 963870386017157254) (lf 963883580894396494) (lf 963870386017157254) (lf 963870386017157254)) (node (lf 1548349) (lf 7896026214343152943150) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 9076428662987640897544) (lf 16980353229) (lf 16980353229)) (node (lf 3490079) (lf 1108000964973756498) (lf 3490079) (lf 3490079))) (node (node (lf 3020201989) (lf 5829873772398985314328) (lf 3020201989) (lf 3020201989)) (node (lf 9445588753034933305504) (lf 9298086856935755857978) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8121098345) (lf 6272559594774731063308) (lf 8121098345) (lf 8121098345)) (lf 3408207)))) (node (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 8855148807692109463576) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035941177416278150) (lf 9150566955237920948296) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16175128783) (lf 9224119711366920847372) (lf 16175128783) (lf 16175128783))) (node (node (lf 95118293049483) (lf 1144003925214478352) (lf 95118293049483) (lf 95118293049483)) (node (lf 26941189349415) (lf 9297969746852769595420) (lf 26941189349415) (lf 26941189349415)) (node (lf 16174948557) (lf 725160913396727822) (lf 16174948557) (lf 16174948557)) (node (lf 16712130745) (lf 7748371182666264117268) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161191059) (lf 1116987276527599660) (lf 14161191059) (lf 14161191059)) (node (lf 34638307680295) (lf 9298140884738121613342) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120901705) (lf 93469293740074) (lf 8120901705) (lf 8120901705)) (node (lf 3383707) (lf 9076563787469136674854) (lf 3383707) (lf 3383707))) (node (node (lf 155037179559964) (lf 5756068777307456864272) (lf 155037179559964) (lf 155037179559964)) (node (lf 1564735) (lf 9372026949020989390894) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 6272631650169745866760) (lf 14967038111) (lf 14967038111)) (lf 3440941))) (node (node (node (lf 13355835527) (lf 3211639) (lf 13355835527) (lf 13355835527)) (node (lf 101716168335525) (lf 9371765728147973521432) (lf 101716168335525) (lf 101716168335525)) (node (lf 972891882211819656) (lf 9371909876321398472788) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 13577380161131920359472) (lf 945832894541742092) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 43432789811215) (lf 1134996726496591896) (lf 43432789811215) (lf 43432789811215)) (node (lf 11745452199) (lf 7896161312436369653788) (lf 11745452199) (lf 11745452199)) (node (lf 1089990970819895442) (lf 891801246838079508) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 1144052860663513274) (lf 9224137730163476873236) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 117108257235091) (lf 927841589735833654) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825639449) (lf 7896161319033439420456) (lf 3825639449) (lf 3825639449)) (node (lf 778331) (lf 141304022384690) (lf 778331) (lf 778331)) (node (lf 3440913) (lf 891806189405749290) (lf 3440913) (lf 3440913))) (node (node (lf 8117414157133615890572) (lf 7600761199080276983824) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819292319) (lf 9298113875234985246772) (lf 12819292319) (lf 12819292319)) (node (lf 106390194915959185433296928) (lf 7748398197666958622728) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3522871))) (node (node (node (lf 84122371432583) (lf 3342715) (lf 84122371432583) (lf 84122371432583)) (node (lf 163831125213227) (lf 9371927857734559154200) (lf 163831125213227) (lf 163831125213227)) (node (lf 1695823) (lf 9372081028500401651824) (lf 1695823) (lf 1695823)) (node (lf 138555110080724) (lf 738668407570071566) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 113810124955787) (lf 783715955963707422) (lf 113810124955787) (lf 113810124955787)) (node (lf 3288670225) (lf 8043555122140730982430) (lf 3288670225) (lf 3288670225)) (node (lf 14564368533) (lf 945846092506480676) (lf 14564368533) (lf 14564368533)) (node (lf 17114816759) (lf 6272640672762163413028) (lf 17114816759) (lf 17114816759))) (node (node (lf 12282224793) (lf 1135009371618508858) (lf 12282224793) (lf 12282224793)) (node (lf 3959840811) (lf 9297996777246626889772) (lf 3959840811) (lf 3959840811)) (node (lf 6241869853) (lf 137449758998632) (lf 6241869853) (lf 6241869853)) (node (lf 3244315) (lf 1126008766681628722) (lf 3244315) (lf 3244315))) (node (node (lf 1319057) (lf 7600842263873569800208) (lf 1319057) (lf 1319057)) (node (lf 1564833) (lf 9371873831031705026614) (lf 1564833) (lf 1564833)) (node (lf 1990887) (lf 1107960283043528712) (lf 1990887) (lf 1990887)) (lf 3457353))) (node (node (node (lf 1155085) (lf 734173610343907344) (lf 1155085) (lf 1155085)) (node (lf 11068316686594672459788) (lf 9297870667660967264284) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1712209) (lf 945844441561317384) (lf 1712209) (lf 1712209)) (node (lf 140204444672183) (lf 9076563774274997141518) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 44533509398537) (lf 918826693899681832) (lf 44533509398537) (lf 44533509398537)) (node (lf 168229171806259) (lf 9150422816960100646942) (lf 168229171806259) (lf 168229171806259)) (node (lf 14967038163) (lf 91266444738593) (lf 14967038163) (lf 14967038163)) (node (lf 2105585) (lf 1107975676205875236) (lf 2105585) (lf 2105585))) (node (node (lf 10330573028833030774804) (lf 1135020366734786638) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8389107771) (lf 7600977388355065577518) (lf 8389107771) (lf 8389107771)) (node (lf 6376087639) (lf 6272532570977943535624) (lf 6376087639) (lf 6376087639)) (lf 3162407)) (node (node (lf 810742502202319010) (lf 7379400274593406222360) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1736904) (lf 8043744288718243676218) (lf 1736904) (lf 1736904)) (node (lf 8121032745) (lf 666609717644263436) (lf 8121032745) (lf 8121032745)) (lf 3195219))))) (node (node (node (node (node (lf 17314136068) (lf 3375445) (lf 17314136068) (lf 17314136068)) (node (lf 30239724216359) (lf 9297861658262689251352) (lf 30239724216359) (lf 30239724216359)) (node (lf 47833655336967) (lf 9298140900131284402234) (lf 47833655336967) (lf 47833655336967)) (node (lf 66527500509225) (lf 738667308058443788) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 24740957888517) (lf 819744752043212816) (lf 24740957888517) (lf 24740957888517)) (node (lf 11611234469) (lf 6641602571436743295004) (lf 11611234469) (lf 11611234469)) (node (lf 5436448841) (lf 666609719321985036) (lf 5436448841) (lf 5436448841)) (node (lf 9372063017957968232630) (lf 7748524301755060109326) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 82209907429036952849055752) (lf 1080956280485314600) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11363464596172608667668) (lf 8043708244528061857822) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14967038151) (lf 1157562554328760358) (lf 14967038151) (lf 14967038151)) (node (lf 3260675) (lf 9224263839749136498724) (lf 3260675) (lf 3260675))) (node (node (lf 14563877013) (lf 1144030864524427348) (lf 14563877013) (lf 14563877013)) (node (lf 8389107757) (lf 7896161322331974303790) (lf 8389107757) (lf 8389107757)) (node (lf 8523604055) (lf 9224011622776840503304) (lf 8523604055) (lf 8523604055)) (lf 3326247))) (node (node (node (lf 2617319431) (lf 3490145) (lf 2617319431) (lf 2617319431)) (node (lf 57727112241189) (lf 7895981166252251250712) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 9298276015816687157320) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503843503) (lf 9076563773175485513740) (lf 15503843503) (lf 15503843503))) (node (node (lf 112711552868493) (lf 783715955561054232) (lf 112711552868493) (lf 112711552868493)) (node (lf 34637770711055) (lf 7527109337371195686940) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728595) (lf 88520215904270) (lf 1728595) (lf 1728595)) (node (lf 69827377979451) (lf 747678905359712276) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 46732801155093) (lf 819754099167117364) (lf 46732801155093) (lf 46732801155093)) (node (lf 16577405111) (lf 7822203205952626606120) (lf 16577405111) (lf 16577405111)) (node (lf 14564384921) (lf 1157560355573907498) (lf 14564384921) (lf 14564384921)) (node (lf 3293449) (lf 1107976775717503014) (lf 3293449) (lf 3293449))) (node (node (lf 1946329101) (lf 6715299469142098378768) (lf 1946329101) (lf 1946329101)) (node (lf 4228309039) (lf 9371765743541136310324) (lf 4228309039) (lf 4228309039)) (node (lf 778333) (lf 9076536749378697986056) (lf 778333) (lf 778333)) (lf 3506479))) (node (node (node (lf 22541129293831) (lf 3408249) (lf 22541129293831) (lf 22541129293831)) (node (lf 101716168319113) (lf 9371846792941266337816) (lf 101716168319113) (lf 101716168319113)) (node (lf 22146662476) (lf 9298140915524447191126) (lf 22146662476) (lf 22146662476)) (node (lf 1990867) (lf 9224479999337111142412) (lf 1990867) (lf 1990867))) (node (node (lf 43433863667727) (lf 810737553593761820) (lf 43433863667727) (lf 43433863667727)) (node (lf 11745419407) (lf 9371909845535072895004) (lf 11745419407) (lf 11745419407)) (node (lf 1531274456747122770) (lf 141297177133076) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 1711438235534573660) (lf 1125981278890770452) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 117110136316053) (lf 1116992774085738550) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416639157) (lf 9298140890235679752232) (lf 12416639157) (lf 12416639157)) (node (lf 138003542139091) (lf 1157560357452955718) (lf 138003542139091) (lf 138003542139091)) (node (lf 3195157) (lf 891806191687614506) (lf 3195157) (lf 3195157))) (node (node (lf 12819095695) (lf 6420178585559972954128) (lf 12819095695) (lf 12819095695)) (node (lf 516153) (lf 9298140896832749518900) (lf 516153) (lf 516153)) (node (lf 1826977) (lf 945830694041829384) (lf 1826977) (lf 1826977)) (lf 3473729))) (node (node (node (lf 110512261177481) (lf 3473789) (lf 110512261177481) (lf 110512261177481)) (node (lf 102816082649227) (lf 6420178592157042720796) (lf 102816082649227) (lf 102816082649227)) (node (lf 5302181903) (lf 1157502079175065608) (lf 5302181903) (lf 5302181903)) (node (lf 2023543) (lf 9224110705267177717774) (lf 2023543) (lf 2023543))) (node (node (lf 7600770206283894702214) (lf 963859941058854942) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879702673) (lf 8043564129339985739806) (lf 11879702673) (lf 11879702673)) (node (lf 1761367) (lf 1107975676944629796) (lf 1761367) (lf 1761367)) (node (lf 17114783967) (lf 9076545771971115532324) (lf 17114783967) (lf 17114783967))) (node (node (lf 12282224787) (lf 1080973872671359048) (lf 12282224787) (lf 12282224787)) (node (lf 138001528610987) (lf 9298122878036193493036) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241755165) (lf 6051162634893771505672) (lf 6241755165) (lf 6241755165)) (node (lf 3440925) (lf 137447141605426) (lf 3440925) (lf 3440925))) (node (node (lf 29140078370853) (lf 7600977371862391160848) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105533) (lf 9372062982216054931510) (lf 2105533) (lf 2105533)) (node (lf 23891607588) (lf 6272532573176966791180) (lf 23891607588) (lf 23891607588)) (lf 3244363)))) (node (node (node (node (lf 1204363) (lf 3490133) (lf 1204363) (lf 1204363)) (node (lf 1324087980348203014) (lf 6641539518842936737816) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1468220762355195910) (lf 9298276008120105762874) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16980222125) (lf 9224110704167666089996) (lf 16980222125) (lf 16980222125))) (node (node (lf 9887797112474236461060) (lf 927831143100301328) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 97318390243469) (lf 7600842270470639566876) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416017) (lf 1157518572118163468) (lf 5436416017) (lf 5436416017)) (node (lf 2039929) (lf 9224317870850037137422) (lf 2039929) (lf 2039929))) (node (node (lf 114910844559503) (lf 783720904101576748) (lf 114910844559503) (lf 114910844559503)) (node (lf 103915996881045) (lf 9371873817837565493278) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973401685) (lf 891806189405683745) (lf 5973401685) (lf 5973401685)) (node (lf 3326211) (lf 1107975676206317604) (lf 3326211) (lf 3326211))) (node (node (lf 119307280490633) (lf 1144031964036055126) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685107357) (lf 8043744282121173909550) (lf 12685107357) (lf 12685107357)) (node (lf 8523603999) (lf 666607514997129224) (lf 8523603999) (lf 8523603999)) (lf 3522857))) (node (node (node (lf 4765048839) (lf 3285391) (lf 4765048839) (lf 4765048839)) (node (lf 26940786647049) (lf 7895990173451506008088) (lf 26940786647049) (lf 26940786647049)) (node (lf 12101532535098593320968) (lf 7896161339924160348238) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 131956832059566) (lf 76972793675788) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 918828891648401546) (lf 900809545872900120) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 97318524510375) (lf 9150422815860589019164) (lf 97318524510375) (lf 97318524510375)) (node (lf 185823505596499) (lf 88520216346638) (lf 185823505596499) (lf 185823505596499)) (node (lf 1702428837122097210) (lf 9076545763175022510100) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 46732801122309) (lf 963869287243235380) (lf 46732801122309) (lf 46732801122309)) (node (lf 1107989974287311014) (lf 8043618178033072422952) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16711885001) (lf 108856349179937) (lf 16711885001) (lf 16711885001)) (node (lf 3326221) (lf 9076689888258703278118) (lf 3326221) (lf 3326221))) (node (node (lf 85837127663781805736230924) (lf 7822104113566684741648) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8523341871) (lf 9298059832039456702516) (lf 8523341871) (lf 8523341871)) (node (lf 778273) (lf 7305658325498614562824) (lf 778273) (lf 778273)) (lf 3227955))) (node (node (node (lf 40134926082057) (lf 3506553) (lf 40134926082057) (lf 40134926082057)) (node (lf 828755251310133384) (lf 8043735262827291246616) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1712333) (lf 9150666044325327929434) (lf 1712333) (lf 1712333)) (node (lf 16712098005) (lf 7305577264003856629774) (lf 16712098005) (lf 16712098005))) (node (node (lf 87420906365067) (lf 927831143905607708) (lf 87420906365067) (lf 87420906365067)) (node (lf 3288719405) (lf 9371927859933582409756) (lf 3288719405) (lf 3288719405)) (node (lf 1531274456747122708) (lf 765702099425329185) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 1711438235534327868) (lf 9224263830953043476500) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 954862087250813074) (lf 918836589504331834) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12416622761) (lf 9372080988917983051816) (lf 12416622761) (lf 12416622761)) (node (lf 1126021967399051474) (lf 1108000967859552338) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3408153) (lf 9076743933653255077930) (lf 3408153) (lf 3408153))) (node (node (lf 270367) (lf 7600770206279531741200) (lf 270367) (lf 270367)) (node (lf 466993) (lf 8043618185729653817398) (lf 466993) (lf 466993)) (node (lf 1810593) (lf 7748524298456525225992) (lf 1810593) (lf 1810593)) (lf 3211591))) (node (node (node (lf 900812294115631238) (lf 3383707) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 837765199679471754) (lf 7526983236581629083676) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912858267791) (lf 747686057956655112) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826975031351) (lf 7748380186566983991310) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7600842271574514024582) (lf 1144003926154002462) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16174686381) (lf 7822239229252087496734) (lf 16174686381) (lf 16174686381)) (node (lf 12617996333166656897094) (lf 765703198936973345) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 1056895) (lf 7748398213060121411620) (lf 1056895) (lf 1056895))) (node (node (lf 819742003801768070) (lf 927853684363739212) (lf 819742003801768070) (lf 819742003801768070)) (node (lf 1126004373065261226) (lf 8043591159733843034158) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14832853149) (lf 7305541231908302716936) (lf 14832853149) (lf 14832853149)) (node (lf 3408159) (lf 9224317901636362715206) (lf 3408159) (lf 3408159))) (node (node (lf 3557105701) (lf 9298122862643030704144) (lf 3557105701) (lf 3557105701)) (node (lf 1450145) (lf 9371846811632964010042) (lf 1450145) (lf 1450145)) (node (lf 16577781959) (lf 9076437672385918910476) (lf 16577781959) (lf 16577781959)) (lf 3457357)))) (node (node (node (node (lf 872488965) (lf 3424599) (lf 872488965) (lf 872488965)) (node (lf 127004935774343) (lf 7822131139562495524888) (lf 127004935774343) (lf 127004935774343)) (node (lf 127008023060679) (lf 9298122893429356281928) (lf 127008023060679) (lf 127008023060679)) (node (lf 16913105068) (lf 7748380185467472363532) (lf 16913105068) (lf 16913105068))) (node (node (lf 86321394720907) (lf 1080953530431176720) (lf 86321394720907) (lf 86321394720907)) (node (lf 11611185293) (lf 9371729701549977747484) (lf 11611185293) (lf 11611185293)) (node (lf 16174948559) (lf 76972793536524) (lf 16174948559) (lf 16174948559)) (node (lf 113643749955258445145505848) (lf 6272631656766815633428) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7674638256168252850312) (lf 927836092177694764) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 846777897163456660) (lf 9371909846634584522782) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 5973385289) (lf 945849385739436065) (lf 5973385289) (lf 5973385289)) (node (lf 3482023) (lf 7305676356389798494246) (lf 3482023) (lf 3482023))) (node (node (lf 6107389981) (lf 1135039058432458864) (lf 6107389981) (lf 6107389981)) (node (lf 12684992669) (lf 9371909855430677545006) (lf 12684992669) (lf 12684992669)) (node (lf 14967070879) (lf 9076464691784659927048) (lf 14967070879) (lf 14967070879)) (lf 3309867))) (node (node (node (lf 13355786375) (lf 3457393) (lf 13355786375) (lf 13355786375)) (node (lf 89464347826477860678582280) (lf 9297969744653746339864) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114912455614601) (lf 9372081009808703979598) (lf 114912455614601) (lf 114912455614601)) (node (lf 1657395039200673872) (lf 891789699013197836) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 17043571204103) (lf 963859940656201752) (lf 17043571204103) (lf 17043571204103)) (node (lf 11879702671) (lf 8043699236229295472668) (lf 11879702671) (lf 11879702671)) (node (lf 1089990970954121427) (lf 1157518572655034388) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 139105067032763) (lf 7748398204264028389396) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10182981059645553156100) (lf 837769597188259894) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 3825655833) (lf 7822347321140702724136) (lf 3825655833) (lf 3825655833)) (node (lf 1794139) (lf 10805379122) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 1107976775717945382) (lf 3260687) (lf 3260687))) (node (node (lf 990879889489035404) (lf 6420169578360718196752) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12819325087) (lf 9371873829932193398836) (lf 12819325087) (lf 12819325087)) (node (lf 729169) (lf 9224119709167897591816) (lf 729169) (lf 729169)) (lf 3424565))) (node (node (node (lf 79791760605869319544422404) (lf 3244411) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 32438747504683) (lf 9298122867041077215256) (lf 32438747504683) (lf 32438747504683)) (node (lf 14832738445) (lf 9372063002007264231514) (lf 14832738445) (lf 14832738445)) (node (lf 16980582581) (lf 9224038647673139658766) (lf 16980582581) (lf 16980582581))) (node (node (lf 113810124972175) (lf 1144003926019784732) (lf 113810124972175) (lf 113810124972175)) (node (lf 3288703017) (lf 7822176178857304195102) (lf 3288703017) (lf 3288703017)) (node (lf 14295916693) (lf 891802890870751265) (lf 14295916693) (lf 14295916693)) (node (lf 115457138711704186634616894) (lf 1107966880113295380) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12282175635) (lf 981886984287633466) (lf 12282175635) (lf 12282175635)) (node (lf 16711622825) (lf 8043591158634331406380) (lf 16711622825) (lf 16711622825)) (node (lf 6241869909) (lf 135247849914401) (lf 6241869909) (lf 6241869909)) (node (lf 3522841) (lf 9224480015829785559082) (lf 3522841) (lf 3522841))) (node (node (lf 1319071) (lf 8855148803294062952464) (lf 1319071) (lf 1319071)) (node (lf 1564861) (lf 7822347328837284118582) (lf 1564861) (lf 1564861)) (node (lf 2105553) (lf 945830695518486536) (lf 2105553) (lf 2105553)) (lf 3342663))) (node (node (node (lf 11476770955) (lf 3506559) (lf 11476770955) (lf 11476770955)) (node (lf 90671650296583557193433100) (lf 8043492070646436053020) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13893165199) (lf 1157518571849728008) (lf 13893165199) (lf 13893165199)) (node (lf 136905775538359) (lf 765690005334343694) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 44531361898509) (lf 819747502097350696) (lf 44531361898509) (lf 44531361898509)) (node (lf 32439284441139) (lf 7822257243650597011486) (lf 32439284441139) (lf 32439284441139)) (node (lf 14564384967) (lf 891803990382395425) (lf 14564384967) (lf 14564384967)) (node (lf 2105599) (lf 891802890870865956) (lf 2105599) (lf 2105599))) (node (node (lf 963870386419859590) (lf 981897979403911246) (lf 963870386419859590) (lf 963870386419859590)) (node (lf 4094124085) (lf 9150404811357684154414) (lf 4094124085) (lf 4094124085)) (node (lf 14832738461) (lf 9224002615577585745928) (lf 14832738461) (lf 14832738461)) (node (lf 3522847) (lf 1126015363751673938) (lf 3522847) (lf 3522847))) (node (node (lf 3557072901) (lf 6346382606463792283672) (lf 3557072901) (lf 3557072901)) (node (lf 14295867593) (lf 9371873833230728282170) (lf 14295867593) (lf 14295867593)) (node (lf 7584161865) (lf 666609714020384780) (lf 7584161865) (lf 7584161865)) (lf 3440975)))) (node (node (node (node (lf 2483134469) (lf 3375457) (lf 2483134469) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 9150296712871999160344) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035945575462789254) (lf 9298140907827865796680) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16175128751) (lf 765688905822715916) (lf 16175128751) (lf 16175128751))) (node (node (lf 112710479093899) (lf 734172511369134104) (lf 112710479093899) (lf 112710479093899)) (node (lf 26941189349391) (lf 7896026204447548293148) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027432081) (lf 738668406630522894) (lf 14027432081) (lf 14027432081)) (node (lf 16711884985) (lf 738671709728833556) (lf 16711884985) (lf 16711884985))) (node (node (lf 1728659) (lf 1144008874291871788) (lf 1728659) (lf 1728659)) (node (lf 65425170161715) (lf 9371927861033094037534) (lf 65425170161715) (lf 65425170161715)) (node (lf 8120901657) (lf 93467146256426) (lf 8120901657) (lf 8120901657)) (node (lf 3178761) (lf 9224137740059081523238) (lf 3178761) (lf 3178761))) (node (node (lf 1270064576834289692) (lf 5829855753602429288464) (lf 1270064576834289692) (lf 1270064576834289692)) (node (lf 4228341815) (lf 9372062977818008420398) (lf 4228341815) (lf 4228341815)) (node (lf 17114587343) (lf 738665109035188232) (lf 17114587343) (lf 17114587343)) (lf 3457325))) (node (node (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (node (lf 92919941079177) (lf 8043618169236979400728) (lf 92919941079177) (lf 92919941079177)) (node (lf 6107553869) (lf 9298140914424935563348) (lf 6107553869) (lf 6107553869)) (node (lf 1974481) (lf 9076743917160580661260) (lf 1974481) (lf 1974481))) (node (node (lf 43433863553039) (lf 1144003925751349272) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015105904783) (lf 8043735265026314502172) (lf 105015105904783) (lf 105015105904783)) (node (lf 1089990970954113170) (lf 1157533965818052628) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 1144052860663316666) (lf 891794094777843732) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 99516339626131) (lf 954863187500105782) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120639541) (lf 9371900844932887904296) (lf 8120639541) (lf 8120639541)) (node (lf 8255135827) (lf 945864784204152902) (lf 8255135827) (lf 8255135827)) (node (lf 3457297) (lf 945849385739501610) (lf 3457297) (lf 3457297))) (node (node (lf 1302559) (lf 7822122127965194256400) (lf 1302559) (lf 1302559)) (node (lf 17114325175) (lf 9371900851529957670964) (lf 17114325175) (lf 17114325175)) (node (lf 1827037) (lf 765686710423339016) (lf 1827037) (lf 1827037)) (lf 3350935))) (node (node (node (lf 110511187370119) (lf 3375485) (lf 110511187370119) (lf 110511187370119)) (node (lf 163831125229611) (lf 9372026936926361485336) (lf 163831125229611) (lf 163831125229611)) (node (lf 5436465223) (lf 9372081032898448162936) (lf 5436465223) (lf 5436465223)) (node (lf 138555110080692) (lf 7305649321597894688782) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 113811198697611) (lf 810737553727979550) (lf 113811198697611) (lf 113811198697611)) (node (lf 7583703081) (lf 6641611579735509680158) (lf 7583703081) (lf 7583703081)) (node (lf 1810645) (lf 1157540563961659428) (lf 1810645) (lf 1810645)) (node (lf 140204578889951) (lf 747687701452734500) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 14429708441) (lf 1144016570873266234) (lf 14429708441) (lf 14429708441)) (node (lf 67623924949035) (lf 7896161321232462676012) (lf 67623924949035) (lf 67623924949035)) (node (lf 6241820749) (lf 141304022384744) (lf 6241820749) (lf 6241820749)) (node (lf 3277083) (lf 115455700910130) (lf 3277083) (lf 3277083))) (node (node (lf 1351843) (lf 8043564121643404345360) (lf 1351843) (lf 1351843)) (node (lf 2105535) (lf 7896161326730020814902) (lf 2105535) (lf 2105535)) (node (lf 1892515) (lf 1125974681821446152) (lf 1892515) (lf 1892515)) (lf 3490121))) (node (node (node (lf 15944059559941) (lf 756694357259911184) (lf 15944059559941) (lf 15944059559941)) (node (lf 97318390292645) (lf 9371657643955939688476) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465229) (lf 74773770280968) (lf 5436465229) (lf 5436465229)) (node (lf 136905775308983) (lf 9224137726864941989902) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 82208726765350394861289480) (lf 927833893154439208) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1482805) (lf 9297996769550045495326) (lf 1482805) (lf 1482805)) (node (lf 135804116164807) (lf 91268123000870) (lf 135804116164807) (lf 135804116164807)) (node (lf 3162371) (lf 1125990074983792676) (lf 3162371) (lf 3162371))) (node (node (lf 10330573028833030774792) (lf 1144027565989544014) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094074925) (lf 8043708253324154880046) (lf 4094074925) (lf 4094074925)) (node (lf 6376087631) (lf 639585917232857096) (lf 6376087631) (lf 6376087631)) (lf 3211559)) (node (node (lf 94569275629730) (lf 7526974227183351070744) (lf 94569275629730) (lf 94569275629730)) (node (lf 1736908) (lf 9298122885732774887482) (lf 1736908) (lf 1736908)) (node (lf 7047028777) (lf 9076464693983683182604) (lf 7047028777) (lf 7047028777)) (lf 3227987))))) (node (node (node (node (node (lf 1138823) (lf 3391829) (lf 1138823) (lf 1138823)) (node (lf 30239724199943) (lf 6198817661073102192664) (lf 30239724199943) (lf 30239724199943)) (node (lf 47834057990151) (lf 9371927876426256826426) (lf 47834057990151) (lf 47834057990151)) (node (lf 16980517069) (lf 7305649320498383061004) (lf 16980517069) (lf 16980517069))) (node (node (lf 42333143932933) (lf 837759150552727568) (lf 42333143932933) (lf 42333143932933)) (node (lf 103915460059277) (lf 7822194192156302082076) (lf 103915460059277) (lf 103915460059277)) (node (lf 7583965261) (lf 747686058225090572) (lf 7583965261) (lf 7583965261)) (node (lf 9150697582724241866934) (lf 891790798524825614) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 79724190736521) (lf 1116985077504344104) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973625493) (lf 8855364983772758523934) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577650887) (lf 93461844148257) (lf 16577650887) (lf 16577650887)) (node (lf 3285391) (lf 945846088681275428) (lf 3285391) (lf 3285391))) (node (node (lf 14563877001) (lf 1080981569252753494) (lf 14563877001) (lf 14563877001)) (node (lf 8389107741) (lf 8043735274921919152174) (lf 8389107741) (lf 8389107741)) (node (lf 6376054815) (lf 6051198663690790535176) (lf 6376054815) (lf 6376054815)) (lf 3424553))) (node (node (node (lf 4764803079) (lf 3514795) (lf 4764803079) (lf 4764803079)) (node (lf 26940786663433) (lf 8043555118842196099096) (lf 26940786663433) (lf 26940786663433)) (node (lf 12101532535098593321030) (lf 9372062992111659581512) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 17114456239) (lf 9224137725765430362124) (lf 17114456239) (lf 17114456239))) (node (node (lf 112711552966797) (lf 810737553325326360) (lf 112711552966797) (lf 112711552966797)) (node (lf 11142112670088899674150) (lf 7822257242551085383708) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 50033618231379) (lf 891790796242821134) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727731871803) (lf 7305658332095684329492) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 29139004465157) (lf 837768497676632116) (lf 29139004465157) (lf 29139004465157)) (node (lf 12819292327) (lf 9297942731852075089960) (lf 12819292327) (lf 12819292327)) (node (lf 14564368585) (lf 1125993373518610465) (lf 14564368585) (lf 14564368585)) (node (lf 3178765) (lf 1125991174495420454) (lf 3178765) (lf 3178765))) (node (node (lf 4093878293) (lf 6862873421732043227152) (lf 4093878293) (lf 4093878293)) (node (lf 4228309023) (lf 8043618184630142189620) (lf 4228309023) (lf 4228309023)) (node (lf 778329) (lf 9224110701968642834440) (lf 778329) (lf 778329)) (lf 3522863))) (node (node (node (lf 22541666230281) (lf 3424633) (lf 22541666230281) (lf 22541666230281)) (node (lf 6789194545579406164104) (lf 7896134288639582126104) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 22146662478) (lf 9371927891819419615318) (lf 22146662478) (lf 22146662478)) (node (lf 16846348531) (lf 6051198666989325418510) (lf 16846348531) (lf 16846348531))) (node (node (lf 9961448981879765196806) (lf 837759151358033948) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 12819226767) (lf 8855419025868775440412) (lf 12819226767) (lf 12819226767)) (node (lf 12544200349672429731860) (lf 1125988427461771284) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1711438235534573628) (lf 7748524305053594992660) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 117110136348821) (lf 1135007172595253302) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639145) (lf 9371927866530652176424) (lf 12416639145) (lf 12416639145)) (node (lf 138003676356819) (lf 1157562556476244038) (lf 138003676356819) (lf 138003676356819)) (node (lf 3227925) (lf 9076689890457726533674) (lf 3227925) (lf 3227925))) (node (node (lf 14966579343) (lf 6641539514444890226704) (lf 14966579343) (lf 14966579343)) (node (lf 516145) (lf 9371927873127721943092) (lf 516145) (lf 516145)) (node (lf 1810649) (lf 74773770420232) (lf 1810649) (lf 1810649)) (lf 3506497))) (node (node (node (lf 110512261243017) (lf 3506557) (lf 110512261243017) (lf 110512261243017)) (node (lf 837765199746654370) (lf 6641539521041959993372) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 6375989263) (lf 725157614459142152) (lf 6375989263) (lf 6375989263)) (node (lf 69827109511255) (lf 6272640660667535507470) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7600842263877932630150) (lf 981874339568369694) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16174686383) (lf 9297942726354516951070) (lf 16174686383) (lf 16174686383)) (node (lf 65427317907539) (lf 1125990074983677985) (lf 65427317907539) (lf 65427317907539)) (node (lf 17114783935) (lf 9224119724561060380708) (lf 17114783935) (lf 17114783935))) (node (node (lf 14429708435) (lf 1117002669690388552) (lf 14429708435) (lf 14429708435)) (node (lf 104466222637226) (lf 9298140892434703007788) (lf 104466222637226) (lf 104466222637226)) (node (lf 8389369885) (lf 6124949611188743929864) (lf 8389369885) (lf 8389369885)) (node (lf 3473693) (lf 1126035154961088562) (lf 3473693) (lf 3473693))) (node (node (lf 24741763391493) (lf 8043708236831480463376) (lf 24741763391493) (lf 24741763391493)) (node (lf 1515697) (lf 9372080996614564446262) (lf 1515697) (lf 1515697)) (node (lf 2023655) (lf 639588116256112652) (lf 2023655) (lf 2023655)) (lf 3260747)))) (node (node (node (node (lf 1335435) (lf 3539285) (lf 1335435) (lf 1335435)) (node (lf 100617059377319) (lf 6862900447727854010392) (lf 100617059377319) (lf 100617059377319)) (node (lf 1468220762757849094) (lf 9372062984415078187066) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16913400012) (lf 6272640659568023879692) (lf 16913400012) (lf 16913400012))) (node (node (lf 9887797121270329483268) (lf 954852740864573456) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11879686309) (lf 7822203199355556839452) (lf 11879686309) (lf 11879686309)) (node (lf 7583965201) (lf 88520081686540) (lf 7583965201) (lf 7583965201)) (node (lf 66528440295481) (lf 1107963581578412046) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 97316510998665) (lf 837764099630121004) (lf 97316510998665) (lf 97316510998665)) (node (lf 12685058213) (lf 7896161313535881281566) (lf 12685058213) (lf 12685058213)) (node (lf 5973401673) (lf 891806195512819754) (lf 5973401673) (lf 5973401673)) (node (lf 3350935) (lf 1125990074984235044) (lf 3350935) (lf 3350935))) (node (node (lf 7969822190145161560200) (lf 1080983768276009050) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16980091067) (lf 8855401021365870575662) (lf 16980091067) (lf 16980091067)) (node (lf 14967070935) (lf 7305577260705321746440) (lf 14967070935) (lf 14967070935)) (lf 3195179))) (node (node (node (lf 9597689991) (lf 3375473) (lf 9597689991) (lf 9597689991)) (node (lf 57727112224777) (lf 8043564126041450856472) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027399367) (lf 9298122896727891165262) (lf 14027399367) (lf 14027399367)) (node (lf 139654084542638) (lf 1107962482066341900) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 918828892453707914) (lf 918823944382414872) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 97318524510351) (lf 9297996768450533867548) (lf 97318524510351) (lf 97318524510351)) (node (lf 120410953392339) (lf 141296774479886) (lf 120410953392339) (lf 120410953392339)) (node (lf 1702429936633724986) (lf 9224119715764967358484) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 10182836931263069331460) (lf 981883685752750132) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1515577) (lf 9297996775047603634216) (lf 1515577) (lf 1515577)) (node (lf 14564270233) (lf 108862456250418) (lf 14564270233) (lf 14564270233)) (node (lf 3162383) (lf 9224263840848648126502) (lf 3162383) (lf 3162383))) (node (node (lf 103914386137229) (lf 7895891089861657165840) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523341855) (lf 9371846808334429126708) (lf 8523341855) (lf 8523341855)) (node (lf 761945) (lf 7748380183268449107976) (lf 761945) (lf 761945)) (lf 3277107))) (node (node (node (lf 79790579942186610048679940) (lf 3539321) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 828759099802173576) (lf 9298113859841822457880) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14027432077) (lf 9298239996915272777818) (lf 14027432077) (lf 14027432077)) (node (lf 16980533461) (lf 7748299121773691174926) (lf 16980533461) (lf 16980533461))) (node (node (lf 96216999387275) (lf 963859940924637212) (lf 96216999387275) (lf 96216999387275)) (node (lf 3288719401) (lf 9372026939125384740892) (lf 3288719401) (lf 3288719401)) (node (lf 14564368595) (lf 1157518573728776228) (lf 14564368595) (lf 14564368595)) (node (lf 2072827) (lf 945837292588253204) (lf 2072827) (lf 2072827))) (node (node (lf 954862087519248530) (lf 927843788759089210) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12416622745) (lf 6862999537914772619308) (lf 12416622745) (lf 12416622745)) (node (lf 137453853442267) (lf 1126015363751493665) (lf 137453853442267) (lf 137453853442267)) (node (lf 3424537) (lf 9224317886243199926314) (lf 3424537) (lf 3424537))) (node (node (lf 270365) (lf 7822131135164449013776) (lf 270365) (lf 270365)) (node (lf 466977) (lf 9297996782744185028662) (lf 466977) (lf 466977)) (node (lf 1777873) (lf 891787499989942280) (lf 1777873) (lf 1777873)) (lf 3227975))) (node (node (node (lf 900812294652502150) (lf 3408255) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1417261) (lf 7600770212876601507868) (lf 1417261) (lf 1417261)) (node (lf 14027448463) (lf 1157516372826439688) (lf 14027448463) (lf 14027448463)) (node (lf 1684415537923153974) (lf 747675610448707598) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1187857) (lf 774711505823563816) (lf 1187857) (lf 1187857)) (node (lf 11879653521) (lf 7896026205547059920926) (lf 11879653521) (lf 11879653521)) (node (lf 12618104422856315822162) (lf 765703206922960934) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1056893) (lf 765702103586127908) (lf 1056893) (lf 1056893))) (node (node (lf 963857191877623942) (lf 1080976071694614604) (lf 963857191877623942) (lf 963857191877623942)) (node (lf 137451571470506) (lf 9297969756748374245422) (lf 137451571470506) (lf 137451571470506)) (node (lf 14832804045) (lf 7748263089678137262088) (lf 14832804045) (lf 14832804045)) (node (lf 3440927) (lf 1107994367903989830) (lf 3440927) (lf 3440927))) (node (node (lf 2751766533) (lf 9372026932528314974224) (lf 2751766533) (lf 2751766533)) (node (lf 2105521) (lf 8043699252721969889338) (lf 2105521) (lf 2105521)) (node (lf 16577781927) (lf 6051198665889813790732) (lf 16577781927) (lf 16577781927)) (lf 3490125)))) (node (node (node (node (lf 1409359877) (lf 3473751) (lf 1409359877) (lf 1409359877)) (node (lf 127005875364007) (lf 7895918115857467949080) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575865450695) (lf 9371909869724328706120) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 138554572898476) (lf 747674510937079820) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 95117487743115) (lf 1116982327450206224) (lf 95117487743115) (lf 95117487743115)) (node (lf 6936768500368374268044) (lf 6862999529118679597084) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448465) (lf 141296640262156) (lf 14027448465) (lf 14027448465)) (node (lf 13872528070709319761976) (lf 738671706104954900) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 7674638256168252833928) (lf 963864889196724268) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1499191) (lf 8855419026968287068190) (lf 1499191) (lf 1499191)) (node (lf 8120901717) (lf 1157540564364312618) (lf 8120901717) (lf 8120901717)) (node (lf 3514795) (lf 7748398214159633039398) (lf 3514795) (lf 3514795))) (node (node (lf 6107389983) (lf 1144046257687216240) (lf 6107389983) (lf 6107389983)) (node (lf 16980091053) (lf 9298140893534214635566) (lf 16980091053) (lf 16980091053)) (node (lf 14967038159) (lf 9224038644374604775432) (lf 14967038159) (lf 14967038159)) (lf 3326251))) (node (node (node (lf 1171591) (lf 3482023) (lf 1171591) (lf 1171591)) (node (lf 89464347826477860678565896) (lf 8043600154838469885976) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14027399305) (lf 8043744303011894837332) (lf 14027399305) (lf 14027399305)) (node (lf 1657395039200477232) (lf 9076689873965052117004) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 25839664226311) (lf 981874339165716504) (lf 25839664226311) (lf 25839664226311)) (node (lf 105015105904807) (lf 7896134290838605381660) (lf 105015105904807) (lf 105015105904807)) (node (lf 981902380739747986) (lf 88520618557460) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 140204578660539) (lf 765693307493105684) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 86321931657363) (lf 900819991971561526) (lf 86321931657363) (lf 86321931657363)) (node (lf 8120639543) (lf 9298086847040151207976) (lf 8120639543) (lf 8120639543)) (node (lf 761947) (lf 8657895474) (lf 761947) (lf 761947)) (node (lf 3293455) (lf 1125991174495862822) (lf 3293455) (lf 3293455))) (node (node (lf 990895282853224596) (lf 6862891436130552741904) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 17114325179) (lf 7896161325630509187124) (lf 17114325179) (lf 17114325179)) (node (lf 729121) (lf 765686706799460360) (lf 729121) (lf 729121)) (lf 3359031))) (node (node (node (lf 79791760605869320014209030) (lf 3277179) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1342104577880981547) (lf 9371909843336049639448) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1679501) (lf 9372081016405773746266) (lf 1679501) (lf 1679501)) (node (lf 16711852213) (lf 6125057700878335901710) (lf 16711852213) (lf 16711852213))) (node (node (lf 113811198713999) (lf 756694358199435294) (lf 113811198713999) (lf 113811198713999)) (node (lf 3288702993) (lf 9297915704756752678942) (lf 3288702993) (lf 3288702993)) (node (lf 1777877) (lf 891802896977936420) (lf 1777877) (lf 1777877)) (node (lf 14093889002893577273406) (lf 1125981278891212820) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 14429659283) (lf 1080966176089964602) (lf 14429659283) (lf 14429659283)) (node (lf 16711622809) (lf 9297969755648862617644) (lf 16711622809) (lf 16711622809)) (node (lf 6241869901) (lf 135248588226664) (lf 6241869901) (lf 6241869901)) (node (lf 3162395) (lf 945864778902454322) (lf 3162395) (lf 3162395))) (node (node (lf 1319069) (lf 9297870661063897497616) (lf 1319069) (lf 1319069)) (node (lf 1564857) (lf 7896134305132256542774) (lf 1564857) (lf 1564857)) (node (lf 1712289) (lf 9076743914961557405704) (lf 1712289) (lf 1712289)) (lf 3408201))) (node (node (node (lf 11476787339) (lf 3539327) (lf 11476787339) (lf 11476787339)) (node (lf 11068316686594672508964) (lf 8855148809891132719132) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14966972559) (lf 88519813251080) (lf 14966972559) (lf 14966972559)) (node (lf 140204444672231) (lf 7748398200965493506062) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 26939175854089) (lf 837761900606865448) (lf 26939175854089) (lf 26939175854089)) (node (lf 168228903354419) (lf 8043618172535514284062) (lf 168228903354419) (lf 168228903354419)) (node (lf 16577667287) (lf 891803996489564198) (lf 16577667287) (lf 16577667287)) (node (lf 2105597) (lf 945846087204618276) (lf 2105597) (lf 2105597))) (node (node (lf 963870386419810438) (lf 1080977171206242382) (lf 963870386419810438) (lf 963870386419810438)) (node (lf 4094124077) (lf 8043618181331607306286) (lf 4094124077) (lf 4094124077)) (node (lf 16980353181) (lf 5460875831733246869512) (lf 16980353181) (lf 16980353181)) (node (lf 3178789) (lf 9224480037820018114642) (lf 3178789) (lf 3178789))) (node (node (lf 10773132750418941878276) (lf 6420169582758764707864) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 14228750536) (lf 8043735281518988918842) (lf 14228750536) (lf 14228750536)) (node (lf 7584161833) (lf 7305577262904345001996) (lf 7584161833) (lf 7584161833)) (lf 3457359)))) (node (node (node (node (lf 2483200005) (lf 3408225) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 9297870665461944008728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575865442438) (lf 9371927884122838220872) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 17114734799) (lf 7305676342096147333132) (lf 17114734799) (lf 17114734799))) (node (node (lf 112711552835723) (lf 734173610880778264) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941189316623) (lf 9297978754052024352796) (lf 26941189316623) (lf 26941189316623)) (node (lf 16174948553) (lf 1157515273717448718) (lf 16174948553) (lf 16174948553)) (node (lf 1153058410315055288) (lf 9076536755975767752724) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1220629) (lf 837765199141748782) (lf 1220629) (lf 1220629)) (node (lf 65424633258023) (lf 9298239963929923944478) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564384981) (lf 141298653528106) (lf 14564384981) (lf 14564384981)) (node (lf 3211529) (lf 891803990382493734) (lf 3211529) (lf 3211529))) (node (node (lf 155037179789340) (lf 6346364587667236257808) (lf 155037179789340) (lf 155037179789340)) (node (lf 4228341807) (lf 9372080992216517935150) (lf 4228341807) (lf 4228341807)) (node (lf 14966972575) (lf 7305649318299359805448) (lf 14966972575) (lf 14966972575)) (lf 3506477))) (node (node (node (lf 1630343) (lf 3277175) (lf 1630343) (lf 1630343)) (node (lf 97318121824393) (lf 9297996766251510611992) (lf 97318121824393) (lf 97318121824393)) (node (lf 181425459019852) (lf 9371927890719907987540) (lf 181425459019852) (lf 181425459019852)) (node (lf 1974449) (lf 9224317869750525509644) (lf 1974449) (lf 1974449))) (node (node (lf 25840603750407) (lf 734173611149213724) (lf 25840603750407) (lf 25840603750407)) (node (lf 12819226795) (lf 9298113862040845713436) (lf 12819226795) (lf 12819226795)) (node (lf 1744981) (lf 945844442366623764) (lf 1744981) (lf 1744981)) (node (lf 1135045111048782010) (lf 945837291111596052) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 117108525670547) (lf 963870386754863158) (lf 117108525670547) (lf 117108525670547)) (node (lf 3825541145) (lf 9298122875837170237480) (lf 3825541145) (lf 3825541145)) (node (lf 745555) (lf 108862456528966) (lf 745555) (lf 745555)) (node (lf 3490065) (lf 93465468092458) (lf 3490065) (lf 3490065))) (node (node (lf 6375596047) (lf 8043483056850111528976) (lf 6375596047) (lf 6375596047)) (node (lf 12819226783) (lf 8043744285419708792884) (lf 12819226783) (lf 12819226783)) (node (lf 1827033) (lf 9076563770976462258184) (lf 1827033) (lf 1827033)) (lf 3375425))) (node (node (node (lf 110512261111943) (lf 3391869) (lf 110512261111943) (lf 110512261111943)) (node (lf 102816082665643) (lf 9372080980121890029592) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465167) (lf 91270270689318) (lf 5436465167) (lf 5436465167)) (node (lf 136355683926196) (lf 7748371179367729233934) (lf 136355683926196) (lf 136355683926196))) (node (node (lf 113811198697607) (lf 837759151492251678) (lf 113811198697607) (lf 113811198697607)) (node (lf 7583703057) (lf 6862972508620426952734) (lf 7583703057) (lf 7583703057)) (node (lf 14832803989) (lf 90166933094433) (lf 14832803989) (lf 14832803989)) (node (lf 140204578889919) (lf 7305658340891777351716) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 12282175623) (lf 927851485340483656) (lf 12282175623) (lf 12282175623)) (node (lf 8254873651) (lf 8043735273822407524396) (lf 8254873651) (lf 8254873651)) (node (lf 8389369941) (lf 1157562559697469558) (lf 8389369941) (lf 8389369941)) (node (lf 3293467) (lf 1108000964973576242) (lf 3293467) (lf 3293467))) (node (node (lf 1368227) (lf 7896026197850478526480) (lf 1368227) (lf 1368227)) (node (lf 1548473) (lf 9371900852629469298742) (lf 1548473) (lf 1548473)) (node (lf 1990819) (lf 9224479997138087886856) (lf 1990819) (lf 1990819)) (lf 3539273))) (node (node (node (lf 24740957921293) (lf 774708755769425936) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318390292621) (lf 7895963154052764991516) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465225) (lf 141296371826696) (lf 5436465225) (lf 5436465225)) (node (lf 140204310192311) (lf 891790796242960398) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 82209907356971112272592904) (lf 954855490918711336) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 33538661834789) (lf 9371783745845017919518) (lf 33538661834789) (lf 33538661834789)) (node (lf 14430134471) (lf 141298385092646) (lf 14430134471) (lf 14430134471)) (node (lf 3195139) (lf 7748524313849688014884) (lf 3195139) (lf 3195139))) (node (node (lf 84628054252200188107194376) (lf 963886879429279828) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094074909) (lf 8855364992568851546158) (lf 4094074909) (lf 4094074909)) (node (lf 8523604059) (lf 7748272096877392019464) (lf 8523604059) (lf 8523604059)) (lf 3227943)) (node (node (lf 98967322140834) (lf 7600761203478323494936) (lf 98967322140834) (lf 98967322140834)) (node (lf 1630279) (lf 9371909862027747311674) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 9224038646573628030988) (lf 66528037642313) (lf 66528037642313)) (lf 3277139))))) (node (node (node (node (node (lf 1204359) (lf 3424597) (lf 1204359) (lf 1204359)) (node (lf 1324083581899038726) (lf 6346391613663047041048) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 1468220762757857351) (lf 9298239979323086733370) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16980517037) (lf 7748371178268217606156) (lf 16980517037) (lf 16980517037))) (node (node (lf 42334217805837) (lf 900809545336029200) (lf 42334217805837) (lf 42334217805837)) (node (lf 12684992683) (lf 7895981168451274506268) (lf 12684992683) (lf 12684992683)) (node (lf 5436448785) (lf 765688905285771276) (lf 5436448785) (lf 5436448785)) (node (lf 9372063017957162926262) (lf 9224263827654508593166) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 97316511015049) (lf 1134999476013858856) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416622757) (lf 9150512888952648220702) (lf 12416622757) (lf 12416622757)) (node (lf 9076798002144061571270) (lf 93469293297706) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293443) (lf 9076743930354720194596) (lf 3293443) (lf 3293443))) (node (node (lf 14564139161) (lf 1117010366271782998) (lf 14564139161) (lf 14564139161)) (node (lf 12685107381) (lf 9298113871936450363438) (lf 12685107381) (lf 12685107381)) (node (lf 8523604047) (lf 6124985639985762959368) (lf 8523604047) (lf 8523604047)) (lf 3457321))) (node (node (node (lf 2617368583) (lf 3539297) (lf 2617368583) (lf 2617368583)) (node (lf 57727649128487) (lf 9297933715856727310360) (lf 57727649128487) (lf 57727649128487)) (node (lf 12101460473106039095304) (lf 9372081006510169096264) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 139654084739278) (lf 891789696731332620) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 774704907479523466) (lf 819744752580083736) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11142112670088899641358) (lf 8043618171436002656284) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 185823237144659) (lf 891801246435426318) (lf 185823237144659) (lf 185823237144659)) (node (lf 69827243499579) (lf 7748380189865518874644) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 46731190509573) (lf 927840490224205876) (lf 46731190509573) (lf 46731190509573)) (node (lf 16577454263) (lf 9297978760649094119464) (lf 16577454263) (lf 16577454263)) (node (lf 16711885013) (lf 1125993373989027882) (lf 16711885013) (lf 16711885013)) (node (lf 3244301) (lf 7748524314949199642662) (lf 3244301) (lf 3244301))) (node (node (lf 6241361941) (lf 7526956208386795044880) (lf 6241361941) (lf 6241361941)) (node (lf 8523341879) (lf 9297996781644673400884) (lf 8523341879) (lf 8523341879)) (node (lf 778321) (lf 6272640657369000624136) (lf 778321) (lf 778321)) (lf 3162419))) (node (node (node (lf 40133852274697) (lf 3449251) (lf 40133852274697) (lf 40133852274697)) (node (lf 828759099802173604) (lf 9298086838244058185752) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1679437) (lf 9372026971011221946454) (lf 1679437) (lf 1679437)) (node (lf 16577880275) (lf 6272559595874242691086) (lf 16577880275) (lf 16577880275))) (node (node (lf 9961593097067841052678) (lf 900809546141335580) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 7010555477762724118670) (lf 9150566931048665137180) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12544200349672429731860) (lf 1157562553120800788) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 14020102025499227422780) (lf 891794097059708948) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 810733705035423890) (lf 1144014371850010678) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12416639129) (lf 9150666016837537234984) (lf 12416639129) (lf 12416639129)) (node (lf 1126021967399051474) (lf 115459526295634) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3277077) (lf 9224263843047671382058) (lf 3277077) (lf 3277077))) (node (node (lf 999903581619609742) (lf 6862900443329807499280) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 516129) (lf 9372026952319524274228) (lf 516129) (lf 516129)) (node (lf 1810641) (lf 1107960283043086344) (lf 1810641) (lf 1810641)) (lf 3522881))) (node (node (node (lf 756688309946753158) (lf 3539325) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 783720904639398026) (lf 6862900449926877265948) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12322848423588720590862) (lf 738665108095639560) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 69827109511223) (lf 747675606824828942) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7600842271574581174410) (lf 1080953531370700830) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11879686313) (lf 6862999530218191224862) (lf 11879686313) (lf 11879686313)) (node (lf 65426781003847) (lf 1125990077601628196) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445881521099733975230) (lf 765702099962249252) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14429905043) (lf 1135017068199903304) (lf 14429905043) (lf 14429905043)) (node (lf 1126004373065261226) (lf 9372026947921477763116) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14832853205) (lf 6272523563778688778248) (lf 14832853205) (lf 14832853205)) (node (lf 3490077) (lf 945864780378947654) (lf 3490077) (lf 3490077))) (node (node (lf 3020234789) (lf 9150512881256066826256) (lf 3020234789) (lf 3020234789)) (node (lf 1515681) (lf 8043681238323460374586) (lf 1515681) (lf 1515681)) (node (lf 1892551) (lf 7305550241306580729868) (lf 1892551) (lf 1892551)) (lf 3293515)))) (node (node (node (node (lf 1335443) (lf 3359063) (lf 1335443) (lf 1335443)) (node (lf 100616656707719) (lf 7526983234382605828120) (lf 100616656707719) (lf 100616656707719)) (node (lf 127007486189767) (lf 7896161336625625464904) (lf 127007486189767) (lf 127007486189767)) (node (lf 16913399980) (lf 747674507313201164) (lf 16913399980) (lf 16913399980))) (node (node (lf 9887797121271134789636) (lf 963859940119330832) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 103915460010125) (lf 7895990175650529263644) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448525) (lf 891789696731193356) (lf 14027448525) (lf 14027448525)) (node (lf 13872528070710259417144) (lf 1125977980356329486) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 7674566190327676371080) (lf 900814494413422636) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12685058197) (lf 9371900839435329765406) (lf 12685058197) (lf 12685058197)) (node (lf 8120901719) (lf 891806193365336106) (lf 8120901719) (lf 8120901719)) (node (lf 3416479) (lf 9224480012531250675748) (lf 3416479) (lf 3416479))) (node (node (lf 3959676957) (lf 1117012565295038554) (lf 3959676957) (lf 3959676957)) (node (lf 12685058221) (lf 9150548926545760272430) (lf 12685058221) (lf 12685058221)) (node (lf 14967070927) (lf 7748299118475156291592) (lf 14967070927) (lf 14967070927)) (lf 3244331))) (node (node (node (lf 1122439) (lf 3408241) (lf 1122439) (lf 1122439)) (node (lf 57727649128457) (lf 9297942723055982067736) (lf 57727649128457) (lf 57727649128457)) (node (lf 14564270279) (lf 9371909873022863589454) (lf 14564270279) (lf 14564270279)) (node (lf 139653413453998) (lf 1125976880844259340) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 918828892453732493) (lf 927831143637172248) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879702699) (lf 9371783744745506291740) (lf 11879702699) (lf 11879702699)) (node (lf 120410819158163) (lf 1157562552718147598) (lf 120410819158163) (lf 120410819158163)) (node (lf 140204713140443) (lf 765693303869227028) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 10182981046451145187332) (lf 1135006073083625524) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 3825655861) (lf 9371783751342576058408) (lf 3825655861) (lf 3825655861)) (node (lf 16711884953) (lf 115459526115378) (lf 16711884953) (lf 16711884953)) (node (lf 3211535) (lf 945847188192903206) (lf 3211535) (lf 3211535))) (node (node (lf 121506572181645) (lf 8043465042451602014224) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819325111) (lf 7896134304032744914996) (lf 12819325111) (lf 12819325111)) (node (lf 761937) (lf 747672311913824264) (lf 761937) (lf 761937)) (lf 3309875))) (node (node (node (lf 79791760533807327459983364) (lf 3187075) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 828759099802157192) (lf 9371900836136794882072) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14027432077) (lf 9372026973210245202010) (lf 14027432077) (lf 14027432077)) (node (lf 16980533429) (lf 666610817155891214) (lf 16980533429) (lf 16980533429))) (node (node (lf 113809185431691) (lf 981874339434151964) (lf 113809185431691) (lf 113809185431691)) (node (lf 3288719377) (lf 9372080982320913285148) (lf 3288719377) (lf 3288719377)) (node (lf 14832804051) (lf 90163309215777) (lf 14832804051) (lf 14832804051)) (node (lf 16980598973) (lf 9076743921558627172372) (lf 16980598973) (lf 16980598973))) (node (node (lf 954862087519273109) (lf 954865386523361338) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16711622837) (lf 7822230229749414133804) (lf 16711622837) (lf 16711622837)) (node (lf 137453719216338) (lf 1126015366369067090) (lf 137453719216338) (lf 137453719216338)) (node (lf 3473689) (lf 1107978974741200938) (lf 3473689) (lf 3473689))) (node (node (lf 270361) (lf 7895918111459421437968) (lf 270361) (lf 270361)) (node (lf 401441) (lf 9298059833138968330294) (lf 401441) (lf 401441)) (node (lf 2105561) (lf 9076689871766028861448) (lf 2105561) (lf 2105561)) (lf 3260743))) (node (node (node (lf 900812294652559497) (lf 3441023) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 24741897609229) (lf 7822131141761518780444) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 765686706262515720) (lf 14966972615) (lf 14966972615)) (node (lf 1684412239320891446) (lf 9076545759876487626766) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 9346855575561) (lf 783718705078321192) (lf 9346855575561) (lf 9346855575561)) (node (lf 16174686377) (lf 7527109338470707314718) (lf 16174686377) (lf 16174686377)) (node (lf 12618104422856315822150) (lf 1157518573862993958) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 1056889) (lf 9076563786369625047076) (lf 1056889) (lf 1056889))) (node (node (lf 963870386419859602) (lf 1117004868713644108) (lf 963870386419859602) (lf 963870386419859602)) (node (lf 137451705688234) (lf 7822239238048180518958) (lf 137451705688234) (lf 137451705688234)) (node (lf 14832803997) (lf 630578721601978376) (lf 14832803997) (lf 14832803997)) (node (lf 3473695) (lf 1126008766681907270) (lf 3473695) (lf 3473695))) (node (node (lf 3557138469) (lf 9372080975723843518480) (lf 3557138469) (lf 3557138469)) (node (lf 2105505) (lf 8043708259921224646714) (lf 2105505) (lf 2105505)) (node (lf 15503777959) (lf 6124985642184786214924) (lf 15503777959) (lf 15503777959)) (lf 3359055)))) (node (node (node (node (lf 2483101701) (lf 3539287) (lf 2483101701) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 8043492068447412797464) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 963883583378350214) (lf 8855419050058031251528) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 17114734823) (lf 9076545758776975998988) (lf 17114734823) (lf 17114734823))) (node (node (lf 112709673787531) (lf 1134996725959720976) (lf 112709673787531) (lf 112709673787531)) (node (lf 1433647) (lf 8043591149838238384156) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 1125988426924900364) (lf 14027432137) (lf 14027432137)) (node (lf 16712130777) (lf 7305649324896429572116) (lf 16712130777) (lf 16712130777))) (node (node (lf 1220755) (lf 1080958479508570156) (lf 1220755) (lf 1220755)) (node (lf 31339772796967) (lf 9150566932148176764958) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973385241) (lf 93465468026913) (lf 5973385241) (lf 5973385241)) (node (lf 3547567) (lf 765703203097755686) (lf 3547567) (lf 3547567))) (node (node (lf 155035032076316) (lf 1144052854756982908) (lf 155035032076316) (lf 155035032076316)) (node (lf 16980091037) (lf 9371927869829187059758) (lf 16980091037) (lf 16980091037)) (node (lf 17114587351) (lf 6125057697579801018376) (lf 17114587351) (lf 17114587351)) (lf 3391789))) (node (node (node (lf 11208351879) (lf 3506545) (lf 11208351879) (lf 11208351879)) (node (lf 97318121824421) (lf 9297978751853001097240) (lf 97318121824421) (lf 97318121824421)) (node (lf 14564270217) (lf 9298122900026426048596) (lf 14564270217) (lf 14564270217)) (node (lf 13577380161131920359472) (lf 9224263826554996965388) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 25840603766799) (lf 1080953530968047640) (lf 25840603766799) (lf 25840603766799)) (node (lf 96218744414351) (lf 9298086840443081441308) (lf 96218744414351) (lf 96218744414351)) (node (lf 1089988771796639890) (lf 891794094777704468) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1144052860663513306) (lf 9076563777573532024852) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 99516071190675) (lf 918834390481076278) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825639465) (lf 9371873823335123632168) (lf 3825639465) (lf 3825639465)) (node (lf 6376087635) (lf 141303753916466) (lf 6376087635) (lf 6376087635)) (node (lf 3408145) (lf 9224480013630762303526) (lf 3408145) (lf 3408145))) (node (node (lf 990895282853224588) (lf 7379400270195359711248) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819292335) (lf 8043735278220454035508) (lf 12819292335) (lf 12819292335)) (node (lf 663585) (lf 7305676339897124077576) (lf 663585) (lf 663585)) (lf 3424567))) (node (node (node (lf 79791760605869320014209028) (lf 3309947) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 163830319906859) (lf 9298140881439586730008) (lf 163830319906859) (lf 163830319906859)) (node (lf 14832738445) (lf 9372063014101892137072) (lf 14832738445) (lf 14832738445)) (node (lf 16980287669) (lf 6272631653468280750094) (lf 16980287669) (lf 16980287669))) (node (node (lf 96217938911371) (lf 774708756708950046) (lf 96217938911371) (lf 96217938911371)) (node (lf 7583703085) (lf 6862963501421172195358) (lf 7583703085) (lf 7583703085)) (node (lf 14564368533) (lf 945846087204503585) (lf 14564368533) (lf 14564368533)) (node (lf 14093889002893308837950) (lf 9224480003735157653524) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 10671562887) (lf 1116994973108994106) (lf 10671562887) (lf 10671562887)) (node (lf 1531963) (lf 8043618180232095678508) (lf 1531963) (lf 1531963)) (node (lf 8389369947) (lf 141303753916520) (lf 8389369947) (lf 8389369947)) (node (lf 3195163) (lf 108858631045170) (lf 3195163) (lf 3195163))) (node (node (lf 1319065) (lf 7527055287578597376016) (lf 1319065) (lf 1319065)) (node (lf 1564849) (lf 9298086854736732602422) (lf 1564849) (lf 1564849)) (node (lf 9445732885817342951584) (lf 9224317867551502254088) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3424585))) (node (node (node (lf 93468018966667) (lf 734170311808974864) (lf 93468018966667) (lf 93468018966667)) (node (lf 11068316686594672508940) (lf 9150296715071022415900) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 999913480378695822) (lf 891801246032773128) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 140204444672215) (lf 765690008958222350) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 44531361898505) (lf 900812295390167080) (lf 44531361898505) (lf 44531361898505)) (node (lf 168229171789875) (lf 8855274911780210950174) (lf 168229171789875) (lf 168229171789875)) (node (lf 122609976631495) (lf 945847192018108454) (lf 122609976631495) (lf 122609976631495)) (node (lf 2105593) (lf 90166933209124) (lf 2105593) (lf 2105593))) (node (node (lf 1253401) (lf 1117005968225271886) (lf 1253401) (lf 1253401)) (node (lf 4094124061) (lf 9371783754641110941742) (lf 4094124061) (lf 4094124061)) (node (lf 1826911) (lf 6051171642093026263048) (lf 1826911) (lf 1826911)) (node (lf 3309861) (lf 1126035154961088616) (lf 3309861) (lf 3309861))) (node (node (lf 99517413531813) (lf 6862891440528599253016) (lf 99517413531813) (lf 99517413531813)) (node (lf 1671368) (lf 9298113878533520130106) (lf 1671368) (lf 1671368)) (node (lf 8121032777) (lf 7748299120674179547148) (lf 8121032777) (lf 8121032777)) (lf 3162451)))) (node (node (node (node (lf 1105927) (lf 3440993) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 9371657641756916432920) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 9298239987019668127816) (lf 1646665) (lf 1646665)) (node (lf 17114734767) (lf 7748398199865981878284) (lf 17114734767) (lf 17114734767))) (node (node (lf 95118293082253) (lf 756694357796782104) (lf 95118293082253) (lf 95118293082253)) (node (lf 34637770743847) (lf 9371765730346996776988) (lf 34637770743847) (lf 34637770743847)) (node (lf 14027399313) (lf 765690004797399054) (lf 14027399313) (lf 14027399313)) (node (lf 2056315) (lf 9224110708565712601108) (lf 2056315) (lf 2056315))) (node (node (lf 29139004497941) (lf 963865988708352046) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437512784544570728486) (lf 9372026940224896368670) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 14564384969) (lf 1107978974740693025) (lf 14564384969) (lf 14564384969)) (node (lf 3227913) (lf 945847186716246054) (lf 3227913) (lf 3227913))) (node (node (lf 155037179789342) (lf 6420151563962208682000) (lf 155037179789342) (lf 155037179789342)) (node (lf 4228341791) (lf 7379517383576880857140) (lf 4228341791) (lf 4228341791)) (node (lf 17114587295) (lf 7748371176069194350600) (lf 17114587295) (lf 17114587295)) (lf 3359023))) (node (node (node (lf 13356032135) (lf 3309943) (lf 13356032135) (lf 13356032135)) (node (lf 101716168335497) (lf 7896107267041817853976) (lf 101716168335497) (lf 101716168335497)) (node (lf 181425459019852) (lf 9372026969911710318676) (lf 181425459019852) (lf 181425459019852)) (node (lf 2023667) (lf 1107962482066784268) (lf 2023667) (lf 2023667))) (node (node (lf 43432789794823) (lf 756694358065217564) (lf 43432789794823) (lf 43432789794823)) (node (lf 11745452175) (lf 9371900838335818137628) (lf 11745452175) (lf 11745452175)) (node (lf 48933972369429) (lf 1157540562887917588) (lf 48933972369429) (lf 48933972369429)) (node (lf 1144052310303523002) (lf 81370840186900) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 99516339658901) (lf 981884785264377910) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120639529) (lf 9371909852132142661672) (lf 8120639529) (lf 8120639529)) (node (lf 8255135827) (lf 141300532576326) (lf 8255135827) (lf 8255135827)) (node (lf 3522833) (lf 1107978974740758570) (lf 3522833) (lf 3522833))) (node (node (lf 6375858207) (lf 6198817656675055681552) (lf 6375858207) (lf 6375858207)) (node (lf 17114325167) (lf 9298122882434240004148) (lf 17114325167) (lf 17114325167)) (node (lf 1827025) (lf 9224137723566407106568) (lf 1827025) (lf 1827025)) (lf 3408193))) (node (node (node (lf 92919001391241) (lf 3416479) (lf 92919001391241) (lf 92919001391241)) (node (lf 96218878664843) (lf 6198817663272125448220) (lf 96218878664843) (lf 96218878664843)) (node (lf 44535523106831) (lf 93469293944874) (lf 44535523106831) (lf 44535523106831)) (node (lf 138554707181748) (lf 738668411193950222) (lf 138554707181748) (lf 138554707181748))) (node (node (lf 113811198828687) (lf 900809546275553310) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879702701) (lf 7527055295275178770462) (lf 11879702701) (lf 11879702701)) (node (lf 14832803989) (lf 141298250874916) (lf 14832803989) (lf 14832803989)) (node (lf 17114816735) (lf 7748380198661611896868) (lf 17114816735) (lf 17114816735))) (node (node (lf 14429659271) (lf 963880282359513160) (lf 14429659271) (lf 14429659271)) (node (lf 8254873643) (lf 9298113870836938735660) (lf 8254873643) (lf 8254873643)) (node (lf 6241820701) (lf 5239505895649074839560) (lf 6241820701) (lf 6241820701)) (node (lf 3326235) (lf 1126015363751493682) (lf 3326235) (lf 3326235))) (node (node (lf 1400995) (lf 9371765723749927010320) (lf 1400995) (lf 1400995)) (node (lf 1548465) (lf 9298140897932261146678) (lf 1548465) (lf 1548465)) (node (lf 16242229410) (lf 5460875833932270125068) (lf 16242229410) (lf 16242229410)) (lf 3162443))) (node (node (node (lf 42333143965709) (lf 783715955024183312) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879686315) (lf 8043537106642709839900) (lf 11879686315) (lf 11879686315)) (node (lf 7583965263) (lf 1157560353292206088) (lf 7583965263) (lf 7583965263)) (node (lf 9372063017957968363734) (lf 945833992576712718) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 82209907429036952849072140) (lf 963862690173468712) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 33538661834773) (lf 7600977379558972555294) (lf 33538661834773) (lf 33538661834773)) (node (lf 16577650899) (lf 1157560355305472038) (lf 16577650899) (lf 16577650899)) (node (lf 3219847) (lf 891802893152731172) (lf 3219847) (lf 3219847))) (node (node (lf 10268876937) (lf 981901277938794580) (lf 10268876937) (lf 10268876937)) (node (lf 8389107765) (lf 9298086850338686091310) (lf 8389107765) (lf 8389107765)) (node (lf 6376087583) (lf 639585920856735752) (lf 6376087583) (lf 6376087583)) (lf 3260711)) (node (node (lf 98967590576290) (lf 7895909108658213191704) (lf 98967590576290) (lf 98967590576290)) (node (lf 47834058006599) (lf 8855419042361449857082) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642281) (lf 6125057699778824273932) (lf 66528037642281) (lf 66528037642281)) (lf 3293523))))))
set_option maxRecDepth 524288 in
private def p29081 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8ec0fe50c38dee1bd4379863f0cfe1a0432d84e3062a0bec2538fc105e9430601590bf841242f63bf8fbb05e942ee0bf811702e142e60ee8246a13314ec84c50b78c062d220fec1db03f92cc62ff8b30a1631bdc37a8141027e1982857c04918f9429e37c86f70de6315c52d8b491842180c0258c7c82771bdc37a813d02761982852c4e107f541061b4826aa0030fa41f184e106253f560228c7c97cb00d40894be38ba60fbc1f680af015a01c40894763839a1d8a02ec5d30b9e0fb41f4805d20812f4601f824c97470c747e38d5c90bf0c6480b47618ec2217c3a548338e2620ca594c695085621243ecc8350fb128e63eb88471061277e1f683e920011e2e38b878a8c73047426543cb8de61bdc5f186f90dea183485390af023a3f5437986f717c61be45f086f517ca1ba42e983ef07da2e8c54f81cd0aca0e1485686cb07960cfc1a0885d10ca2ca451c870f0e2a20bc3b3863903561224246807917a2277c0328114974742bc08e86f90dea18343078fd50de61bdc5f18be10dd242c434a8843108a212c38787110e2a21744188751174628e40e7817d008242944ef90b585ba123431c4ba38dea1bcc5f286e9028204fc5ee8ba30aba42ce1bf86caa1630d0419d8a39027e2e8a857c6f90dea183430786f30b920fbc1f190af153e02940dc50af9faa1bcc37b8be30df22f8437a8be50dd2173c1f783e90aca0e1436590ad10ba0f2c19f83410e1e2ca451c882f031a18e4032848917a142b61c285650d2a1b2c855c8432153217c42e50a78a2a14645ee83f317a142962e983ef07da028c08a4f978dea1bdc3218f96a147211c43047538e2e1d4a850c1f7048d3f5637986f717c61be47ea509f8b9e0fbc1f4802f0319427603a8010a1370f8c1ed8fc706d142661ad8fc2a12f12ac3fec0030ffa20ac38150958bca189a849c6f90dea1bcc31385d90d7142462f3841c9fe3000c029871b0df5213e02887798ef21c6e427871a8f071e0c7f8840aa11f0fb41ed803f00720b1a846c03d0839422e29d84a8a1131be437a860ca10f1bcc2cd85d6a10b15ac0db50838766071a840c3a3065e0f4283fd0510f81413e82781aaa0fb170423b507b87b617040e350798ade41b283bc51d07f11e761ba879ca09316e482484caa0e716e483986d2a0eb16e480e907390d2206a838c39103aa15bc0a281b4a0df0e2c836c1d5036941ae0ea838b075e0fc2834d05d0a913dfe1f283d51efd419e05d80b91411419632085dea0c71f2c2055061942202dc514505f8f7e0f4282ec4b5096e19242a6505b8a520fe2822d04507a141660ed81dd04891a1e31f86808823104400846838d06176434350578c8a19fa82ac35b05f1414e38b8826a0a31c44422504f8b721d8442f881c898b15e4262504d8ae60fea825c1d50ae602940db44c58a1612942dc84c520932074402c85f1009208e38a88230b711fb61c187ec8f3b156c3ce50478b7a11da3f6c5610f3b09e4224879d104a1fb2822c7bd10d321ac43450438a7a3c22820c24d007e10e281fc52b0d3940f61ae8a0ca0771fec3acc83b0eb140e6173838f03ee0a52673cce719d20fc281bc1f7049d1d8e0d583030ec61ece42387b299df14a4677503589c20522819c38f05ce0fc2677c52d07f133b66768cef07e140c61d78364860b076c182823903f940be3ad902d90561e42815c44708851c160cf875b0e0a1e4412d4fa788823e9c12c50298952409e22190259fc61fea80dc38520351cc63be883b0e611b5e37585830dad408e2f285dea0431b642f28688a03f1bac2c386d6a03b1bac36b501b8dda15941e881ab0f7e406642f8760a02f1bc480ac63707a220cc41a87c2a0271fec429c83b10a5203e435880e8fdf21ac3f750119f621e32807c31103fd40362f28684a017174c1f783ed014604423e8c8190fa14026150825aa00f19a4301840aa00b0064801cfd700063ed67da8758a0030044016824c9fff06ec0cf470d8e1a1e527fec7930e13000c383c7090e0d3fee2228ff99f4e096a7fbcf9d08113fd638687829fe710347f8c70d0fa51cbe428872e8dff1bfc1054fef89fa00f40ba4fed840e1f4440c87809fd712f41fd4fe99fca10327f3c4e7081a12ac7f2c7cb10a21fe27f1c83b0fc53f1e37a86f31f8e3f8632086b69fbf0c7417c4fdd852a183a7edc7fb09513f2637c86f51f913f663aa8741909e1d027ebc1a303393f562f88be09fa70c742738fc29fa300bc0084fcf85ee3f0425447ff90321ffa7e6c25d0c1d3f2e41587fc9f930a0c3074fc79f7e17242e085489f8b00ac1044fc389560be47e0c7ff10321eba257c4af002104ce0d1801902653efe3248faa8dff1dec37f87a905f11dd642787749f7b04ec0084725909e1c927ddc82b0f593ee62218fb780061f8c7dac83b0e013ece082802d00e203927d8cf87040d3ebe3c98fad8e121f9c2214b9b8cd62e6a7d5c6f70dea3e5a7d1c0711f453ea67d284449f4f1e4c7d2c8190fcd3e8e01c80109f4311147cfc40d1f3b3e343f04f9b81b200427ccc4fd08393e5e26886589f2b00d40084f9380e200b40084f9180e200427c7c79304b53e3642887ca8f1f20ec3c74f8b89fa12ea7c4c78d1f0f21443bd4f858df21bcc15c86289f0700ac1054f8187da0f6c7bfc1dd03be0b1a7bec48905b6180431b4f7b87da0fa47bcc20d048d) (ReplayFast.packedGroup 6 0x5fc08a89ed05b20b545a4903716cd03d637986f901e22f1c07c86f718ae173c1f783e9031a03d44f6868301fb330c0d18c9481eb03e437c86f3132a0b6416a82cf16922d9c5cc903904be0042078c7bf0ed61d2c37a86f30df231641c281cd01f21bdc62b86e90ba60fbc1f6833b01f6296c07e85a50a1e311c0ad8161163e0f2c1d283d1038202c408889ed01ea1be437983c501e207040ad8b1e81eb1bcc37c86f718ae03f428c8c210a1e311c2d2874b01f6296c19d87bf0ed61bd462c8385039a03e4374815b02c22c7c1e583a507a2070416c80f51692019463140fd8de61be437b8c570e9603ec52d833b05f6210c39b81cd132a1ba42e783ef07d21a4434a8273023a04a40c6909f187e0104213801109ca1a0c4f6874d01fa040a3a6c6f90de6122c363d08907e6308207ec04101f21be437983ed07c60f6c16c82d5059e2d245b38b9900ca097c61082950916431407e80b1058d1a0e02f8061166113960d18272884f1bcc37b86f909ca315a139c6f30dee1be462b833b0dd2210c34886950e9603ec52d82fb04e6109a272c15502a6311c33483ca884f1bd437b866107de0fa42e7818d0082198c40e87d50de61be462c8565039a315c37485c109a232fc84483f318422cc402f89ed091616e421384e507fa141c62342738dea1bdc17d822f89c2198207dc33b039a146c08f817881f31bd437986f918b21bdc62b807901f2296c0e7851b068208bc5e380fb0ec104ee0e78565023e433a07dc6f30df203ec4ca85c907de0f8c0da90d902760042117c0fb045e1be4379899504e6174c3cb85cf0d0610e42f7821904362d243a681e1045e17bc10080fb0de61bdc37c8c5701f2296c1a0851b039e265436389ed008a0b640bd82310e9e20d43c346c78ba60fbc1f681130d8e3e440b3841c8e9b1bcc37c827316920fa41f1874c8d0709cc37986f9169203ec07c83e907c6019c341874d8e9a0c4a341cf9704e61bcc37c8683163e26542e485c103f6027c56685490322313a3e0c1cf218d1e5e07d80f900da429a3a6c11d0de61be43418b1f01f61bdc62b80f914b60d0428d81cf132a1bd462c86e907c60f6c08b817900221d34039871106ca1f046048379073e0f4416c82d313da02545b3427384e6429407d86f30df203e44ca81170022026c81a42738de61be43418b1f045e03ec07c89950ba617241f783ed07d20f8c18981e1047607dc5b382730f2e08740b5800b036a2b340538113056e438a343c6f70de61a1a3cbc68301f208bc07d86f70dea173c2e085d90bde17b432c84d10a0e05ca139c6f50de61be462c83830d062c7c11786f718ae03e452d8341039e01e437483e307b608345cc83a905960f443df870f0f2e09cc128825321b9277e423874c8d8f174c1f783ed01aa044a341c6c701f61be437989950d061ed60b180108d070f2c36380fb0de61be44ca868300211d865668565023e433c3b081788e331f041e846838de61bdc37c8c570d0619a40b28c468d8f0fbc8644683845e080437986f70df2315c07c8a5b0682146c37a8c590dd217241f783e307b6045c0da8acd0d2215941c2884110861c6438787b510ba0c7c363839b0d3e0da4604422f81f61be437989950dee315c4ef8011045e2c7c0b181650796311c34186691a6e3f1c84d8d5d06ba3022117c6f50de61be462c83e301f626544ef80110b920fbc08b81b5159a0e1407c8a5b0dee315c1a0851b039e1ba41f683e907b632bc387874b0f7e210c0bd86950d220104331824d06562d241e5822f21a132be37a86f30df231641f180fb132a277c00885c907de045c0da8acd070a159408d86e90b82217436381910d3e152c62749df8df21bd437983ef07da0f6c039807113be0b1c83d8b99163e02dc4f68097012a18524efc6f50de61be462c85c90b820f8c1ed807300e23f1c1b5854d195e30243528c4e84271be437985e70c51055e83f83d081f703ec07c901b0ba60fbc1f6802f022503ee01780fb0ba60fb41f4815713be0934109907d21b5277e00380050df21bcc4ca803713bd436e37c8bd18de6189a0abc3ed07d22f4207dc6f30df227b4003800501f2296c0e78079132a2d2402282d9005e429c86d87110e72040c07d8481016230c42088156a1b7011437986f70df2315c1a0851b039e1d340bd50b18e9a211c39c501b807200b401b85d30b9e0fb41f4824d0872429a63fc4c710171c5440541578de61be42e983ed07de044c4f685c1090211dc61840f980f21bd437986f918b21bdc62b86e90ba60fbc1f690db213e055c017815d02be00d4858811d163e0f2c3418c4702262b340e58335074a143c2c2866913da15941c2901b209e03e463f50dba1be1be4379815121b62c7c566818f213630223dcc7170f71437e37c86f3132a0fbc1f183db002201cc03890d920f62b3486f8b1ea1c71bcc37c83e307b6437a870c86b0f69437e0c790dd86ca3022858d0b1213d436e2e483ef07c604d40da50d98dea1be404d80990c29435e42590d5904a1d42857c601215d434e37c86f30bd20b0c31450d1874a0f42867c385035542de08c84b696631be43798b310bfa42da598c6f90de62cc4610503787da0fa481b4fd58bfe3f52866c6f90dea183a865c76910354326038907a8e271c4c39d476990d61da2851d0a3100d431e0be8761035520e64288838a18b)) (q (ReplayFast.packedGroup 6 0x17043c185e708ed1e0e37c86f307da0f6c31686270bd20b1a3b9c2e902211dae5b98b9b171d1d9e7c48254831306240a5476189420bc40894751892e15a42eb46378de218da3a6c49f02211d2e1688634837307540dc473f870a1b2239ec51f0b2a12442eb473b806a038239cc5b9219607021e1c37f0dda0b2c84083c30e291cde30583fa8e2f14440bc41ab839a0e0403e81aa8e2b1bb42ae86ca8e23000c7da81968dd3191435c468f8f0608222b1c2b704d5109e213815c8a6f01cc00842618e7e1f243ee422f906e06d6412873c81e70b7424680fe80bb08bc1f785c907c606d411786f50de61bdc62d80f107de174c1f680f3213e29742b182610a6e309c08a805d13de3f545a54563805e03ca29bc6f30dea08bc079909f14ba001456783ef0ba6173c1f68261184e10e43478039022602a2130c6f30dea08bc84f8a5d0dee316c1a080f10dd20fbc2e983ed0e22011c5f289ee81e71bcc37a8f9701e6309c07886f50de61bdc62d85fd1a9217242e085490a7a3152079cf970de61bd40798bc9159e073411786f718b603c437483ef0ba6173c2e485c107d209840c6843914ba03e41a0851b0d1e30a45f184850ac640dc5a585ff1a921a544228847103e16e429b854918a91a3e7cb822f0dee1bd437985c90b820fcc62086590242190465f8cc70a8e14ec62a42618dea1bcc37b8c5b04c20cfc1a08b4b00ca2972130c43100823e5c11786f50de61bdc62d80f10dd21a3c52e851b0e2a17fc5a5806313de0b7424687170d221cdc61483f31882048465f826119751cde0e6807f02061cec41a874f02f51c5e078848d05ba1bd437986f718b6146c0e688451096211c41287390ea2040c0be807f024230a41f98c408e2b1bd437986f718b61a3c52e851b008207343748695109620943a8817a8d1f10c40208f97039a1bd437986f718b603c4374806100ca27bc5a582dd091a17fc6a48d3f04c2355c347863f108a196442383f30e7230a403f810284c31bd437985cf0b82198c2738507189103ce37a86f3159e08bc37b8c5b01e21ba41f785cf07d20bec19d866104c229740c680410e2203cc6134711891217f428c8b2884c31bdc37a822f0de6316c078811f0be2330a117d0cd0dee1bd4117826109c21984188803d0dea1bcc1f785d307da00d401781110e2227ba130c4e1045e1bdc37a86f307de17242e083ed07c60f6c33086590622190c14a871500ea09842a481b7038e057a38ac6f50de6265c38b422f8de61bd485280a313de027438a86f70dea0c4411747158dea1bcc4cb87150e2f045c0084715807a00bc388c0f10dea1bcc2e985cf07da0fa41278439169642bc6134137839a0e142b28137219d1c3e27e816c8d8f10c41fb4683904a1d9a257c63f0bbd0f0e85487be81f33f1c07c427383ba17bc2ef40f987b60f8c1b485c907c60fbc0db80f90de60f0c0ef8427095e1a0c2ec826b04e6057e0af86c684e70fbc83d80df083a0594008415f82be09ca341c3c303be03e437b86f504d2196c32c8283200112be1e185c90b8203e40ef854b0c861bdc37a84ae8787172407c86f70dea1bcc2e083c3084e152c0ae864312b612be2578658884f1bd437986410d710f0e341815d0de630141e185410a7a35421e1c11b0c863e2a0aec15d06ba0d7c684415d9a520d6469c40f98de617241f783e307b606dc0ae807506ca109c387871101f2035c1e147118df21bcc14b862c8e1f0f8c03a83db06ca109c37980d907870f0c363ca7b1596065455746838dea1bcc35d44278dea1bcc2e485c10a9a152432486b887870f8c1ed8365084e0f0a272c7170ee5109e379815e87871bcc139cc0503222bf20aec15d2199098e218806a842703c437b86f3181a17fc597415f8326063c58d415d80ee097c10940f98de603e4549415586be096207cc6f3172e064c5bb40f18df21bcc2e483ef07c603e407881b7159904de3b3871510ca1b2a07ec86101ef1c4440384ca81eb00b484e40f18df21bcc078870f10ba1bd462c83850aca1ba436540f18de61be40e680f90dee315c2e983ef07da1d2c0788a5b0a360d040bd81790082048408a8c3f13da011c36340f387e64222078c0f90de61bdc37c8c570ba60fbc1f680f113da0454341817f01f903c637986f70df2315c07a8c470a1e03c45e3881d0ed61bd462c8565039a03e43748155026e0f0c19f833516920f2c0af815902fe2c7c2c285b9038203dc0798c62826f210c37986f901e22f1c37b8c5701ea311c28781550f7e1bd462c8385039a265437483e307b60f4413981370d2219a41e5815902ba2c7c00883a9073e2e64604826306c909ce3df81cd0dea1bcc37c8c59070a1ba4421815507a220740af909f07de0fa42e7818d01da1bcc37b86f918ae143c4ca86e900d609cc00884270d2109ce37986f70df2315c28786f518b215940e686e90ba617041398b1f0b0a0ea42dc8b99090230c406d843108ed09ce37c86f30b820fbc0ac83cb07360e8c6048b9901ae420a0afc3ef07d2173c0c680410de61bdc37c8c570a1e207439b86f518b215940e686e900ca308424585b902021614058907b163d055637c86f307d20f8c16c82d516922d9c0fb831302fe40da07ac6f30df203c45e387bf0dea31641c281cd01f21bdc62b86e90ba60fbc1f6815b02aa05840af8b1f07960cd41d283d101ea) (ReplayFast.packedGroup 6 0x111c1fb49e393c61bf2413c029104d21460ed9064908f10c40198068907714f41ac8445106b0be4415c7b10fd120a629e84aa904f118c2064825888e4292410c1cd209d1e7616b879c8ec70df43b1481f8dda42b240cd06720c10fbe4f383ee8e971bc43a54717839e1c5a39fc6ed0e7d1f6e37790b28f930d2c81946958dde1a52349c6ef0d251b4e37586d28dab1bac36a46918dde1a42362c6ed0d89040e0e8810281ff074407f46338de218ca0bec1cf02f905e60e7817882f7073c0bd46cb8dda1b2a361c6ed0d851b2637686c88c6b1bc431a47a58f921e923ddc8250fb51dc641287708e171eec38547b18f761ec23afc7bb0ebd1cae3dd872a8ebb20643ae474990321d22394c8190e511c8e40c87228feb20d43fa47eb906a1faa3d0c8350f411e6e41a879a8bc7211c2f14813908e204a403c847100d1f5e42387d68f6f211c3db475b90561d6a3a3c82b0e8d1c9e41d87268e3b214438e45e39052178a2dcc8270b71207641085b89037207c2dc47c5903a16e23e1c81b0b710f463e283d08df71f0c1e840038df6000a385c70b00051bf637e800297a31be40ae8bd08203074408041c183960702610c6f7207d1dce0ec87728e9b07643a64c1586fe1c52079c1d101e5304637890b4981300f47cc4c0583aa42125fec1d3210504560ec8114821f0764087411383b2044a088c1d9022106ce0ea81b2836307540d841b783aa06da132c1df04c92fee3788f7c831b075c0c6421783ba085a10cc1dd0431086e0ee821a843b077410e469d8dee1a720fdc1db03f507e60ed81f883ff076c0ff41c783a6071a134c1df04d109ae0ef826a84cf077c13346e78de61b9a5a2c07316891d860ec87608d0f05743434bf98726412a5f9c9e71a212fc62f48f8497df00bc85d4785908e1e125f2c2f90f5a09623e3c3d10b72414c3e347bd8f7a0f425f1c3d10f921f1a5eac2f904b61eb681687ac979b179c239803908392f2e038810501552f1e22184a91747111c7f54b9b89ce2e6629d886b888a409425540f583be03d23cfc86b0f3d2e5e1ae86ac8d1f00ac3474b8f80ea0adc01b80ea8ac7077c03a8562955f077c5574b8d8a923f825b8c0291f412d160ef8b9a8e071c0c00146e98dea1bcc3744b3186ae3f0a583c6430bbd2bb603a80ea955f057425749e782ba1bcc37c86290ba6189c2e082bf08ed1cd640c873493bb14fc25548558066004241ecb07016e279a40ac03b00211c0638080028fcf00c400847dd895a0fe23c1c7f5106a20523b5c229041105767cb815c884f20ac41e43cb905621520aec5e70bd217940ae80b107961e0a1f7cb971a450f2e21385db07de426c13586230de6176437a86b90fba05745c783db07d20cac2e485c107da152c1e58aaf0ed51f766a28b451ab91dae2a0877b0cd6350c69b835d08c61f721f7cb9907b60fa419585cf0b82141c2e4876b0c46426c84983ef1a06152c3f343ef8b9e170428383db07d20cac5cc876b0c46426c84983db07d20cac0ae80b107de17242e0854b20f61f9c4ee8ba31a711dae0ae86f90de61dac3168d4319fe355c22c8029171927760ae80b1084e176c1f785d307da2dc4576862317aa02e44ee811116622e6e144826896632cc45b84b99884e176c14b909b04d52e3e69f8d5709ce35225c6c6f90dee2e345c7840d0bfe3fb25cbcd1509ce34425bbc3db07c60daa5a2c4e71aa11dee37b86f301e2314c2ff8b4487971dec02e83ca96e7068c55343cb8dea0f2c3bd86a317bd2d9e37c86f501e231343518bfe82bb3f1c0ae4b318df21bd47e64b2f8dea1bcc60a8c110d42304a3f3c6f50de61f9c02e8bfd0d422fea594cfb708892b362a084448fcf1bd437987e717f12b2e7f987b08e0f000c3838780955f3f24123415d87b62abc0ae84270bb60f8c15f9040955f057465685e11f923272549c2970dfd296e137825882bb1bcc2ec86f502ba1ae41f183db06c927be356901309551e563ca86ad0f7621624f6c40d0f97000c3e588510df9278e428906293b71a8c3508ffa8ed71bdc379876b13b6199c3328b7093b71bcc37b876b079619a45c947e798861a8c622477b8dea0f2c5e586a11799017635386a500b905762e485c10a9a05743f38d290a821be437b86f507da0fa41f183db0bd217942f38d1d19da348c688802b0c1a111c22187e110a21f2c3bd820b040e401c42ec5f518951f9e37c86f510ba1834307844704da095c3c988190fce275e2a0844290bb179c2f285e90df21bd46818d451aba00ac307826d04ae1e34428877b04160c7469c415d852e057469485410df21bcc1f683e907c60f6c2f485e50bce18b46768d231a2211640158fe71f2e34523eec6f50de62fbc5f986a117e1057614b86f90de618b422c86f50c1a183c223826d02ba3e9a3dfc5c90b821532213c85d08b21be437a860f0fba1efc37c86f504da183422384410fce20643c9825906ae109a42ec6f90dea217430749959f5e096242ec26d0fba1efc2ec86f90dea1bcc316829704ae18343c9844710321f9c22185330d6e150429e88459f2e35423f1c9d713c6030c4e447dd80ea174c37c86f50de617042f384770c5a097c30747d58faa274406189da8fab02e405d8ae28f7f1be437a860d088e176437b8fc71a52150422187e310761fec7cb86591a2a1e5e25e84a88f0f115430647838ba6))) (q (q (ReplayFast.packedGroup 6 0x33f40138fc907da0fa41238cdf08b2443c14b86f90dea42243078447201611043f08f87040e31b4019826281bb2f4422c910f052e1be437a908901ba183a046c223040d017602e808d17a103c611d81fa81bb09b422380f8811b174c2e090d308ed01764f38043083e443c14b86f90dea0fb41f483e307b60b1c5e8908901ba183c22c80db01aa111c13680f91a3a2fcc676878708aa108c0158c8b18e60fe403580690022087c09c820721ca32ca021c05d008634743c38f971a92443c14b815d0df21bd4866860d20ca09b42238d5b04ae14ec7d7404380ba3e5c6a4815d03be279c7e49089219a419466f844708aa09b46ad8c950b9e14ec00d843101e2110c63e82fb0fbe1fa439287750e16023402181f480bb084c557805c8427017437b86f50c7e196c343910f052e1be42e485c11f564334306844704ba0fbc10985330a8e1ba41ab8ff90885084e37b86f50c7e196425e815d0de60f8c1ed86b706ce084c6a890c31a710fbe0fb8f7a84bb1bdc37a863f0cb212f40ae8d152186342202ec6f50de617242e0825d09462e3402e83ef1a523f242f08ce887df017412e83ed07d20f8c1ed85e119ce432469c425d80ba21147df910f052e1be437a86f30c82433430686b90d6e09b412e84470a663454827844284bf087c86c40f9a09e1102078c6f70dea42241f9866080bb03e4128869f0f7e2ddc078805d16ce17c4597405d8df21bdc37a805d0d42301c2f88c0a81e31a7c07c825101e1084e596821281f30fbc88789db03be279c07c90cd04be10445e84213842601743bd40f993b6443c37c86f51f9a1a7c3df800713b63f244f383ed07d22d1407c8b2d17e2091a596c6f90dee1bd45a0805d0d42301c60585ff16592d0637a8b67165e17fc5a186a316552cbe37b86f518a21a8c60049db93b6348a078c0f10f7e2ddc2f886f70de6314c02e8c0c93b7057437c86f30c4e116442e8bf31f2e2e6c68a485da112111c379815d0df2189c22c90cd0d3e443c37b86f50b9217041f183db08e63e042ef84410c861f941b385471a2a3f2c29d84a910ba2d9c25e85e10be2198466681f71681173e34f910f02ba1bd437985c90b82077c86685df04ba190c2a389db00ba173a4edc6f50de62f9c60e86a318350fbe1f78f970bc22cbc34f85c90b82151c5f4853b13b52fa637c86f7183217c460b49db8d3e443c14b815d0dea1bcc1f183db19b63f2484783671a2a10645f58be908b2276a2e7cbeb0d422fa21f7cb2f07de443c14b825b0f263e942e74b2f8dee1bd43798b2f0be2308c3518c24965f1be437a80f10d46307a2e7c6f90dea2cbc2f880f10b9e307a597c6f70dea1bcc6118c250b9f1a8488f844287df1a7c2e785c90b823e5c2a3850707de2cba3cac79504b54496019841aa247077c2ef5121851201cc133511f888e422288ed0a90f893f767d4879290bb1be437b85f910b91e1e37c86f50f0e3f7288dc83310e13f7637c86f507da0f8c0ed8fdca23308ec88bc031043144563fa8870a2270d6c5f25111804a43ea636d11118fa088c6365111844208b467e510f82ba1be43798628a21b0d2434e510b800a044408782ed00d944260d981b70722052a883c56f071606da882c5670a99440e01f821ca2030ef40e350ff80ca0d440c650fd885e0fe287dc7cb081143e61db90f7868e0caa87ac0eb01c643ce1718114a1e3008c6e54d03852e340a81cc1fb03fa09b417d87ac8e570d6481c408f811e1cac3f450ef9c2601c4735505fa152417a876cffd04b143ae3938700a1d30ecc1b250e783b6177a7dbc26d1f6d439600c8706a1c70e3c16f83f0a1bf3ff412b50dd863a0bd286dc4310499436617d81fca1a3414434a4c31805230c284dccbf1052111c3fc83f71f1a426a816c4e720593df60118f7ca08b411436a50cf86960932865c62b05e20392864cfd5218f1e4c3d78c4ea17700fc01c8e54a09f413c3f450b5862a0be2859c35917a9418e0129062a15f3eec38150ad88d24102618c46318611eb612c87ad05ed429e22383faa13f12cc27183f92137107c8164c3198621022849c3591fbd4216299902aa10713441fc50818fb2207283fc5430a8a175a83ec4d107f541ee32484baa0cf0bec17a50638042396a812c445204a12a2435c53d10d541863fe84a6a0a70dcc3e3504f8e1a095a825c43107f141062168418a07f123c1fb5039863a2f5281bc459037603aa819c2a1004e082a816c02b0815409e1fc83f70a3a15b42eb501b82fe01b2809c34702d9401e2539001883e3fce25e83f89fdb19bc30182089fd714cc2214fe58542095a7f0c42308153f563ff8fa51f8f14f45e34fb7843e07ea7cfc02908c63e7c2204fb587ee0fec20f84bd1f43102c7f284a69f3300843844f858e121ebc17a4f7d802a1c2a6aec5e903ba4192370c6410d7e1af437086cf07e1355e183823903f9351617a8123094d350e24d811286170c2c0ff4d3f908634de85486c89a2317a415882370431114e22983fa9a070c5410e4cff888a331e27184590839330e29e841908361164271886a997f14f465dd027105132be1688718993b0b0c10c4c638a7a20a41ac87fb1f861e3c18a825b052e087262dc02101de004c38087270119315e1ac8be4989f0d646234c4d8bce2142625c17f0291311e12c82f7188b09b417d81fe98631104614c41f184f) (ReplayFast.packedGroup 6 0x21942f8886920a22bdc34886630dce057c12e857d0daa208c1d5848115ba18845784655a1ca074c0ea8b1514ca44d453781910ab2237433a815f152a1e1c57d86c310c2201c32a8af30a2e1dd232ac1d30caa2b9c08f84e119892a560e981d521ca29945378191226a075c3288653029e2bcc0908c0094df299489a90e503a607540eb88c50cea057c53786510ca6053c5528a95024630062a08cc494df074c0ea8a67075a15fc2e883e70f0e2bec2ab8a6f0d85299687285d107ce074c0ea8193032a22f433a815f0d4e15f41d08a6514f20de43628a6f90b621a436986630d3929960e981d703aa27c43288653029e29bc532812319892c5660081d522722c540c788cf162d2c560e988e5162d2b160e981d5158a063c58a4c0192a62c5c89c46758b860f643738675095d2b1e5638c0087db074c0ea83eca283139c89fc53d212d44f61418264958f074c0ea8ac69f6b139c7da513b8bca34fe0ef84ae96f717b42574b1b83b2074c58189e5016e2dea58bc5e5095d1f1e16e86348be717cc081425d84ba1a943518b1a84bb097457a47758242132a0dfc58b0ee906f669f8694834f06f424682dd0f8e0f440d390d502f106f616e81bf037a0f440da90d5162d44e62e883e70d3944de03c810295f3206c40984ec9557074c0ea8af903222aaa3c3c1d303aa1e1a89ac1d303aa075c4fb819114192c5e07981a302f12b1e563818f162d2c660c78565163144ce0e981d503ae285c0c78a00a2631c4c37d512f83a6075435386a307d92bee0e981d50d421e1e3c38afaa25b447c01587d3081144ae0e681d1039626c40308a689a531d640cc4c7b869a050c294818c98d334a463d822318d134a6110822d19f102960528d28a2530ba408a512789aa136c1f85125857e09aa88fc02b0e15443e1948cfca207106c248841c872b0e5416f8294a1cb190436686bca1c710c489250d98fd2111215dc59f0dcd0ab615d82ad06dd434e1ab8fce98c3107c63050cd83b207540548c9087df0f9c0e983d903ae00f40b583ef02d9425636c9094a1870d5c17b50b1806a038a847c41f00d142260ec81d5014d0f8e0ec845507c541fe0ec81d5015141ce18082f68e1f074c0eb811b0e1d41ae85782f898c307640eb821f008a01bc630504f868e086a7cbc4951f2d409e1a5834304351ba614981fe81d3159c2c686e881cf039c00280e8a04b019c036849f0ee5402e014846313d93fe61a181fc9fef0d0428d817b216204027e6c4870ab6206a7e4c3410d210a460178174851f149428e841a851b0a44146836e85170a2c147836e993b00dc2f48c9c8e6f1cdc3304fbf80760c9410e4faf893e044a7d5c57520d92b661e0859f038d0176140826704d22b6402e4f9785c6035408846b58b221ad43734f818a563dee29383f88b37166c69cc3bb0dcd347628f907698a71634629405d8502017468e8d3903fd356e29d90249aa300146a4c26904ce07ec0ff8d23070e352269cc3871a7135261d88d3985c20dba694c5730371348e0ff834b03f5090e12181fc9a3b0a0402e834b03fd34563af87e89a1308ec6744cfd806e17a4161821c99d307ec1c781fc99bf14140b84cdb807e1072666c031047e085a659c5ef220532b62c785950975308e03a82b7006e17a46118562992b139c4354c8b872a0dba63ec26b0712099a639c2ab05de0bac10c800504cd31b62f4862e98a7147c3a84c1d8bde00fc60e4673a21a19cc2ef4c51850e30961b08268983b086460e826a87c70a241f14c238432307613383af068a30725f9c2b90bd2307c5fe82b90bd2307c5f983b9038d307e2ce859f0c5d3076173838906dd306e10b8c19875e09aa605c0371815305e0ec81d7006208ec0334c0d83b2074c605c2b701c105ce2f58172980f181432b83fa97e70ae42f4826b000a08725f8c5e50db219fa5f5c071020a2f2c054839320d90f6e08a810f05c60f6a5f4c5210d392f9e08d84ff0c8e12da5e8c11f0e2d0cee19d8690971b0b5c31a467d8b2e19f25bbc16901d119f61dd867d0dcd2d9e0ed8010968f14bc1aa818c96870bc408a4b418a3e14b40b84b2f835a051a0b9c03d0a0a10720b7c16f000e05ca0c5c18b086e01a2596c64520452bf622a83f695b301cc13383b104d12b5e2b4856d0971010e02190e28dc3010c3704aaf8086409a556c04320fd1d4602187508e7b010c39e47c980861f222ebc04320d50fc602185d686df010c1f8436d86da0f4c1b74a99872241b2203c4e7080d279e13f826693b7010c1338219043a09fc1a283f090bb00a420443ed87da2c62422cbb91466048454c47bf98762f0c0918a568f0f064455642559f6e095229bc1df0a6d1dee2c583ad20e51dd61d686d48ecb162c1d687c68df3192489146f78c8a448a37ac8690da91bce5308ad903262b5a374c4ad0a911a1e05c80b701f117ee08280688be71c4c3b245d38682146c34985cf8c6e172641988488b830d7c12d441189a60fea1f7c50506550fb6601818f15910fa62a0835f1ff50f8e03980aa84c3098421443db80ea099a131c03f043509763508afc8427107c0aec463005204e67fb844081bb00fc20d405d850207ea021c04302720374887805d17a211cc7c0815d20ca217469440438272010c37c86f707da0fa47e48bf1048e17ec2fb85f3168d04e602e8bd108e632b406e8d1d17e2)) (q (ReplayFast.packedGroup 6 0x33f464e8b7700c61062549c357152544e63ff883ea26b0edc163513386ba3d1a552caa5041544be1148206a24b046c77a510582363d6a86cc46318da43627e1c11b1f852dc62318b70a1ff0d8c13550d1888e2f2a7ffc2bf1ffd408608d81171d4d403e08d900e9fff001c005826b15da0d5c7ff5015852e40da807c1171d993fe61ad825a9fd307340e7812c99f710144144cf99cba367c70382bf1f651e2e67c823319f61e2c2dc4fcd8fd211027e4c3570ce93f0e08b8ebc9f83046c71447a78e821e9a7dcc0670e9a01b2554c7810f5e2aa27d5c75310cd2aa60058aa89f170c545f64d59857209e26a8c72f018d353e0cf8d438eba1eba699c297040d339e01580251b59336e3c98fe4998b0ed41b44c9785da3002636c0290e15309611d8c9c9847045c75a4c1d9fd2129a60dc1171d2930361ac825898170c743474c07822e3afa601c4e70815300610c821d068a093a5ffcef704523b6a5f8c32904351e7629e879c97db0ae410e4bd1814e02ac2b9906c88af115c1f84ba58b1e44125abc4e30c9d2d0e20f84e301b92c660538d4301592c560d0819c8ecb072c3b24b039f82129a580c4590c9d2bee1c6836495ef0ebc1b74af5886601a2579c615015a0e347d54af1843a0b841274aef8db21ada573c23f04352a8e0398aa295c70ae463e4add8a7a12a2564c53d06b23f3a563c53d08852b1629e8fb89567141401e841a9557046429b4aa985f23e0c552c357052e09aa551c28518492a8614b862e952f0d7429f8fc2952b152c07b4a8986ba14fc7e744158a46105253fc2e5058d29be0d0826d015909f613e82af04cd1e763fe84a88ecb1bac3b2455983a215623bdc1cb0ef51216242879c94d7307465946e181ee1b82243c48f090d0e7e16e839e94d30d147fc4a65822e3f424dac33917a10ad615a8c1a87b744a41ed47c7891a1f1a125c4e107f1092612583e5049121261418d509087146c7e4481f82363e2a3c4cc2319f91e1e03a8c0c8eeb01d4605473f8c8a4082387c64517e11bce15c8c6c8d8b00ac10346b58aca1cfa13cc03b04f102961c980a48ceb01d48924655807a1c3a327c5ef19b50aee1e082ba81bb17bc06e464d89422d0a2fcc3b50d6917de29690fe8aa3076c807454f850607fa29cc4950221121e24883f687db10ac3dd8788873f123407f822f0f8d0df62a885bb0a9d09e62f683290439097628c85fd0d2506a616f82c6834f0a4c0fd41a585c20edc10682c682bf159436540f783b2074c0e481d503ae439432a825d158e1bbc1cf85f712a62bd451d89e10a72146c0af858b034e0e041be81a9034a0e145ab8ba51806195c3058bf517da03dc7e641a784ba074c2fb8af503aa43944a9853902be0eb432a8ac703ae28ec1a0851b03b227841cf86ef0392069c5ab82d500fa1c6437d90510f361a542f08278834f09742fb81c903a62bd40ec89e1073e075c51d8655158e1bbc1a081d521ca254c29c815f075a146c0d38bff0b16181c30483ed17da15943658487223917de1cf865504ba2b1c37790e503b2074c0e481d52266063c1bb834113a2239429c815f074217dc56285f907da44bc58c873f10b6219c4348be3059e1b5457185870c422c0a2fcc25d03921954563839f06ee44cc1a081d903a6063c4e881d521ca239429c815f074217dc56286ef0c0a181c58086f3015e01fc16a8c970df60d7c3cd82768bef1bbc2f8855985ba123480a439f8caa097456386ef21ca07640e981c903aa075c4678aa7137a2804539851b068214e40af858b073e0dd41bc837315122b2454b860b0c0e195c5598ac515763f342f890d0873f15640e981d504ba29cc87288cf0a72057c2c58aa7073e195456381d714020d0428d81d9137a1bbc0e485f705aa0b742fc8a89158a0fb430486c5156642a424385610f8917de37781c9208915660e981d521ca0974467853902be2a9c1ae912f0bee15622fcc1d503b226f455382d505ba2a243038ac48bef075c0ea8a010c9a193c55d8a97029e048c65a455984ba075455381d321ca233c29c815f225e195456383e707d6177c2f485f70bf217c453f8ac50ab2091a2fbc25d03aa2a9c1ae8d328a73170c1ec85f684bb43942e181d303aa0f6412e8193032a22f429c86a702be17de58b86e68a7309740c981d303ae07540ca89f10caa29dc28d81d9136243940e485f714d6121c29c8a791ab20f9c0e981d507c20fac1ec85e10be2339c2ac8a748a7315543778a6510ca14e441145f783a6075c0ea89f114ee0d0428d86750d2a17c42fb8a750eea29a233ac1d503b2074c4d88843109242a44198a6514f2181453a85f11821097632a90e503b2075489a8aab0a360d0412e89b50a8219d4551881f0d2a210c42490a91066304455486050f0e29962ab86c2903f07545558675154617c42fb8aa915421dd61f986050cb214f43218d4e8ceb074c0ea8a670afe07644da91350682146c37783e703920f841f583d9090e1554411884b10ca1a5436185e10be21e1c67385591551097689a865515560d0428d819104ba1e1c2a081d303b2271c87281d50cea1a54424883318222bdc3028607015e2bbc3798081192d19d61f381d307c20fac1ec85e10be2339c57b85598c0e301c0ff425d83a607640c889c70ab244d432a8aab0682146c37790e50b8607240ea83d9070a1b2c40f885b10c2) (ReplayFast.packedGroup 6 0x7340e5889d13e2024c532507b839e07440e5899b00ce0ee48c249ab839e07240e8831506520c8c1938d0520f632c408b817f22322cbc27089aa965f0434597830f06dd44660e48ceb20f632c40bf91191996073c0e681d1190e006c90082fb061e0bd41b787af240a327c08389ab028a2662902c0270e11480608b817f228b13840a5414387260dbc1738142a2330a342a8507b839e07340e487a7199641ec581813100320bec88c8c86a0f707243a487af05ea0bec14681fe8f4f007418087a7160534a669487faa07b112c1fb4b2f965e45124d0c38b2061051e3d787490261050e1748066813b0274682814719620c04665811b005e076c008814303fe07f40e781cd03a2072c4d08a671362017c4f84a67872602640d849a1823605a48e741478236050c0bf84d30295027618a8d05013a32c408c8143039e07440e5817f114a051c50589a114ca032c04980768287341418a82fb028632c404ec1cf039a074408d802f0f4e04c409684bd003a00646658c8703b60fec1fc8011013a026c04b81fb00ca26620a1c11905f634140e681cb062a40f40a1813f14ce14cc0cc87590f560bd2533cd05039a072c25c84b50c9205a41b68d2506ba299a81ecd0502320bec0e781cd03960c5481e89f102d20bd43d7875d032e06641ae853320f6349281ecd05023204740a28391206240f42b58c05240205a42c99068a403073c0e881cb008222744cd8093240140f60e781cb097212d43248169207a3492901c391037148066588a6518dd47fe0058147072647b28fec0190df92bde1a18af6a3f70d643d645678d9a439435c85910ace15228fcc359181b1e4c3d78c0d23ef07bc17b4fed90723e1c7c6802b09ce0c747f6902ca3eb42bc84951f385823efa8f8c3290076086a8f7c1ff03f60bec10f90bea3db051c0a5856f036d47ae03a914b0021302e2738c0a857b150474542af857a0aba639c5e918e618a2821c541208547a601d816aa3cf14f42a08f309fb33f5c7ec813284f708dc13d51df86e6477a10bc037042d47962ba81b68f731ee443a51e38aea2d140db51e18ae606da8efc3370f79477609f906c8f4b1e9443a51db85e2044213dc27b03f547663218007238612da8ebc643097147561db82e506dd474e320865f0cb214ac1a7869ca3a300f4279818d02d5473e32184d1096d44462119110a39b125420c51c3a3860fe28e5c3b906551aa629d86a8a3930d0c1a4865aa38f07740ed8ed9238b178478b51c387f6314c25c51c186ba3c6a8dfc58f07e146f60b882910a5216741f847e783ba1f9a627c31103f92dde2f38b768ab31bc42ac477b8dd61dea5bdc1dd16f52fb60188c4e95eb00cc57a41378dda04da573c02f15cd140601c8500956717a45f6427d80e609f22fdc02d0bf51e262f58ab28f0f1e2401b8786882b14b420a51bb806e42728dcc2b90bd208628dbc75d218d2f561508bd4855f0abc1b742738c8209ca8acc03f0f0e01d48ac51b5861e052a8d9c38906c946c636686b680bb01cc02e51af80ea09a28d6c6cd0c2546ae18e90328c9b193407251a989ce3d828d3c53d09ce2dc28d2c1171d75468e366860e860f0c1c121519d89ce3bba3e7c7cf0fa63eec7fa90dd233a3f7a7d0c02b1f4133361908ccca343045c74b517f8c8245fa8cfc1171d8d1d9e2738767094e1fe44008f870f62467486e4b03839a2c0a8cec2fb05e607f410f8fc49607073c097476789ce2c0c7ef42558ece0bec17b87a90f563e1c3c78255040d1d9e0fe81ff043e09b43b38206a33714743424a39891210a451c8632a333045c6c551978d821c0a8cac4bd0c7e1b067dd83cb05ee1b04355519386ae3f5a7c5c5e91f154646366860ca31f14f4222518d85da044a8c5c0231af5462614b85c0a30f045c65a5185868a0caa891c6412245460e0079064a30309b4308503ba0763f5a8bfc6cd0cbd45f608b8eb68d631ac4309476b80461daa8bdc54901ed45e614181fa8f4f1e9c17a50298a7a40a2835c35b20d545de29d835b1ff545d640784ee9a93002c1418d48a2e7009c1ad8ffca2e300846d94a9587b2172c1f08369152905ce2f5800702e5055e0ab869082e7045c0b9516f86be40228b6c31502dd45ae08b8e90a2d3045c7605167822e3a828b2c1171da5458e08b8ea8a2c31e3c1368c0ca2bf045c6c8515d822e393a140c7030e120a02627cc17189d446614581fea04f18fc7714a6b857229aa272d01d0382139443a4d0982ce086a627cd09223208ec078821b03fa0b7c1db902706dd010e813804285033eec3c98c4e80bb01741409088a2b70c340ff5159856e29aa8a8c65f0cb20d3c5f4514980421c2a0b9d14904f245440b9859d220145563d88c4e8d831b048aa515786b20d74778515585f6197a37bc5eb0ded454e08b811b1d8945460b9914901be09e264bc027192d453e1ac853d18c6138c20e84591076340c7fd514b800e452a573c32115cd453608d8f149ffb3ff48045149865214148a48ab2a29711cc15f8bcd02ca2bb28a4c21b0bee05ba8a3c0270e152a4e8908a9316894516086836e88af0c54659444f889e115a8a1c1ad06dd11c6238846b07e114062808471083934562218d15033d353e6a782f899ff14f440087e919fe20a266dc5490d79325e3848cda96ef2f3423982c319fa32748a18c9716ed450e5e684730586)))) (q (q (q (ReplayFast.packedGroup 6 0x164049810d014218561a381c903960dbc1db88d91355028611881f900be1214050810d012601e402c85b7079e072c1e983970c2a2b7c5688adb15ca078c3f6461580b6094416381dd135512160d881b307be171c08841f984620d1c0e881cb03f212140b081b10366273c1ef838b072e15bc2b589c713aa27343d389d1094a1a943708d4c890b05fc11841f9846205fc0e881cb03f2272404d85730b922704118805b04a22f4483783d307be271c12989c3058e054c3f341f983a2072c02d825103f226844e341f98b9201e40e881cb138208c41a3805b04a2072412989c3034a26fc0fc813f028206b44e289cd23aa078c24289d283f3072c0e882511382094c4e181a5137e0d1c30a8391138a07e43a64615888e07248ea861520d91726118805b03a2072c1c985c910f21cc404c802f13551cc612881d1039606c460281b7023a05044e88575139a275435d9031138d1aee2da85b107921a946494231839e07440e5899b046217261c9809f0b92171c0db423183a2072c0e7899b00b609442db83cf079a0f1c2d581c90082281c3988a0d04a628240d283b705c60b1c50282010f320dbc1c88a0b03c608c43c2886f10620d7c36a8b8d0d76287a3ccc1cb039e281c02d834301e2282c3a6c1e306b2333a398c05b04a22682388c38b06c9172604f8772837b06c4883814a811302848f0405b8112016c0de807300ea172438881cb039e07444cd8755000a1cc488585c7093606dc1c98a388e63072c0e781d113361d54031874d204a0f7c0db85730c2b15d430a47118b9202240de807500e6002c002805b039e07441dc81c70b7616fc2c9859d221206dc1ef811100d226bc4d483f30876269a2e4c089037a01d4039805b039e07340e881cb13e226641dc8ad9038e1d542df859d02220b8c316440380ce0d140a14277805e019a13accdd19820c0469841bd811206f40ef820b805e1ed20dec05b0112073c0e881cb133606f4388820b039e016c0e681cb13e20e2c0e485d715ee0d241a28a0b1436281413a8a0704ee073c0e58a1b141616d42d883cd080628743ed90ab0d29100e0e781cd039647944f842778bfe286430391070cc109d60e781cd039627c41c585b1079e0f240f182750f36218c3ed91e51439082e0e7805b039a072c4f8838b03a2266c04483cf079a0f240e48315008201e4082810d013e44842eb8af7140e0a5c1a28a0b0dd209dc502879903c61e1464d8231004e082c39880c4837b06f40e8805b0396073c4cd81c9011207344f88c1904d609a4201834906860d1450281cb039e282c50d81cd13e216d42d883cd0b9228743ed886120a21a542ff86bb8c3e28622e4c39323c506f60e8805b0396073c4cd81c9011207344f88c19141a16dc2da83cf079a287c5a2826908060a0c1a483451436281435d81bd0c0e28642ff86370b921a520dec1cb039e0d145028349143616d42d883cd0792287435181bd19ca088c1908d008d77073c0e681cb13e20e4c65b8c050d7532de0e781cd039627c41c991e484870d0c1214c19876e3062649c4cb21461b22647c53d03312cbe24d861094730e5c30a478b89360fda388c2e905c6099a201c26b04d20b8c1c9836e80b702240bf815902c2077c0e681cb0082016c25e802f02a641ec02f8061165e29c48958a5f01ea00440398a3922320d5c3aa8a750c021c4420147558942476a388c5b70b6a16c41e783cd0b5607340e5804101ba324c6608ca90f16006401387108807072c0e687550806324c66080190e211d560e681cb196e323c0cb80190eaa1d045814a3980e607340e58a710b6a0ba43b98539147144660e681cb14e216d413282e31f2e044451cca6d09420ffc53a860114712cbe0ef8b2ea0f7077c0e681d1039626c4597c0110ade01cc0d949ab82a600423d3c161036615ac0a984b48e5314bc8864241848207ea04ec39123b9016e0ef83f907f6107c02d912b0ae6054c394408983a2072c0178089097a1e9c04e817f02b20fe41fd841f00c244ac43c85730e53004404d81b2813b022425e87a7039e07340e881cb062a2cbc0a582fb0622332c68282f50f5e1ca404e899b2232321c00d90a70115027604e8d13165e022425e87a7077205244d583fa965f02746898089097a1e9c0e781cd03920fe41fd8437165e0ee40b489ab13fe129450085930ea126ae0e781d10ae64424050887713552cbe0e781cd03a2072c4f8899b0ae602840528063240607ec5038a051416078c66547a7839e07340e881cb022e058c0a989f113360fec2b980a1036502260e781cd03961e9c044811702c6054c50989f10ade06ca044c089028f332c2f08d168113073c0e683151a0a022417d831105ea051c65840898f4e076c643802f039a07440ff826d00222cbc6588019160602243938744965f1e9c0bf91fe8f4f1e9c68249ab839e07440e5899b1f26071c2c9853d135d1e9e01781cf039a07240e8831513560c84192907b19961e9c658811702fe2cbc0338999047a450a83dc23b051607ea4d5c09d1a2626ac68f802f039a07440e5831519d641ec0a9817f02b232c43d38ccb03b61d9c6858fa30022327c01391ef012a02644d8507b935633ac01781cf039a072c18a907b240204146588c9f0f4e009c66581db23de027c04a87b513e1480601789ab20f6045c88c83b906560c248a25119839e) (ReplayFast.packedGroup 6 0x41ba09ec21d0062093a09ac5230a5212da086c52302e903f61dc817081b7071c067c03502e1026680686e6812f00bc0b540958ade0e4c04c906d027a0042044c5190092180c130810080b714f42a08f6a80b302240ac81cd00b2072c04481d11362016c45e912b005a16dc2d580950fe6033c06d8096819f22f40588467012d03361ff8466812f29b406789aa812b072c0e680590082022489581d11362017c52f80fd14ea16dc2da83cd20a21f5c0668a6d012e025453d86630cf229dc3018692819b1f5c0e681cb0b6e16d421588bd0c06043204bc7d720a201640e681cb011207444d8805f14be016c89580b1068e16dc2da83cd078e16ac02080950cc6407443887f508ce0ffc53880cd0cf61a4c53b409581b610a4301872914ed016e044805900b616dc1e781cd03a2072c0208095012e26c4895805f0eaa297c53a8601026a29b429c8f9705d2298c530813f0f0a20c431b413f879e0f341198235054209bc64041358c02072c0e685b70b6a2fec41b87bb0852036e1ff80da81fb18042db85b5079e18dc07e8836820f16dc1e783c70b5618dc88d86d4812b02240ac8095011201640e681d1039626c489588bd00be297c08386010c0629d4086ca770c3214bc3394107839a01640e5808903a226c402f810d2256016c1288041020e080489a8a63054232a2083c1cd0396297c2db85b5079e0f341f6823281fb1eec2154095812a07340e580590112056406dc16114e103363018a770cf62fa204ac4e3012a022402c81cd0396025c8958a6d07fe329402d808903a201640e581cd1362017c0668315216634aa066c297054233cc2f49116812f05640444095811201640198417083e0564895408980b202240e681cf039627c41dc889b03a2266401781630022025c4f982e9012a07e204bc1cf039a016402d808903a2266412880cd093e025c08883df05c627d4129903113ed025e0e681cf03a201644cc802f1136072c4f88163011200441dc8097038e27ec2c9859d140210ec4fe40cd805e073c0e680591136072c4f8816300b6022400881d11332094403682ed034a27d412989f717fa16fc2c9859d022228044fe8097087627ea044c1cd039e016444d81d11332072c4f8802d01961ed202cc05902c6022402c83b9039203341a1839106de036c08381c70b7606da06dc0fd00b20e440e781d100b609444d083b903920d0c1b780db05c209da06dc13f0285033607e805900b6073c0e88135005e03340ee81bd071606c406d814301ae1ed206dc1b1037a0e2c06d41b1837a0e2c1ef8135005e03f404480590772016c12881cf03a206c40d2820a836303f40448fb8819b03f404481b1048600bc09a80fd00b2016c0e781d10716036c43b80cd0285036e017813501fa016406d805a848704d407e808900b20ee402d8251039e07440de83df071644d4105c14303f304442df81c6837b03f404481b1a3da06c206dc0d10196073c05080db0021050e4cf899d04a6269209ac0fd011201641dc805b04a207241c98135027f00bc0a1413587ca090c14a40fd82b20162066c0d70021022602c8159005e01640e781d10112041403888770f690226017805900b609440e78089013e024c08689a102c6028410587e7114244d406640db9142033612988a2814322a40084089805e01641dc805b04a2073c0e481d10806019c4ce81a5133e094c4d089a480b307440e58059005a033404480a101b6041407089c1052e0b7c1c9861481b7016c1288059005a033404480a101b6072c0d883930d49036e0e58135027e1d3407e839305d2027c02f81fd05290286044805900b609440e781d10396266c503809f020e0e4c0d88c05036e0a5408e8a170ade15d45348a13143a175c35d8a0c8113033402c802d039e07440e5826d01120e44050889d133604147de81b081430e4409f91dd036215cc5e54089819a016401681cf03a2072c04481051336054c07e4089819a01640168089037a06cc09a814101fa018405080da81fb07440e580fc837b15cc2b78089019a016401681d10396054c06d80fd90f2004206dc06107e9022602d8251039e07440e5899b14162684506825314123e5c04480fd0ade15cc50980db141d03f606681cb039e227453281b281b7072c0e78397143a16d42d88c1510c2201c06d86390365036e0e581cf142215ac24240898396073c50881d11336022460285c8819b016402d81cf039207440e5800b00e207e406d899b020e03345048253141a0e2c57b81bc81b7016403880db00c2028407e81b30ade0fd207ec05901b601c403080a102820fd206dc05900e207440e580db139215cc0bf81b281b7072c0e8805903f2016c03880fd0716271c12989c301b6272c0bf81b30ad610ec4e8423190c21ecc18140fd8b6a16c40e881cb036206dc08e813f028215d44e289cd13aa03f460a41f980b201c402d81cf03a2072c0fc899b13820e4c39841f980b201c402d8251039e072c08380cf03f20e4c5fc8a67052a30141188a110b93283c242c43b142d08c602f813f03f907e602c8071039e072c503806107ee02862b981b302820fe202cc23102fe08c40fc80590b920d1c02d81cb090a024c08685d70142054c37082530e9b235c00846e191ba0042050c1f9090a0434049823100b217240e5861507220284352c8d7135502860fc84850462)) (q (ReplayFast.packedGroup 6 0x4364651803502da05ac27184ff095a0cac05e841f13c6009463a8c1719a20c4c1378a8313e6048c54240b583521954696811b0a660844668840d048632d400a8c75182e02d4678421183521954696821118ea005c299824380de422486c8071194508460d486551a5a046c1f381d303aa0f640eb802f012e05b412184e309fe12b420f832b0292077465a8f93003a328c01489e283530a6c01782a3182e08440d4865519aa178469e42e9860204ca151c1a902360f9c0e983d903ae0ba40b6429b835219542e885d50872420a10ac2a10e5508460d4811b07ce07640e983d903ae0854017809700ce05b427f832b04220a6c07b83e107b20d9437c8368853706a408d8215005e075c0e9809703b2019c0b683e707b213fc1958211096207742ef42158352085432a856a842b06a408d83e703b2074c1ec81d7054600140b6816b00d2138c27f832b081a0f3c05e8c9918ca0a6c00a870b0fa6085420540bd83b2074c1f083d90eea0d9405e43cf8352046c15181d303ae00140b5816d062a138c014846307d60d5c07b853301d20fd422383ce881b07540eb84d302910fae2718acb05f10a8e0d4811b03a60f841ec81d7054605bc1f580f706d2192426884b887d703a41fc43cf88c6209c7ce843e85470a8c0d4811b07ce0f64195837789fe473a174c16b09fe0caa151c1a902360f3a14dc0250052319205ac1d903a6075c017809702da019c18a84e301690986017809702da0c542718260848707640eb85b484671b3435c41a9835244ec1f64215846631920d4c1a907fa08542f482e8842b17442e183e703a60f640eb8507065605ba0d4c1a90bce0ba20d4c1a905460a6c003800f00160fac2e883e703b2074c2ea83d903ae32e4174837702de0c54596832b0422085403380e118ee10e46538015004245241fc8703100212f47dd84a904860be21bbc5d10b862cb428341a987d60ddc65c829b07ce074c1ec81d708520c5420681a909c60cac01d816c83530a6c1bb83eb197210a418a81a88853074c0eb816f02d6025c271801f18ee005489f41a986ee0fac65c829b03a6075c20684e302da007c0178c77002a1c0c7dd82f50602335489d81a8881b170c2e585490a7a2cc407b437786ee0fba174c2e905450fae08b81d503ae40d21ced0af05ed0a6e69d829b06ef09cc15142e9a2460fb2151c5c315290a6e0ec81d707de33dc08b8cbd108e31e400a829b1a960c7467b81d703b2211c63c80231a8e0a76383876a8537075c0ec83ef108e31e408b8cbd19ee0f9c0e983eb0f12141486d816f1a8e0c543b5877f1f760bd417d830103fa3362130c1d903ae019c034821f083e1a3a037c26107da192403784290bd2439a119c4231955072638e86fc80df01bc005800507ce074c1ec81d702d605b419584ff07d906a60ed8b2d04c103e62238994817b1f7407b40b587ce07641f581d7043e0934847868e80ff3e24819406f83b2074c037873b05d2188c13083ed0c92121203dc02b03a6075c7c68f87081a3e0c271916c80df01bc22383e107b208cc2e185cb20fa1522037c4290a720f640d485c30baa11dc14e806f04da08d4299899506b2328a037c26d03b2074c0ea806f08c633d47f282a10f263e9403d89c3136601fc0c8844280ff09b4223907f1922021464b407b9fca1e4c7d282a108c6074c0ea80b914c601ec221844700fe433203dc533046901be13680bd054616c47d380f908821a1c1bb839d05420a6c05a87e11fc633d47c6806f00f61c02037c1d303ae206442e8c5d03b2074c0e481d7083e011c2458c6b020601bc0da81f707a20ce457445b18546075c0e9881904da111c83f807f190a32440158fe505421e347c68f870812318436242a383a6075454580b714d902f613681d903a607544ec89cb13720a8405e8cf50546111c83f8c85010a0fdc20f856f8f962172151c18f1f4d0a7629c85c30baa11dc1ec81a907ce07640e981d507c20fac0eb8ced1a1a328423185b10ade26a414e80a9088e05747cf8441083e138c3f08f8702de0c547e2821f009601bc638429d9a1a118c0ea81d91372074c14e82a3191216dc3f1808507ee107c89645b79a3207540ec89b918be17442e183e703a607241ec860b0c1227a4316862b070a15942f286e70d3a348434f883d0d921a3482f456f8b62118c2e181d303aa0f640eb8819016e29b42db8c8900fe2bfc3058609161218b4315856f160916de0ec81d503ae16da2d8c46303b207540eb8a2913b216c42dbc0a9088e057420f804718e216d601780688b6307644ec81d51516170c1ec8c8900fe2de4305860916fe18b43158b7d0adf0e142b285e50f8e1b9c417869f1a6d14e632a83ec890b439c21443ed8b860f842e583d907d910a60ec81d507c20fac14a842915fa02a400684850bbe14e42f3856b8ba2175421c453983b20754054800d090a177c00283e707d6075c03385e9048d135e0ec81d30faa2c6a242c2610b86172c3248549046910ae7ee825684c3170c2e5854d04c110a61f583e10807115414a43ed86ca45ea1e7c1dd10290f1e5b88d2c86d7111c56242e983b2074c85842df8c8a2bba13bc2a10d89098607b83e107b20daa121c53306ae03da11ac3e107b208ce1b280f68417060c26c814883f3135c26e83f0837b00f466f41b183fa07fc11b8c8a82873e0434e413f8ade) (ReplayFast.packedGroup 6 0x224c44286f105b623be1cd905291bb22040ee81db03be0a5443e81e317fe0bcc1b288848d27011c08a800f069e0d548a2867380ce1a6434d8353069e0d2419683dd0ce6194434988f311e223f446881231b151a4e0ed88490d26234446e893b024636441118d848d2721242dd81dd1102249c477892909020b646c38517024205ec461874f03721c4c89b46738bba197c26881db0ce623cc478869311a217846cd48d183b6237418e88d11b4523760ee81db1b2e0c046c3467383ba076c42488dd087219cc2df8db11b56365c6c38dad0a0e0c04273892a91bb16ec00485db083a410444ec50307e121260ed8848808f045403386990012076c2ed8353069e0d2420c83f909c2420c023893511ee227446e86930ce6088c6cd404792d6012c023887a92d7176c004841911ba19cc42e890b8bc23712339c1db11de19cc468830111e6088c6c846739b0a36746d18da11b3e0c742738fed0ce523be0ed892311e21a4c18e82231b4523760ee81db1b2e23662f08dae91a30c0418e8d928d27077434948c98446361a424c8491b3522a61ae83591b7d2276022804b110d0456007834f06aa451408a48718b2e1ada424c1dd109121760ed8d9b1de6108c77b484f9b460c746cb48499b52211e1118dc48fe323bc0f1890a827723cc0258934822b019c09d849b07ca115408a413b82760fda341c5e11b9916be46388cd07fe232a09dc0670d3616ec2ee800f001200340ef85db069e0d541ee83e507aa127c1f88115022610e403c80b107fa10741fd858d0b32165c32886b706ce41b44238467027622d444e81950141119e49688db032a249209dc37f10921fc423386cb10c621943f5868302762324465847b0891119e2d7856108ce25aa424c37f21524064365813b0ac22322423c8e912b2063c468483d8d9611243f58862810f16ec0ed81df00f20a540dc88a1010e226a033c69b06aa0d4c1a485bb001201b4033849f07e2003c00481710b32025a418c1dd230920be2c2858b1315206653f86268fb7177400787da902b0c0485f47f387760caa3f1c5e11e9d1f76357860c8fb7149428f84b688d311a41f847d788aa0fea3eac00f001207740b690f902e91f2e29e83591a291f262ee800f096e163425c47bb8bba003c00485db09ee10742c784ba8f6b09bc00d90de8f4f04a4091889a8f37003c004800d12a606443704799920624142fe88f681fb03f40e3479586be076c0ef91571df51e262a0835f12a51e163c9875d03391d560ed81df0ea30e2414a474d824605f239ec54112a51cc629e8f4c8e530d7c1ac8e2e8df31ec467f45bb8b7611441fd46bb80ca4162081c0490205171e020817a8b77171c2dd85b68d4b14443e246939b5e376418e8dc48d1f07740ed805918d233241148c668d1b0cfc2ff86928d0f0b7408045298232134c03743eb82da05d429483ea8ce71ea43fc8d448cab045c0bf816c847f0d7c3ca423589ce1ea43d78f8d0ffe08d211ec23d047e0dba2bac575072e41b231cc6391af201cc6af463980e201d46b346378b2a0fdc247856a89bf0c5482a4433896e2e9425d41af8c860446268806e812716740698495038e045c1eb83b9022604445f7817f035e024c0fc8148835f12540898111035e125423b41af82fe045c21981af09be0522219c17f005e045c279885507e2176c21991cd15e901be03784b684270fec1fc84470425188e005800701c901be03791c2808701bc02142af80de0aba0fcc06f03f106c603781b08c2b01bc8ea45d580de47622e8c06f15ed172e03791bc889f01bc22745c980de29aa2e1c06f1a9111c603784708b6f01bc893428b80de0a2a146c06f051916d60378848855b01bc15645b180de314a2b7c06f13b515ae0378aae8a7301bc55644d780de1d42258c06f0e7912160379086888301bc3e443f180de0fc21b7c06f06dd10a629d8cba881b028c894440b987630f43518bf487df118c1f6c0290add0fae1a3818c87cf01bc08d843109fa105c20d85d907c60fe440f8ad7091e13348df43e3881e0fda1f0c00500d10f6629d8442879f09bc62d43c7810e0672151c7091f1d0a6e00e909684c31d747eb4235a00e300a0ecc4d123ad075e3858fcc83ab17ac69f41d383be2cb20e4c1c900a106a6110884f041103de0ef909c816b077c01a909c80f700ac38386c480df01bc0d4807b07c6323203dc1a90b8607640e981d50b9601ec08d91871a5e152400c81a30a7a03dc4de8a7306ae400c05980b480f706a403d80b5846a328a03dc0b104c2170c2ea85cb0a92153432a847703521954696853307ce074c1ec81d7016a05bc0b6803b19e20cac03d86d90bca2a82130c1a900de07640e981d704c233c401d877502da328c271829b0caa34bc29e88290ff63f8c15c84d708b2463a14dc1d703a606a41308cf1007605b427181d900de1dd465185c30baa34b423b802908c60a6c0778c75182e334400d89ec84c306a42e181d30baa075c10083ef1a5a08d4651847708c60a6c077826118e90a6e0ec81d303aa26e44e5819113c908d603781d903a601d415f873a80df01bc11a4243964a2cd40618ad484231b3432d40bd888e3eb203dc53308c6111403d87e080ff01fc80440b589c606a432a83c680df0fb41f083d90352341c29983e703a607540eb811b0caa34b405a8c8d00de103465a80190346))) (q (q (ReplayFast.packedGroup 6 0x7746658c690492235443d815b012642323abcc6f018e1cbe27180d88a0b24ec68b40d9839a072c29e8d291051031e01e8011039a072c0ba80c7190e141464f80d90c9e14f4675819900461d6c44645058026073c0e881cb004222dc37e84590e3a105c20f804e818f07340e881cb00e2327c010853d03321d5c39780c708b242421f5c17f18de0c540b08d17069b07340e5853d03321d5c3ad8f870fca1dac2228b0119d5098e1f585051a3e05846588c6f23a20d341a881fd04c6332c3498cea87d700f40ba8059068e0fac87e818c927708a467544a789ce129a497c46303a2072c063492b804e07440e5845912561e0439a80c6925b10344cc492b862a0164637876b1a2d248e84a862f05ca44d247ec3591ff523be2c6854c91db0d6c3d648dd815e15d430948d18ec22cbc08948bb8b9a411a45cc7d11f4a30c245bc02101de354437e48af8056400a456c1bb09c605d2169c2d306f60f42440c6c92146131a352c061110117460e786a48a230e1c2e844eb8b0214440e7847d07fe1f0c40784ea9157163c24783f0846330540948230914f16542b548a38a4e466a450c4bd088e40a244fc447197d0f4e1e983df058d213e2f2884e840f165444d405180a2081a131c5ef04c509a6141917904d2099c0ff8d2305c20e6a44ec31d0ed505262f38149211a10bc44e424d86a2093244dc3f707f2123c0fc4899805e406a0a4c03d083102ee884814880a302ec02848978212038a446c0130e0522061718fae8be70bbc1a2836e835706ac03e85f290bb439c14a484f8db218a2424c33104060c7a066c47d019920f637583730d4e4112410c58b018613923d2d01d0f4a0a9a40ac1171f291e9e03881c68e9f0e942c481c08e9b0da41b683b104cd1a6e1df86e68d33133c1fd43958c1a0e54308469380460884343c31d102919ce18e8f84845f3044117855682bf0e140af45f98b0e175623e88228b6307342b2911d0d69145628990488677145419d45ab894a15e457c45a9831a0fc41a3859502e916662c48738881b126c206439380e22f2c1c980a8819b1604066457b839e146c41145598de232ba2abc48d0d0d141e19c874c8987218440384c2895b1a7431f865e8807155c365439b870e0ec41b7426b857209ac2f48ab3075e15ba021c03f0bde086413181fd03f60edc021435589a21752115c0750386037c1358c7d06d105f6356825b0da22a8209dc52b09220fc2043c48707e1019e24c849d07ed011e023869b06920d5403385bb001e00241f8859d02d5019e24380478d321a6c2dd85dd0012176c1a9834f07aa011c2bb83f100ce23ec2c385810af6242447f89010dce1abc32f84ad2082141a033c69b0b76011c2bb83f10b5616a42d186990bba00242ed834f06920cb41ea80671246249c2c385810af624c4495892d0dce17e4357869f124a197c497839b06f212b4364850710ce10645f1849f05b22202033c3d5065a0d541a4834f06a61a640338047010e1a6c2dd857707e20f7409d822b0b0e05f2115c84903be24e41798365129905f6033834906a61a64023869b0b7615dc1f883d5065a0d541a78087027621242d385a50af6100c24f822b0ce60b6408e817d0e9e1c4c23281008807011c2bd858106920d4c34c869b0b7615dc1f883d5065a0d541a78067010e04ec00780090bb6106420191450ab1100e2ee893f128e24f437385070d5e12b432f413b83ba076c0258045022a06e42c3857b0456127c09d896912c20bcc2fc89488457220c44c889105e617e444241b992ba127c445411597fe08841168f20810f16ac2d485a30aee003c00481dd001a076c45388a5113e22bc2c3857b117622d437385f90d5e1a7c05088b905e60e6c1b988490d922ffc433822b17c5011e0ed81df06aa0f741f28115008e21dc4578481010e22b40dc8403114106e61aa8047022a22bc43b8481010e22b41a9889f069e22941a488a700ce1a642ee800903ba076c2ed81e30372197c1f9841911560124427885c83730d4c1aa8047113e0d3c45281e304da045443b800f001a0f74328814b11622f440dc455991a221221b3ce9104523a6a0dcc5bb03b606e444d87a700fa37b2043c35510ee0d4c44f834f114a0d2445380670b76003c00681db065a0f741f283d5088e1664328814b1162021c1b388a10156078c0dc87a71bd90d9e007800903ba00340ed81df0c0e1b3445b836701420bcc1cd8373109215641168bfe8b3321dc16c81d103b6077c19683dd07ca22e4376837f0ac21664450829500f21b2c43188670e262f8c07f83a301623dfc4514599888e09b43094047822a019c34d81db03be0d4c1a78355065a0f741f280470d2623c447d887b0902223414a88ed06f60b542cc88f9010216c4328883c8b6323c42dd800f029623f40dc85170246156c45f8c83104116662dd80090bb6125c1f8843907e6107447e85b10b32165c28b890111aa24242a98764911b0d4c34988fb022a21ec240888d08aa23e2446c07906a621ec1a788f1069223cc0e7800d03be0cb41ee83d5088e02ac41e86510d9a181c47e83671206145c2ad88f50de20b74477483d907a241a349c693022a00341a78349065a0f741f283d5008a220c440888b11ba01e422a8889015611ec4468651112e20f61bf85611079223644081cf0bba077c32f888d0d9a181c28b855b06ce) (ReplayFast.packedGroup 6 0x11ac248844d16ba292c61d8bb7187a2e140e786ed0672160c1d582cb17c60614433840b02be175c55d449189222d7c1bd8bb889230e0c1bf8b4e889b12440e7844c8923293c2488a4c889b14145b08c4117762e24376840306720b2c4338be30752113458745058af20bbc375849116be2ee45c3833907560b2c1e8883d21aa2fdc2eb89b5157912462bc86a10806216c43481bf0daa0eac570844d82c61132235cc3716b62ed461c8a49170630d41c181cf06720eac165857d0d420612234c5bd0b8a151a226c65f0bb218bc2ee83b91f3616f40e3441785de33f409e910102dd1036177861f1a7204f60ff813c869b0bbc1a9834c87d710341f5434d869a1a72206c2ef06a630841a6c63f06990fae17783eb0c120fd21f5c3530c96149c1a6869c827b04f412341ab82460ce460a837f0356218402087b3049e078418141ab83563eac60a43e783a207344dd434d8bca439c85c902285eb1bac83a428b8fe2078c46b891b0262244a131c52b07f1047e08f8121125108ee177824683ef1bac2c385b88357145c28341a99b2223246c2419b8906156c28a41858dd641120a3c35303fe091a0a2c6050ca20fea098c3ab104104be1d386d682271bac1d086f523bd035e1d686d2818b12641f840a588d600e421684168147009c6bc40978c8246c2049c2d503550246248849f01c501ae32285df0bd610e202cc03307cd015e324852880ab05fc04b404d809a010c689811b0086344c321806e809b010c2688d12808703640a380570086342c2738d1f0bda00ec5f880551962016410f8329039e074411d8d1718de108c012804d069a1c7c39082fb0eb21d1c0ff8093160618fc2fb84bd025e0fec20689a280b3005400e8c6f0476332a02ac0431a16139c68f80570bda00ec5f8821f04f20a5c19481dd09c6073c0e881cb022e2fbc0ba801118de035c0128c9f018a1cb438d81a900a9015e02b8185039e010c6858ceb00560164637806b199608840e88017009a1c843a383eb1fd101660358ccb0086342c675802b09c6073c0e6805917de32c400e83eb025a1d1c381406b80ae010c68584e3039e07340e883f907ee12f40898059005e2fbc6588145014a01ac0fe809107fe26dc02f89f8812301645f780a5005e15b40e781cd03a2072c0488999136226e40a8848f0b95024602c8bef014a073c0e6805f0146126c0b789fd01a61dca035c26d088e073c0e681d105f607dc098806b0e8a028c3938c87003202420a2c4e300b2010c6858bef196212f42738d1f039e07340ff82fb02621d043fb908b0e7e3492089c05707f20fdc2b684470086342c67584e318de066c13181fb03fe31ec0b78113028a2a62089c1cf039a07444cc89f909360bb41ff811301a627f2131cc6f07ee010c68581cd03a210345fc89b70353108c68b419b8086342c01584e71a3e07340e88315064e0c8c68291ef04da0a2c643801321d6024202bc0431a1633ac01581d1083e015c18a805918de34140d4826305ea332c10f873303fa3eec8334057883e33ac2718057086a10dc5f7844d03350fae1808d04833732c40218d0b00561f343a2840907d61df40218d0b0056066c64380190e01066e0218d0b0d8a0a5c22c8fb303350fae6588d17039e07340e881cb043e088c66581fd03f60bec0968131003212f42528c8707f6114c05180a507e226c42c989bc80af107c0218d0b19d600ac0e781d118de0fac396871b00ae013c10f82210026332c0d38c8687d731bc20f80431a1633ac01581cf03a2072c17a844d0e3e015c02782210406004c00a8ccb018a321c65881db193e045c1f142f58086342c01581cf03a206a466581db04c6087c0fe82fb069a32c408b8d0505ea1ea438e804f002624bc1f542638056073c0e882631f8906a600b81a8889b1d6414843eb990e327c1f1c0351f210d360e781d1002a3fa4027871d0e850a460e681cb191d066e2318c9e825f138c0218d0b09ce347c68287210e8e1c7463781cf039a072c3448291196200540978fe9094a0bcc0cd429189c6045c5b381750782167c37e87a70026321a103c46f08d106c601990e3040e10620c2c24b1961010e02180c788620fe445083f681273fcc58140438126341408b8cb1039e07340e88c6f002a010c39087471fd22c0c17d8301097a332c0fe83f907f607fc2fb80a51259010e0498117196200540e781d100860614063804c830b008c675872f01b9031e049821f0a0a00f42f78d0901b9010e0e781d1083e015c68b821f045208b40218cea812700f40e781d101261cbc0b8816d1a2e0c5402c83b918de031c0c2841f085e0a44675864f06420ca42ce8d050d3a0fc40d8872100ae087c11680438086332a02bc057000201520d8cfbb05ea0bec1a681b119610d3626e814a83633eec17a82fb0e8e00545818301097a332c0d886608523073c0e8802304521dac131c77900a9061668b81cf03a2105c06e859d19d6226c01182290ed632c43c080150e460132063c42d082e03742358ceb1256327a049c093018e056c0c282631a09061628181cd03a2072c21886c7209615ac2b6844d093606cc4d840c7807a031c02c8431030a438c14884170b3a0f8c243904b0ada0fc2063c09318de0fac68b80c7062a0d321f5c03d0bb616ec20d908d220610bc1f8859d0b51024e0e881cb02fe0fac3ab85db03b6)) (q (ReplayFast.packedGroup 6 0x21bc85487b710922a3435a8b86861f2f745758b6f02622f4a121c30f069a1b4c436887321521dc40818b2715aa090c3a78b34869b2cfc5a58b3716922a0428586ed067b11fc2d8430f96762b4c5918131166509fe025827f07ae190436686590d2e1834228844b07e21b6c8d986b8835317846f4413d835204f41b3426391a6230409888ca82071574361406b8dda15743e290a90d85012e03586cd0096176c320865922fe0d3c596869c81272adc5678a7915222a741d3882080d7190436682630cb1012e8d6806b012e45fc36686410d720e1c02584a32246040a035d1ad0d9a183c24c86410cb245fc0358569067901ae366860f069e024a025c6cd0c1e190432c917f069e0c3c320806b0b76012c2719183096e448c8d686cd22fe0d3435c838702070d9408183b10c5d0d3632091ad0d9a183c24c8659067b164413183f085cb3bf4090c5e11ecd040e2b4858f0a9101ae32086cd0cb23e048bf86410d9a19642ed834f0241012e8d686cd0c1e1264320865922fe0d3c03583730ad2012c1f885910d720e1c08185db02432c5c34e404b8d9a183c320865922fe1a7c284852f0a42012c1c883870d72185c2ef897d069a22cc09088cc809745fc32086cd0cb2183c0358373069e012c081c8510625012e32086cd0cb21484295852f0a1246b42b4860f22fe0d3c34f837b0d7241bc025836f0c3214441cd83b3020630dc61c8b5b1706303c5248ab918562f6c5868385059615941724103879a0dfc0818ac115862ac44ff8a87151e2ad454d8a7107060b2c172c47d06661d92081c1cd024228fc52a8a53148a1bac36185f910c9012e16482ef05ca0bc41ba83cd0206304c5b18a53167a27ac560833d009601f41c081210f81040e37686c310c2218c43388070e26131c08189ff150e29f454781cf07060cf45f183ab1585040e0908a3f144626b4510807d0916040a1bacc3707ce30e45ad8b391706292455c86ed07060cf41d5905f0d690dce1a7830f812e024e87283b5070e0dca035d1ad0d9a183c24c83750a1201ac04b86df0b760fc2035c3750b5a1694284917f061e04748d686cd0c1e12643208659069e1a7c2b483f10b22164c2c6806b186e2c3461c86c310b621a434e866301ad01ae24c85090ad20fc42c685b30b5a1a7c289851700d61b0c4308807099101ae1a78c1316c626245298c2100d6477403080411582024c4f54375a2fe047436686410cb20d3c34f83750496308436d80970b1a0d345964375a35a1b3430784990c8219641ba856907e2148485b8548879b157c2ae8ac086ff131c401880b10d221943618b11037e31221bdc6cd0c2e183a1bad17f061e1b3430786410cb20d3c04b90e5076a0dce31e836e869b25f44c48915070615744404179a1ae05e219cc64709750c7e29f903b2115069e0aa835f0f0902be57e84550dd20a4c0d383fb00c641c4057430385423f940139010843300fc2f7821885830094152c0130e11083e18e8208841b084c0fbc4bd1ab506ae0bf83e0830b191c811415f801606ba0a3c0171f3104f6110822d1d51048e437881309dd0376177834d0a5614bc29385210a1216f41f58353028a1a5c32f917f028e1764321840d02be037409e8123146228fc5298c150aba216c4328869035618842348a2b030a29420d5c6eb0c5e291416185f90396440450a412385de04f428485bd0b8a06ac5b18bbf1826048c1068c2d03ee154c2a58c4283ef11f419c81cf054a07da106c33902460dec0e786eb0a1218842348b9118860eac165855317c6203426541ab839e1bac28482ef0aba06ac5a88ba907061c5442d886510d217e45d7862108d22da45de8185875615f435086d4827b31245e081ab14a903760a2835307d60bbc1a685210a4e14bc2958697028e057c2de917f0cbe176420680dd0402190c28485c5027a188410682c106de0dc40c2820f06060c7c2a38c54863f073c376855d0e2a06ac1ba8865176616042ea430386de0dc4181831f06e6151c5ef43738dd6073c2ae8715035621942fc8ba0863f2f3c0d58b9e860719ac1d38333025e1ee418f420f841e0c0c42d87150a8e295a181c869025e151c51a420f8a8e2962097c66b025d06161b783710aa612940c2820f0dd60c0c5208a37148e19ac1ff8f6886070c0c5d584eb1761083e5e4830314b90616252855306fd04f610085090c5e04f423481850aa61294107837306ff130c2014375975a06ac5214373894a154c1b98bab179228cc37581cf06ea175c0a7884506fd0dd65b68b5504ca102c5d3437386e6083c2bc84a50aa60c0c52e8a41145e1bac1ba83cd07a2175c1328a3d0817094c3538f4c87a312942a9814f140604a41bfc4c51d9a108476243758aa60c0c51782cb07561bac1ba85d7140607340948c7f07a10dd651782cb0756099451e8253009a20f21b9c4a50aa6289c181c1230672131c40682a58ea605e2107c37106de0ebc10782a506f60dcc5ac42a5841e2d541ba8ba6841f0e0c1bf8379169906160c2820f07060dfc5a9420f96ca0dec5e14185830a1efc5ca8a5718aa2d945e183ab0596073c19c86eb0e321ecc0f78302830b1574365885b10d21e7c0c28b6b178a2d4c1d582cb054e02c445d4185835628b452c8a2507560b2c2c186d5054a1a8c128836d1475057e17785bd22fe197c2ec840d0c86105c106820f08d2) (ReplayFast.packedGroup 6 0x1f1c16dc7dd13190b5e22381d108f215e42aa881d0fd646042aa84790bba077c2ed87c7122e217403c84488373042c0238061078216fc11983dd07ca173423c85dd03be176c4478893112a0b5c43e885d089e183444486af112215e42aa82db106e1d2c319887f0bfa189421d81b885b7011c44a850f00d611e4411857b079221dc1a38351067e21ea16bc89308f2176c13682d70c2218d42478497105a18ac44588870fde3dfc05880cc8467128411940e58926187c0728ad88467176c24a823301a218aa085c06102162b62119c1dd03be176c24a827f0c55042e2e6869d03ba01841e0832b0bb6002488184790376076c058846d0216091c1b78371064e0a5c30f80d105b624f44c388ff130a223c19a82330bfe0d3c0e8831a85b701ac23c81dd03b60cf417189431322225419882db03a20d342fa831ba02e08bc18d811486cb20cc3e3434d92ee07740ef834d0c02259424b896f06ca471c791843b06b21c121b3d02f033d0d960e882db0662076c11182291df2155c18c9130869b07740ed834c85c711e419f82e312720d9c4ba433f867e077444188930cd217fc16d8d531e66217c7b042e388f20b8c24b8365126a258c1b3c669069d0d9616c83ff01110d3e0ee81db069d0b8e0ee81db05c624dc1b2896c85c707442c0850f0b7e11e42dd869f08760d9c357854909460dcc334894105c625121b9c50f15f213b42b0880f13262104346436783ba076c49f898d06cb19a41a7c5ff069b3ccc7858221045d0cf623c869f11e6241447d890310f6143c334858103a20cf424b88f905c6241c21d86af12010cf647b879907fe3db2193c46d001200342ed80e5094218aa085c46d00120034159810b01c90bc677185e11e650b1e00481dd001a076c0ef82e1048a225c16342e38ac21bc488e86c88477011c0ee81db04750a2e004800d01c21254075427f85c60b1a131c5250cb9094e67783f080c30184007800902ea07741dd816d068e1b64195422d83ba076c1298229045a3952129c1dd03b6397c1108e6c84670b3416d891f0c3e2612118c4bd0095078e4ad866512ad064e21a903c8277128431341238056024e38491f880c317741198061001e00240ba901303ba024a030c1930d9e176c2ee868903be40c42ed905700c216ec2ee86bf0b1e04ec09188ab07ed048e2dd858f020f04ec7bd40618bb6064c2ee868903be018435f838d206101862ed85dd0d120c9c03040d783ba076c123406183261acc2ed90570ca6011c2ee86890cc607740ef869f00c2041c41780d703c6198c004800d03b6077c4ad897b1262234c4848397212a181c30a891b124203ac14580c304a6395a06bc1070326176c2ee86890d3e035c46983970245035e41785db0bba1a24331800903ba076c0ef83ad01ae21cc3b881c10162069413185750caa0922083c5db20ae064c32980470bba1a24331800f0012003434f86e111c623ac45e88db0742160c1cb86d306de21a408388d5024717cc84a410785921bac1d091df03a21a3c083887905e2239a030c009001e176c2ee868920ae05b40c986b30ca6198c34f81a102460184328814c83c70eb406b88730ee20704058892280c300240ee800d03be176c5a3806101c6248a0e6c3011f09048e09188eb031e256a091c27f039a048c4a4818f11bd0736471818f12a1048e0078009001a14340e686e111c20e841ff81230da5073628680d7031e21bc4a6881307fe13ba0c9c5db20ae177434486630b76003c004869f0d721adc1d7816d0a5e064c45581e3067a08c413f834d039a259c4c488e912f214341ff812301ad0d3645e88cd04fe16bc46380d70a1a048a19ec1df0e2109fe2d1827e839b078c2ed80090b76177435b9057001e1a2435c83af02da14bc0c988ab0cc61a7c2b28231039a09fe2d385830b0e09fc4af41cd8bb6415c2ee86b90d6e1a241d78009001e05b429781930b7622ac1188565039a078c37586630d3e0cf406b886d21521ad219ec8e311c20cf446f42318bba077c1b2838707e6197a0f1c5db001216ec2ee86b720ae003c34480470d720ebc0b6852f032622ac33181df131623ac4cb897b0b0a072c376836523660f7c1b883870716246c49888d30aca0cf44b486bb12120cdc0f1823107e6260a19ec50d07fe11f4187d1750f8509fe4b888e112f614343bd41938bb6177435c8689075e064c309424388da0fc20c9c1df236504c63cd8193031e2392035c6f10dde2642025c04b00d618241fd41038d7a164435c4093875e0caa035c6cd00d6474c1fc406b8d9a18348bf804b071e190432c834f0d2e09fc1b786dd012e01ac26b83f880d745fc32086cd0cb20d3c0258b7b0c1a1a5c13f90a1071e0dbc36e86b917f2025c2b488ab07660e6c28883990cc61a7c2bb858d04860c3c098806b0a16024c0e6855f02060cf45908b9d18b2030c378847f0b310cf637586d310de21cc4098771104613bc22f847f03822c72081cbd718662dfc36987b9109101ae285810310b621a43b490e1101e1b4c1a6833d0396070403584ef1092117c5c0433d8dda29ec58f833d16150d363768bd9153e0cf45f04131871e0d3c1b783990262040c42d88690ed21b4c6178b131726030c0e0413197222c44624813118590c3e1c7834f06de0e641878331069a1b4c55f8b89188230fc1c288490f6e07342ac434d90da))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13166d68dd30446367a261c49d07e112de1ae82f6896b0fdc1fd8bed0a4a10e2259c11b1fdd124624884d3023215a42c7906889430fc4290852720b9127e24f91331e71127e084835f1eb1126e0d181a68923134c08c84b4886b134432184b282130d741ac8f4680d300b421a810900d1123e32191510ae241f2229c4cf08a5122e21683f8829b2c540a6447d886a0fc223cc4f307e111ae268804a88d3114434c445f8c920fc429c84f90975115e308828d076e0eec316444f8862092a226c1ad0e99108600c801b0026361220cc53f06be27744f787fb0da21e3c8c4862e882f3a4400d8dee881b00847f8440b8bc23dca201c5e505750fce1508244846f08dc11c836e872704141c9417b868205ea065c2e11ef101b60fd81fd04da0bec476402f82fe00bc0d5806d05da032c12381c787aa071a1f5c0270056379a1f3c67d0b3610721f2c463173501fe18e835b00fd0f860248b2c87bf14f47eb4387870e40c21e8c03501d5043e24d810e847b08f488b40f985423ec437e40a7814e02a413680f8879b00940158d96879310bc278841a878300546cb43bd9a0641521dcc017003635a21a8c351209d0ec629e85411ebd0e8600c8702873f115c82a414f97f2053a1cdc0490bce41921ccc65b0cbe149c88643978b3a03f21cac7291c360d74712438f87e2112c1c6c63b0c190e2e01f85ef0613438c21890ad114e10620c4c30903110e161d587a4830f142c0c343838ace012a19bc5ef229d0b4e19b82d287030064457437f807247aa171c2e303fd06c621881b084d72b8c135420b822e082a1bdc03716ed05e61d6817886eb00947f04373805e19521a7c5e721590aae1558c72869b15a4455433f8bd247ca19ec5eb0a010c6e3c38bf28087010c689429388aa0a4c17186e886270aac4f342e387f6195c30942db800e002c07580e305aa1e2c87942d7800e002c15f80ea85ab001c005809121e909fe003800b058603aa131c2bf15d90916011912e8487156c84084248467093c1248345196503a61de83b702d501861ac878504b5012602480610b1a165c04b406181d20182108c359054504ee236813b020107e61a2824682f3162c0e0417187e212c483b413d8a3e127c1f840e980923474074411fa07e0fc2080c0e308ea090a074c6cd0b76047c1f8863b023e03a4227860c81d303a43058101023f01242ee858d10e1040608080e90b76112c1f841018092147402540e9a322181c17587550bba1af402480e9009503fe0ee81df04fd03162e6851f0ad5018602485bb0d9a012c8d6860f0a3a0312024c0490b7604041f885dd001e018426684b680c3040402485bb07e208cc08f813d09b2047403085dd01fe040402485bb07e205c400780db0cc6142432c86af02f2263c4c08553130e15e425281f882f30d040bc8842827b047403085db0bba03fc08080490b760fc40b8800f01b61a140ac86630a1222cc09e85251162196435788b50af212942a981f989da131c4028810827b05642dd83f103f214c208fc0610466176c2ee80ff020201242dd83f102e2003c06d868502b2047c09e85b70a6104f617d85dd04c5047e030823301fe040402485bb07e205c400780db023e04f402481010b6d04f61088928823f018411985db0bba03fc08080490b760fc40b8800f01b61a140ac81dd03b612f4298811f086e092208fc0ff001e018408080490b760fc40b8823301b608442ed85dd0d0a0564452853111e210dc08085bb0bba07740ed813d023e230c83685750716336a06dc3c10a5e19e406d423380c203fc08080490b760fc40b885db1f02415a0b8c00f0012042c0b842118bba076c18986cf0cb106e60e881cf10ed06d6004800d0bb60acc86541878aa616aa0b8c1711682416a085c1dd2395040603085dd03be164c2cf81010d6e0ecc57d40ff82160f7402480610b7603fc080818707e1042e02383dd07aa018400780ff0202036c1a185dd042104062ee85930b3e1afa024c067009201848c891a30bba077c30586b9076646ca07fc1df21d103ce2ed84870c4d03960ee83b921ed02261dc8830810317fc2e940498db2012203ec0451fed01ae0ee81db05da017c122404980c20f04004800d0466039403080890216011c024899103720f741f285dd03be176c035891910ba01e41cf406b8216011c0248991037201841e0823300d625bc03e84971822259407f8bfb0f3101ae040839e809306e40358837036a012408080b1064e11b422382d500f203cc4ba843b05b50b5622381db03be0e52080cad900c1012603581b9021601841e0823307ba0f942ee81df0bb601f4024891112da217403c839f011302c456c4049906e06d441687ef08f2176c24784970c563dfc058804901fe022447f40ff801207740ed82d680930f741f281db03be0b6407f810100f2012414a890e80fb20dc0da81b902160f742ed84790b7607740ed82d52302123c24b862b1efe02c407f810100f201f40208249036e22fc02488c6811323ec06688f680d706e403587c7130901ae0dc8061078216fc119810b07ba0f942e685dd03be176c287806b01120b8c42e844f0f8e25b2171c9171222304424b85fd121d022616a87c708f200240ee81db0bb625b424784970c5625d44b18f7f07fe02c4044890305af0d44034824880d706e4085804700d60f741f282d7088e) (ReplayFast.packedGroup 6 0x22144a981d1059e0224499816902162544219832d008e0d0c821895703c6027449240898092077c1b680450576256c2ed807d0c5e010c08889530afa24742dd8c1f064e0fc428483ab0c5201a4044831d062e080c80e88f510de08ec828869112ad022602481df06da011415d895b0bb601f431780430222254c2be891d01a622141678327183e02c42dd800f070a045433384a112ad01f602481df06da011402180df129a034444284810162003c004800d018a039408580890142011c47a895705b201f2062c04903be0db4022804301be253415d895b016216ec0078009126603a407d83f1168225240628951025e445406640fb8092077c1b680450576010c06f894d0bb6189c24c894b09b210ec4a940e9808a071402140458092077c1b6804512b603a434d85970fa903a602481df06da01144ad800f001a002437080430b76247407580e1051611d430e8485022234e437389550a12254c1ea83d705a215fc04fc04903be0db4499891d0752010c0588069001e002400681db03821db43b789df0f420a9c18b820311ea01ac12785c701410116007800d0092077c1b68009008616ec36880e9008a03ac145847507e2027c4a8816d0a5e078a04fc5bb008611d40b84045801e003402481df06da002437080430162077407480ff126605e43b689df0ee20eb437581cb03b60edc3ea82b3065620c40b083dd008e0d0c47a80a112ae249428d817b05a603ec022890d118a221404f829481ff003c006804903be0db400486e1075a162c3688043016216ec2ed866b0cce05e44a889570ee21484439813b07e2163411740e9801e003402481df06da002437083ad0b16010c05884e4813b1bbc17e8156810f1dc40bc4067891217f42e940438086019c2dd800f0012021c04e839702d902762ca847908ed021e24380668087019c02184870269010e021806701d20454007804903be0db40348359001216742c789530b2a05d418a8bd50a7a0af2021c06902ee019c22c804903be0db42dd91c7010e010c08880ff023e254c1ae8d271cf6121c09a85770b2a167409888cf013a119c1808eb902820dcc4bf88a90442005c8a4840d0fd2066c21f41358b7600242ed83f108ee148c296841a810f019c2dd85dd001e04d4074808681ff01a402481df06da076c8ab873d1de103a62ee800f1959019e03480490b76076c0ef80e900ce062c0c8915706b20d7407f837d09b21f24470818f119602740a0892706023ae20c8c1df00ce01240c8849f00d201240ef835906ba118c73d4191831600242ed85030839062e03380e900d201242dd800903be176c0c5835906ba39ec2318109082a0d3c1f8418b8b7601242a680ff92e6019c074806906b2065408f84d711c1019e279804903be0db427580e90b760694291818b0b2e0fc407f85bb0a460fc42ed80670c5503fe2cb800f001a0024370894d00923dfc30f869b077e255433b80ff058e255c1168884831703a402481df06da254c4a6800f001a002427586e10b12176c4ad818b075a12c43138933045e21cc3b88190845f01240ef836d12a601a42ee800f03ba1b5480e86a1063a199c4ac91e712ae194425c41919efe07740ef83d300920db42dd81790172064444288c50d4a1d84035889920d90696007800909d605d40d284b1031506961dd804903be0db44a68951001e177425d89530012176c20e805b07fe252407484eb02ea0d1c00686e103ba19e44ab84c307a61a9430a81a5110a2554116c8f5017208b42ff822e89870eec074804903be0db44a68951001e177425d89530012176c20e805b07fe252429685bb0c561b8c26143bb81d2003c275800902ea0d1c0ee87d506560eec0c544eb8092077c1b684d912a603a426b811f15b2256c2ee85db02b605644a88689126619ac3c4853d1ee9135e2ee800f02b612ea074c5db09ae03a431744d9809216ec2c9854c81d3003c00481dd03be176c074881889af0124007800915b205b433e816a896307740ef85db07a63dfc30a86268317176c317411f8a8201240ef8730822b01241be806903be0db40ee91e7238e0d644a94111809216ec2c7854c80d301a402485bb0bba003c08884330b2a12c42a684b90a3a047a088c04903be0db41be84d70a82254c26c85e109ae077c1af8f3c80d301a40c584d7009204441be854103ba076c1248115120104462ee800f0221062e26b804903be0db42dd800f1b6a13ac3c4406980d2062c27984d70092077c1b6878903be13e62f08f3c89e701242dd800f09d70df4275854c8317135c02481df06da16ec0ee81db0bb63b9c76d879509b215044a6837d0a9a16343dd89511de6101488f870910b21e4c0be40698092003c034818b06fa13ae2c691ce836311545f5418b80d217742ed818b0a5206c426c801b0b7a135c02481df06da16ec004800d0762254c4b9835f093e0e542318e73020a071408044d989ae01240ef836d03b613620c5c4d70092077c1b681db0316007426cc7891dcd062e26b804903be0db43c48eae80d316ec024854d09ae01240ef836d0b7600240ed85db0a821e244a989731dce007400d8eaf072a06c424f84631ce604140c583f102fe01a207ec0fd02d9135e02481db1df6133e2f08f62899317a40ee8b06898f3acc00e8eea810b02140ce42e385060b8a259c18d068e12ca237c46f2121)) (q (ReplayFast.packedGroup 6 0x46c22f415b80e603a2065c03f01962aca09ec35b027904e6270824b07f6107c223813882b31e4c3c887ff232a422a023c24b09c2045c008809907f6125c21c85c50306082c05d81ad008d036e08d80da82af00dc072414f8a762ca20a5c4590de5027e594809f212d04f601080170279050604f89dc827f0d6c09ed06b1a060a8a09dc03b056e01d47df8c7d0add02b622a8289168a02b409f83fa826b01cc08541318ffa422a004c00907c504be0048814823f00240c2411580120dfa04ac009012904460048fa28217002442a4107801246ea080c009162d03fe0048f9281f7002453240f3801212ba074c0091fa103960048f908023002400840e3882213f42488c0881bf139c7f687f913b9036e26891cf03b2123c47740d780660c2206ac455019901ae383820e80d301a403540d38012177a068c1eb1f09033614486b11689032e15c85e9007e0e2c1f38219055608ca062c3110aa2138439b40a18012419204fc45916ad027603a826880cb0c442a8824b00ca024204dc0130e150266004817f14ca045c27083fb1896052c1c88046805f10c401740898f9e0222048c4e1029e0fea044c767010340048164055863a3e1438482fb0f0207f410f820e805f06ac44c802f05da07e2017c00910aa2fbc02a8503005d01f6143826480d70d5421a907d07920d3420e406989f613dc27884d1091e122c1f84067886e11f2024ccc7212d011e2b9809b036d0116180839c808717846bf400f84de006c876400d84de444a004c0090bc20032004c00900d201240ed81df22ad0036004806906b20024034804903be0d747a84009808601240ef836d0b7617740078009001a0114033807d0dc61b94035832707e2011c4aa861d01d613d406d8098808f01240ef836d008a176c2ee80670b7601f4371804300d60c9c1f888a3129e1424499891d0746198c058800f0012003431882d10c5604444a984b9022a080c47a8081110a034c17686e10afe070404f876d008e0d2c828895706762492040c04903be0db403380430bb601ac318862b0bba01142dd807d0dc60c9c1f888a30222254c378894f0cc60744246818709ea2542035c04500fa1b94371804903be0db40338933008601a42ee800f0c3e0acc4aa86f101020264023836f06e2022403580d1110a074404880d711ea0cc437d831909b212ec08a40918092077c1b6804301120344442807d0c3e0d944aa40898092077c1b6807d0c4a253404089510b02011437185dd00ce1b9404c8933008602c42dd800f0012003437083a503821dbc3fa80cd129214ac04883f0810301240ef836d00fa18944a6861f12aa11fc37880450dc6019c4998663008616ec0078009001a19dc4ab833501021b8407181cb0b1204f44a4825d0a32212c41185350a9a254a040c04903be0db4022807d0cee255c312894d0c3e255423f8663001e0024006806b02b602842f885d280fb01240ef836d00ce24cc0228663008617740078009001a176c4ad86890d021bac03e83a7008e247415982c506de0dc404080d102b6037c44280a1129a189c80f823b11ea06e4199887505b22f8a040c04903be0db44ad807d123a019c2ee80450bb61a04344852112660e9c3318043016216ec0078009001a1b84080858b01aa40744a688730ee21d3a033c0450cc6010c058804903be0db40078009001a019c1e2808912ae020433e816912b61b842c584e48113011402481df06da19e4044895a8103019c022804903be0db42ee85db0d1619fc04086250c3a24741688954810301240ef836d129a01142ed85dd0d1619fc37189510a1e019c3318043016216ec0078009001a0c8c0408949013a01ac0b680910a5a0fc204ec2c903ba076c48e82cd048e23d2035c0430092077c1b6861f01a2255416e888480cf0114331804903be0db40078009001a076c04e895b0cfa19e44a8895700d60564050832300ce189430f894d12aa11fc2e985ff019623d2033c341039e1bbc28780450dca1b8c3318043016201240ef836d0b76247419383f100ce25340da858106de0dc404089490fb614942a5894f12a60454252811f09da0a7c5f18816810316041ff80cd0f0613ba033c1cf0dde011433180430092077c1b6861d01a604444aa888512a612340338187129214944a7406b8092077c1b68045013a256c33c89570cfa254428780430dc616ec0078009010205b4035832704a501ae0228663008601240ef836d00120034312861f129a038c4aa806b08fe23d434685ff0b9d0206007800d0092077c1b680090dc2011404e895b0cf2255c377867d12a2198c02180b100d20cb41a38343068a028449288f5018a0ea448e86250c3e25344aa847f010103162c281cb03821db43b489df0f7a0bfc38b409d808a198c02180b10092077c1b685dd001e002400685db0da2022433f81690dc2162c04e4089808601240ef836d008a198c058800f0012003433d89510b0602240e286e1013b0eb42724089809216ec2ee800f0112153425d408980862f3402481df06da254436885bb0a96254c02d808907e211b4079894d093a0ffc4a440898d2e011203ec6d1008616ec2ed8297064e18bc23a83f1020e010c2dd8475008a17742ed81710cfd011602180690092077c1b685bb0bba003c0ed85db008a0aec4ad807d123a307c193862f07560fc406985090222) (ReplayFast.packedGroup 6 0x394167801d002e3642072c02f05e606540b68075030a128c00f802301ca36446b783010c82012c25e83830a7a0d5c7ec41958bc2065400b801b05e600bc09082fc832b0b7c0ca41f587c23d3a0cac5e1005e06540178009060607d4011839b1b9907d6179830302da0824180830903ea03441f08e3e86133d0c15980d10fc508266fc8eb504123642181c02f05e6010407f80c70606026418080d486073d0c71982ff84de47ea07bc03901ed065600b82ff00e204440ca42ff802e007400d8e331ade113c6fc42fd9c4203fc6dd42f38bc20bcc01780091c56006c015853d036f066c0db42f38736063a176c7591fb50b7e01582ce82e309b41ab8170859b0074167420980461c243c98781044209bc0fa825905e60822101c533012d07d613787091f0a1ddc3da820303e904be038812e8557006c00e8df683a7006c00e8df28353006c0d441b98dee3dc20c4c3e11b8d05c68729085235905a62238feb213d00be235802e81ab3b1c0f28d90805f00bc0c4816901aa00742f0915c81ab05a400e817101aa0bfa09ac3e11ba9035600e801b001614f409a81d305da0f8408b80d4819b11548908289019a034c30d861081ab37ec06a845522422d1414480d30c362bca0b4c02b02d21784744913f09ce06e20b4c1710016099c0b4417182e208ec00e8fc308c60074015853d1fce0b320b8c171055605ea0dcc3e11d1905c60c383ef083e118c88f87e90a7a05c20c4c1b902f606e40c480170bc20b7c74241b9831200bc0dc82fc85ff178480741b98bc206e206ac0d51bf506e600b801d00360004005915f07c206e48b2831d042a2a4c61142fd8312005c00e802f234a179c06b9198831306240bd85e11d0a0b3c01182df818e35fa0f2c5e701ad0626017818905bd05a62f08169004e1c243d787811e920af40f241898bc20622176c3e122f9062601381690e121ebc3c083e1031204740059165057a308a0c4c18907363db2174c5e122090b7e01785e11eae0b4e2f39182846b00ac11a90dc859b0f848b442778e161fa48c7406f8c92064c234806f02c313340b0402f88d600ba12bc5e11d7d088e7fa87b10579034637e8f87063a03441074189804e1bf47c3831d041e3e14111830107363b1a0b4c0270599042e2f5806881931784763402f805e042c00b80c9008504d627382d3105104860f881f323f50326017810b003a026415d402f8216005c0c481ab005e0624085801d00360004064812108c604e2090c15b1bed032600e801b0192113c09040c99d8a04d46fb408d91721e02017c1890216005c000802f019236e4150835904b61e347c3808d1ba50326017818902160074000816904ae0a841ac825b0f1a1e4c7c380c9011a3b3212bc189034905a6085818902d107961f08f70805f062408580171b86042c0c4802f0002095c15082df01921e043c981e504ed032623187d10e6a209c06484e303760dca12bc1891e7507960f2825685bf007475e427d87c23b3a0b4c09902d100be0858189002e370c100816901d200bc7aa4169803a05a476241898216005c00d80010312118c29e8fe705be0f841748d71015701cc13e828908aa234405542e9803a006c0748073013237ea16fc10b031214f40e9800108c63f9c00b801d07c236f404c8eb683a7118c15081d285bb0c7454942d983e207b418142d1854223f20e9c42b088a07943f08f8704ed06261cd82d10216074c16c8017003a006c16e8e351d92373c551807304fa13840c482af21fe0dba16ec53d05a608c425442d9802e006c713815b1b810b4e40087b10ff23e1c000820f03d307a486e42d187360f840c78233042a0b262f08f6c82d300cc218801115fa01da0a2c5e11bb1042e168817b02d2042c01583fd0dfa402c7c384e30bca1b6439f870f062a3e0c14b884f0c5e124c0a284770b1e0b7a0b4c2d105921904085802b0e063eec16981691fbd0b4e0c382d182160aae015828a84cf14f486c410b82160e6c090410b84ce0aac16880730306042c2f08d7f00460a2a168c2ab04ce14f40c1845505661b1c1fd84bd09521e74400802301461ec46bd90931b010b3e3ce84bd06d60fea166c3591ff90af618e8aa51fbd099e155802708aa099c1fd42ab855605ec15582bd0566009c3848781030e179c06b82c7041e0b262f08f70858f080411084c4857b009c7188f5500061d0402584bd09c20ba476242ab857a0aac0d442bd855619040258383097a13841ab853d09521fec3ac8fd70577178472742b38c8a17ac06942ab804e0a2a153c357052b19041c1428b8096099e25e879c84bb004c8884253804e004c077842304520722123c4e71f4108ee2f08e80846717847a1422f98a20dbc15689e6845b0f84730420b87c23c020fec4211ac600546f641f99c02004c6cc41eb802638220d6d11f0359079e70080191d25078e70280191d2d077e0138d7683bb046c6e1414d897a12940a641db8bc23b320ecc3e11da507462f08eb4839f178471c41b981f637e20dbc3e11ec106d62f08e76835b20043e980818102129a0d5c5e11ba506962f08f488337139c84b40a38046028a0cac1851b9906462f08e3281f3009c64b81e701f1063e2f08f568317009c07c41878bc23d6a0c2c02d0021060e2f08e8482f71784744417980ea0afc1334171984e10f20b6c4e1009505a61ab838282c3))) (q (q (ReplayFast.packedGroup 6 0x1641bd8e888357079402c81aa879301640d2439f86b20084384839e826f1aac09b819c878f3d242f08eea878b0c7484c42bd8e121e043d782bc8183356c84580c10ff61e3c7fc432d8f261ebc1968ff8813f14ec04f43bf85f6153a1ddc35d063d0ede7ad85e11de90eb6046802f1e090e9676f83a38bc23cba1b0c70d22a90c0e2e180f485ab38b402e8f3e85a70d5c7c38d33227908f602583030529042e7c582f880fb0ae419f823d06c201f202cc10b00b1038e2a0835f1fad01a6368862e80b3038c02c806908d60b4c841840f082641f421a845108aa15342c982d4873f08443d78297216a32ca1bfc02706fd0e5e0af8268865b0a5c1cf42d380d213448e782d309e213dc209832d07e10e463d882f8871b0c041ae839c870b0e1400a80191ad10e166c580131be50bf617e8d8b002e3a5217ec01d05f90e0e6f780131b0d07f60fe8421002e00746b0437f854209521bbcbe504da47ba1b5c36b1aee00746ba436b802e0054722436586ca005c00d8d5e86cb35dc0098de086ab36a40098e0e869b190c29443479b66004c70c4345868635c400c8d928687004c00a8dfa83db000418e81ed03e642f4107433b9b46005474e43379c16004c6d243358bc2376a199c35d0a82353a12fc31d23dd038e2f380e2838f19cc12f820e8317325c7db818a81fb08ec72c40e389fa00f4237803d023613f402c83c901fa038c25981c703190cc605f8acc85630dbc158823c865b112c1fa432b8bc23b6a193c45902f90c263d7879306110c8e2f08f2086331784736431788b22b32184c35b188d089e2418226858f078416342d389a2123a168c03f066d08be03a822e80df046c037409181221542032c065189d0a762f691f0805f07840174051804e0142121c3530959089e2898242842b072c39c419586ba20d45664123878e0962054cd9f0026381a046c39b005e3bd477e80a907c23c1c0468eeb005e3bd4783831d00562a4c703801902da3a62046c02f0246397404691aa8247015c01790930f523e1c44e8d9f02da03fc74c80191c0d02a6015802f19ae1a7c0548eeb07c23c1c18e81231cba118c18e802b0e0619cc1f6870920163eec213878109d23f7c10782270c06044c336412380ae00bc03a8185053a367a054c02b005e0f848fa8f06814b115457e83fb083e12f41234095a27220a202bc16d05a60294091802f07c2015c74b81511d39015e02b80a502460f8400c8015032a02a404a41618256129a054c0a50246015c0a8831d000200bc0f181611cb62a4c10a8ee8812b0f84003800b005e3c04704853d012a398423182d1019a3bba04ac10508aa46b40258095015106560178d9d1b4605467f684e70ff220a2091c02f1dfa00bc02b80a507c23c1c18e8123042a131c45c8aa88247029401783e11e0e0c7402b8e990032381c00a8d9f0002001c0058e5d020a048c2638aa919f20afc3e8845901c210240a8819482470d645f2826d08aa2372052c02f024600bc02b80a50bce3a5406b82fd802a366a091c11d183502960528123005e08b61f08ef90373139c84d4123805e3bca06ac3fb20f202a202bc117005e015c06a8e9905be031c74b40d580ae035409180c70371082e3d88fde8373048c0dc820b005600bc37e8fed0f3a12f41fc841f07de08b2105c02f1cb607d601382ce8373048c16f81618a7a001c005802f04160c740db8ee9057e19d41ab8fdf1a9e1ebc0dd875d0e763f5c0828e04824700bc09181e51df9048e01587090f021ebc005802f07c23c1c8fa82bd1dd5035602b802f014a035401580c71de5035609180d51de5048e29e819b02330f8477c40d586d61b1a052c02f1de9015e01780571b3e0b7c1698d9c80af015c01182cf004600bc3848781113a0f847834057804600bc1679124805f17840528017003a006c06a802f0246046402b81608233048c00b801d003604646fc8d9108a606c2091c01d02da3b32052c0a5004600ac00f81230bc2035401781b903ea01d408d801083eb3d0c02c8dba83733d2401581151ecd02960dc80a507fa00bc0ecc035008d06e609185e105fa00bc38487810f5e06e433981f50e121ebc861867483730c0475a8075057a0762052c0a500ae048c2f082fd01aa00bc7a480751ece1c243c087af057a07547b840a58372192409185e105fa00bc38487810f5e0c2408d80a50602046c33983771ed90c2675a8ec700ea0af437b8ed28373048c2f082fd01aa3d9c7668f49060219cc0dc412385fa048c2f080d508d60c22052c81f09fa150c2a280a520d10c261cd8f6685fb03542f0846b1eb505866fc80ff1b210296324881f0a8613f40528160859b1b341c642319f4a1ffc5e341b78a7a0d64859883b202a353a072c017059d035611881b701aa039401785e100560b3429e867507c20d5c7e99164846306dc06a80e5005e178429e82fd060219d41ab82311f9d0c0e25e90d285fb452c8cf42f3897a0bb47eb40d58bc206dc07280d5005614f41048c23003a0c0414d819b1f0a138c7a783150e7d0826090812281ab06dc072853d01aa0c04166802304120d6456482f7017b12f43d780bd07f508267a180c71b75035661181210126008c02584e101a906de07282090bc200ac603853d003a06da104c0e50bc2301c16680231eae031c6e24195883e17ea072c5e1005e065403a818502da) (ReplayFast.packedGroup 6 0x3bac67e831520aa0c5e19987af03763e9418b827e86a733fc1ae839080d30dec3c3806881b34344221406986a601a4119806919fa0c541a98087001600dc0db818e80d30d4c06c84f919fa0c54034853f06ba0be43d781679f4a1ffc0a9c45f095101a667e82c30bd20ca40348f5281b30d4c043837d08fa178464e8cfd05860ca419f816702a603647b0447d99fa0c540058037036d02f617b80bd1f9d0d4e04385e919fa0c5423e83531de63ba429d83aa86a7021c67e831508fa0d4c773910f233a2a5a1a9ccfd062a021c0058037036e0d4c0808ef888fb002c01b8efb036e3bc223cc01b003a37d21d4c00b06be0554537819c86e3006c00e8dfc8553006c00e8df0810f0dec043410784923d7a043c479020d003667e8315058602c4100847d001a3cec1ae83330a820be45ba87ab0752214c15486ad010e1e8a006c3150bd20d7c0068e290a820be41b891f8801b0c542f0800d1eb511f67a68e3d1ebe09bc62b4479806e011a20cc4191de111de1ad8a5a88eb05cc267446fa3f23e943ff820a88bf12f485389d688330b4477d4353992a139c22c85e908310d261248ef4847b0d4c1a48216820f041c11e43c78a82117a11ec37b04790b962208d431fad08f611e82e5047a0f1c236c2331dd10f1e11e83c708da016c064845f0bc2055c719446d847a0f1c234c5e11edd0f1e781853b0bd233f418a8ef307570d6c82a87af06e31eac7d2878f10a60b2e1938444847b443c11e83c7047a0b2c1b8840b01fe076c2a0845f039d0dc61b881db02ae150422f801d1ada11a471443719da2375c00e80250e1247e47af42cba0863a647848cfd062a0b2c784835f1dea415407f87af04c2381a165c35f1d3200dc6cf8011004a01c48028e06847b08f416582c319fa1f8c2f48069862a01a2165c23d1dde3bc467e84e7062a2a5c773423d88da08f206cc53d062a139c64a80d910522e2c528845908c21fe43fd88390f1e19c433785e10da21bac1d5851b068218b434a85f3108221341b8886917c61b54165815488db0b0c2f48cfd062a11bc29e840508da01a62738c95105211643fc883900d219c2237c5e90a7a101417e846f1eca3b0422f81571c5911be29e84e703363254012845908323722236cf651d82117c07f8e2c880b47e47d287ff231e20a409084050e1111a60128092847b17a467e8315006e055c11e8ef91d2a3bec70184e708520d7c5d1831e847b20ec631840509ce08f2233c53b20aa04fc84c87af080a3ea222fc26f0935110618084b68877139c760434b8696093c22082ef2345077e21d81de8673046c19c445386ae10fe29e9004887b046c0d7412986ba14fc01091490e121c0c40087af0eb604a4845443b8042008c72a4129833a04a425b44379d2600546cc44339d2e00546ce43dd87ba36920b4c4d102d241f2215c0ab03f90f061e08e9088430064133441d8ac60adc1b18ccd045d102629e918f08121f9220dc0191d3d105625e821288270d5c5ea4411802a0b3a091c53d004a004c44682c1158a1d6c3c98122881f2a9c25e904d03650ce627f8338881b1f4c3f48c3083d707ac6d144099f961e5c10943ff805200ac72a43f5805200946bb43ed89be08721c9c3151159035622a812f00e204141c980d483af075c61490fa87cf444478243e38f2204947dd84b687bb005474f439f802606f21a8c02500264502139c35d04e50cd61ae830f8a7e3f5a152ce9d200a382214ec53f070108f674e8f0f1c1208f4139c53f200908f61af8f0e837b009421189e282e7032c0f285eb007e08f40b98329037908f61a8832915e20a72105d08b028b14ec25e82a48197082c0658249005e0ff40a2801700461c2c40087e90bc2354c6aa8f770a7627748458b290886142c2c0847b0ab60c3a105c0cb0416007c0d5420b8196082c01181aa8417179c12480cb047a0d741058cfe847b00bc19a414583ca0512065c03d019608f412482730602178479a85e7073d0f2613787ac873f1be425b4273819608f412482730bc23cd47548e6d0496138429d83fb085e111c228847106ba32fc56384e30fca10742ec86c084e7032c11e8273002e0924010870b0fd2178479a8ea909c214ec152d02b07f5032e152823d0492178416880cb073d0a961248273002e008438585ef19fd08f615283010492016429e823c854b0a942f0816d1d510a9634f85e107ba0f2415243dd8bde448a1e4c2d104910e7e1bd8e7684e707942f08daf0bc209cc065824903ca0b446dd42738bc207941398dae866b079419a40498042012459442c78ffe2772152c2731ea1092602c8147054a3c1c2f58d3f04910a9602c81e5028e367c1638249063a008c782889d0f022a4c1528e06858f01640a38edf049217bc69f85ef0492448c06541ed80e617220d5c1ed01a1051e12481e500b2051c16381ab002e008c2f087090f0207541078f70828f01641d281ab0492079402c85ef007e456415c91b91566300418a82e704ca0d5c17c87af028e05ea124c1e500b20e7c1e48eeb06b23b7c6cf8f0504920eb4114904306fa0f721e4c05903ca0e7c1e481ab002e47e4384802307490f761b68b2a87933c546dc802f04420df47a6836d0a820d741248b2a873f079402c83c91b3e3bac1ee839f06f639721eec059002600547038e9907a7115485243c9879206ac2f08017073e)) (q (ReplayFast.packedGroup 6 0x118c106801d0bc20f4c76a41dd88c6083400d81dc839b17840f981f11e9223b47b9417d8fd2275a01bc037021608ea01bc43d021605ec08580430062003c2f485e11aba04047478e8d0a762e6c273845913ba1fec3c78853006e05f473b403795661bcc18a803683073e943ff870919f6463a0b9c7d3100205ca0bec35b02f905fe231814e8087010c0bf82fd07a60ee20bfc0430476010c0078c6d0fd205fc6ae8183039905fe060817e839b03047b1418388460fba0bfcd5d1b91010e0bf804306ca0f4c1b5404382fe010c0078121002e00740a58d8882ff042c021800f099205fc0c18025080a35f20c1c09302ff35e401287031f760f2c0bf8e75069a357472384411cf505fe89f853d09c6139c73c85e90c7e0ca439f86891cf61b445cb417398064004253416386b630320a5c4e104250506385840c808700ec021800f07fa011a085c00f013f31b420640438856010c15d809f001e31b43f480c188c62b32021c09f0086003a05fc75d016f15047eb4043816e010c1c640b780520e3204fc09f016e00740b140b7801e027c05b8e531b2a09ac8dc8073043e37f411884231da902de007809f016e2acc18a81cc816f00a40128d8280870094021409f8bd2448a01fc267001f027c018800f007e3bcc6ae8f03017e02dc77480991d2e17a42a083ab062a087414b8ff907c6018205fc00f007e396c7798d5d1e06027c0188cd3016e3ba408580bf1d2e17a421e8efd0a7e318c1d580c1062a12fc260821d052e45dc11f858108ba0e9c33582f4817f026404f40b7801e00fc04f80311cb635747818ef3017e02da094c07304d502fe007803f1de63574781809f00622acc18d831506e6065433e814a816f0d745598315066606542a080bf016d027e01d800f007e3bcc6ae8f03013e3ba46ce90630216004c00a84331c0a04a477e84d30fad04a6007803f1de635747818ee906b614fc2f483ab18c60c548d084e3043a05d414b81bb06ce3fe2085c35b05461c0c14b8fbb0bd20fb204fc03b007e003c6ae8f030a823bcc1ae8d9d20c6396c04f8efd016e2aac70280131f321ebc08540b79d2e401410b826a813f00fc0078d5d1e063bcc72d8d9d20c6027c08e80b7002638148d08536816f45243848703234208f204fcd9d1d2e10cc094403f813e003c0a08ee700b23bd46ae8efb0a7639640f2803f0bde0df41b6835f198633fc3af870d033e170421680b7052e27848c682188283003c02c809f1dea357477d853b1cb207946cd803f0bde012417e80130512380a04fc1e5001e35740c1805920860d2404f8173023a0d7403c803f0bde33fc0a0875f10ae04da0b9c17300b2003c1a482d1086e05fa0c1c1731aba003c02c84191e1105ce0f6809f871601640078183069205cc10381ef013e004c0a0832d1c0107be0f78e56840f36640f7c1410659060e02c800f1aba398c7848e0b1b4a10640108013007e46e410f8231168644fa0a0c53b1f4a1ffc0a0844482ff092401f85ef05a233fc72b91491b3105ce124803f0bde2acc18a8352801f05cc007818e827b1d6c7dd8206801f05cc007818281df14fc1ae82e4801f13240b9827f001e093c2f08f431ece17a4573833f056203bc76384e1022e05fc8da40ef8a760d6c027c3010179003e0b98d5d04fe04f415a804f1b963b147a0802106b60f4c0078e30809f178429d81ef002e008429d8f990e161bf459490970f2620043f4871d08ba119484584430a16156c2658809100a1f643f58425089203bc23b804f1a1e17420f7cdb71b1a0d6c85283d3088e0adc0f78994856b35740b9827f027a3d1c7658dd1214a0f4c22383cf1c6d054e38490ed0f5e47da09ec01d08d20ad429d813d003e1c2c40087e902a504f62f485e102790ade6db8d6b06b60f2209ecdcd027a3d0a15ac01d1b963d047cc835b0f5e41ca13fc17304fe0ad42f080991d8d0ad613f81731aba11a42f080ab00be37340108f9910ae3d9c38587e9100214ec4ee908b1652110c28584590ab61bcc26586d110161aa4356886506f21b2a144c07306260a245a2844d163109fe0b98d5d049e007402d835d08821ebc3ae8fa50e120cc40cf424f82e63574234417382e608ec0b98059030e093c13f8017013f008404f427f82e60794485424f9aba11d2103cfcb040d08f640087af0eb6081e1ae853f13ba081c17c4231804208c2103c393033d05261038148846303bc0e4422f9f8e454a10bc0731c0907762f08e4082df007400b8d9282c7005c6ca413b801a046c0d7800c81c31504165405f8036005c6b5400d801a017c20e82b70ac60d8c117823d0276176436691c90cb60d2c10b40dd803a005c6c740958c82012c36681030b6d00de368803680bf0b0c64e8cfd001a190414a86cd00be0e1c42780dd0cb5021e29e804b097a40a425484470ff645848d640698a7a08c48fc405f8c820a543668387073100de27380950ce1003600682b7010e002c01b856318fa0da41ea83d7056a0ecc1d7824f171e1dd4031805f0c6e05ba006c37b00d2021c1b6837d0722003418b8f55022e33f4161800b006e3af40b1801d04fe038422c810503ae00940ee4317810e01a467e831507523d341ae831705f10ea60438069072233f418a837d06da0034205905523f21eac3ae8fa50f1e15044eb84470751102e034840b072301a40438f091dea) (ReplayFast.packedGroup 6 0x8c6c141498dfa0b4c1ce41078056041a097c07507a21cec24a83da823b14ec1ad82f70f5a1ebc3d58fa50f1e214c1ec84451ff21aac23d82990fd90466299833881e70c740794107804e3a0a04dc023013503ee136825880bf05b402f40c38056030a079c35900560dda068c2af06ae44f205dc9d7105612da02fc34d0402019402f409184421a0a03fc1d50195017e048807f00be138405d82130bc20ff40ec8e88817717841fe80bb01f6001402340bb8496107c8528497227613841fe811d0872171429683d30176457c8b2812f180d017e03f8091227603cc04c83d300be17846e68f571eda008c06840f380fe44ec04880cb030e44ec06590a5088e092c20f84cf0a76110c2f087e101e63e340b3407f80fa01fc04881a5214a111c08084f9019617847a88f431e9e139c214407f8122052403f81870232076203fc24b214a040420f8447030e041c2f08e8900fe3dc2083c1071ed605747454149812203cc1e9824b214a040420f844702920f643f08fa51f1a17840b181679ec240b401e8f568293133c06585e11c823dbc7bb801b035904be1108c0a818b14ec0b3830880fb13842a8824b189e429418880c50c1601f201ec03d0bce0d3c0a4828f21f9024601b8201022e00d4097837d09c2092c0ec90fd085a03cc05d83f108e2060419e81c50a0605d43f985a080cb0194048415b9ea63d1c0448f4c81231544627809105ce0932083c059020d056602c8348828f05bc19d413f801a0e9209dc2a903cd049e23c81e281970784065411983c2051a048c3110121043e0068ede80f302c403c40d78276003a066c1e1001d0036006800e80fb14ac1214037806e01f40078037019a396c1ff8e5501ae040473084e702da012c72284bd048e418420f801915fa378206bc03701ae3914731800f019a396c1ff8e550a76040473084e7212e00640528de081af092c20f90a5088e00dc731800f019a396c1ff853b08861f847c68c0302023982066c39b006e398c0078e55019a179c06b81df06d602e2066c0371cc6113c8528447001e00dc72a81df0a76110c3f483d306ca1c2a01bc037019a01e41a48efc80f303340078079021e0e6c76e410f801e01e40668edd021e3b942f380d71b2e0f0401080b8821f05b40078079021e3b94066853b1dba429422784471b2e110c01087e90e16004c0938dfe821f01e40078ee50a763b6485284e11db6111c1ad844308521f947dd83cb0d824154356866b204d01e60668037004e01e40878119027e3ba477f8057051610cc0ad81e2827f04fc219810103263c047798095063a104a09fc2a1004e451c1518c970fd205c208ccf030232009c77980b903c6040416e8f0082333c0c77482a10a763bcc1ad807f1ff20564780410f819a01e40b68f031de6040408c8f0080f301e40fa81e5085642941258497085e03cc0a440b98e161fa4400820a80f3179c0508037208601e42f380b901ae0f7421b916f0e1a00f467f40b9804e1c2c40087e9178d01e601b813f20860df40f2836d214a0f4c223810f00f207e419b87cb22ae0a848bb80b913c104fe01388251589049e01e81170a6d01e603c8d9a81e7114426e83fa819b00dc00780cd1dbe0eb476f8ef51e1222e43c980f31dd644ec7838119863a00c2079c2a11ff10336066800f020203ca066c0370232049c06691a711723bbc78587810f260a841f9825b1b4604a61ab8193012903362318029234e04e474e80cd1c1200640a04127806e0f8408cc10108c600a408c8463041a3c3a08cd0431fcd03ce8d38ee28187088c0b94037801e073c23584d117ce016476e803700b20d347818f0100fe3ba418e815f004e2a4c0f182bc806f01647794031804e0d740ca833301861bfa007c4c9006e00c472c8ef5001e118c079820d1df503ce00780370062396477a91a7023101e60098e028063132401b80311cba01e4000800f0bd2357473180f31cc2139c7da8123888e10a203cc03b006e00c403c807d887a397203cc0370062003c2f4807900fa395c6ae8e6306b6119c18a821d01e60a5c730825b09ce0b1c3c9407d806e00c400785e915660c546ac8e6109ce2a5c03e8e6280f300dc018800f0bd20fd403c8e57027e398c1f091411cc1042e1ac812280f300dc018800f0a7a066c6ac8e60807f00a40bf4031899235740078037007e00c403c810b0bd2049c206870d0f620ef47fc41279e12469c0808f0e82173bc477580a98426118c0fb4079806e357401f8031001e00a45599043062a356423181951e123f9c78740438836382a01fc00f006e17a401f8d5d00f23c2423180431dd600ec0ca8d0307d101e66ae810b007e01e400780370086410c8ab8463231e1f943ad8fbb1f96067417c82f70952049c2af832f0ec5010e01d8128807f003c01b803f0152010c23181a90026382c1f281eb1ab209e40bd8e008353118c6d283e503d6356413c8d9902f70a5c8bb4043807e003c01b846300520f840f584e7082a307201fc00f08c600dc01f83e71b3d00de01b81cd047500de02181cd006e00c40bd81a9003a0484094834d1c8d05ee02181cd001e06a40bd8031080a04a40da41a9839a06a401b41cd83ba073401b801d069a095a0eec1cd030e003c2318408839b003c0e681cf89a2084a0e6c0431aba00dc00d803103ba073c09481cc83bb357401b800f03ba)))) (q (q (q (ReplayFast.packedGroup 6 0x2241a2417d804e462a083c09d020d05ee011802704a201d431c81e507d505de2a782fb029105c61c2801903ca389a0b3c2fb02c7111c05d415f8176111c1714149a2f2087c0a4413583ca0132096c53d033d04a600a914081e705ec0798d8e823f00ac0138e4a823300ac0138e8681e705ec00c8d6c81db00ac87840e98eb21d6c3fd87e51f8d01be01180151efa01ba041c083033903861af878f1fc6214c07040e782c60e82040c36f051a0902036c03100da02047148e27010b04040dc8e2c8103017c00c8ebb1d7a040421d909a80db00c40368e2f1c52389c015911f00df04c43f4814480db00c402f806d00560b3c75e815b1ebd01b6018805f1eb23aec7aa853b0b760db41be849f00b706cc5b940559c6200647624031809a0794036846b00da017c02d8055009a00040408e25072a00c408f8e2280630c74018819506661bfc0378de28103000400c8eb90102047c75b408186ba0c74018819506661bfc723806f88b206ec14b802d02be03aa036c05b00da04040bb406d80be016c02a806d00323acc04481011d6d01b675880191c39015621e805b00da017c015805500de447c400802b00aa03b2037c02b00de0b3c70f406f80560404040406d80b6013402f843d1d6238740d18f410a7a064c2dd81b300c60254025835705e5018e1be836d093e2a9a02dc04d03ca018c000805b009a01b418e825f04da04a45f2406d80be4324037806d003209f2036c3e11c75018e031817f00be43240368ec480c7016c031846b00560a9c0b7406380b6018c036c46b00b5018e08c818b0d3e018c331831d06b2431c0d190930e562f943a4875d033a065c3d48299053e09b413881cb0afe20e40e081ff02e21da43b882fb0f7a21cc0968341037e19b2031c3e121923da202dc05b00be0214031806d003243240798ed1023e3b5a036d0c9087a38f2031c05f000201341ad830900da0dfc12a875d1f4a0a5c07381b500c6377a073c00106b6095414b806d06121ffc7d2875d0032059c09a806300ee046c07440638a8211144eb819f08b2111c0dd83f700c6039a0b3c1e1023904d6079809b820238ea042c05b00be127c863875d1f4a026c042843d0231047600c811d0a7604ac254409b9d96006471b405b82fe026c0c5805f1bce392c02d81348137013402f8167050200ac8638fa50ffe026c02d817c8137047c08c405ba18e1d7424f809b00b5059e0bf804d00be431c7d287ff02ce04d40bec22f219206140af8ec482cf036c08c4135a18e127c06d805b80b6098208cd0c91c61026e08c8fd6809b00f4026813500be0e146e0809b02ce11ac6e14167805645040c4409b809a04d46da8d691b8237240b3809b1b85059e02f8d8b06be0a7209ac04d02ce04d42358c4d1b7236dc04483e11b7904d60b3846b02ce01340c0805f026a00648648d8e826b3134864805f1b1e372c01591fd1f0e071c09a4167887a01340b3805f1b72359c6c48dbf06da0df445483bb0a7e068c2074167809a05f402c81a91ad603cc0b341a980be06a400c8d95036b0d6c184875d1f4a02162a0808513ad06a602c805f035237446ca802b23fa3e1c0e3811f1bb906a602c805f06b60c243ae8709005602dc6c6417d809a00f40be4181a19235b20bec17d030200646b980c51ad9060602f8d8f018a36520bec17d1ad605fe015828082fb05f401587090f02071c18481011bb905f602f8d8d1ba2372c1ad83090eba0c3a0bdc015002637da0bbce1d1c3e0224711415b86be15041c0414f8e121e4c385885906b614ec193814e809b013401ec5bb007902060408f4a819f00540098df081033d4c1398eb680a71c2c400835d211614fc25e9196809b017c02683850102012c26a84db08d6008c0bd815b0096135426d84bd08d61b34011870b100205dc01180030e360b043c08f5b045209741cf842304a609143b581c900a6116427180cf1cfd05ee02584bd0d9a017c7aa8ebb1efa20040bbc4a90a660e3c36f80968103017c0268385004602047178e2702b641f4223870b02f9056e7149141020238b2040c0810137134483e83f908a2112c21c85bd0a3e153421a408180be01341c2802301023ce479d914102023cfa040c04d0046017c1c287090f02000c38d870b10021f4c080809b02b602040c58e7f03ae11647ad8229073e108c122876b09c6072402980cf852e0c54067415b80be0e14011870b0fd220047e38f5c8137008c38587e910023f1c7aa404d81360132076c04b09aa136c23584bd0d9a04041c780ed1e95026e235802300be026c0ad80151bea37dc04481010689056e38580551002012c26a84db08d612f43668101071e38ec076c6df040612a204dc09b0fd2012c26a84db0d9a0e3c2df86df0872025c84283f6809b01340ad805f1be2005401180550202388a067c0ed02ee033a0adc02300be0a0400a8df5020203cc1a1404d887a05fc026810102b50136009802300be05fc384878100061c6c02a804d04521dac1228315052e05ec129842304ba06f40e4805309c603b40bb8459019e040473c417b80463d041398eb0809b0134009802300be07842f18f431d6a346c0bd8f4882df05bc1ce417f8026008c14040cf8c46033a0bdc70b1002422c0a784bf0982118422d881a82e31bac3778d41063a19b20b7cc4521d9059e08f8d7082c71d1c099415d804e) (ReplayFast.packedGroup 6 0x7c81b409f9ffe03d204ec5e70bca17a457e845507f614942f082cd1e6610e48d380d51cd902162f385e900c6019a023c0630bce17a402380679e52178476e404780c602342f285e9008e0bc40338daf1dc20094072406780ce1784772406789ce27743fc85e11f1a0dd46cb404780c617942f482f1011a139c03185e70bd202147708f3507ca2e6c7368459005a16ec06a8e150852111c02383f71d52019c1e381c504c63c5a042c08d09ce018c2f385e90bc200dc7728b9b08b216ec04280d51bfd02164ee87fb0eb200dc0168429088e011c1fb8e9100ce038c0e282631db1018e04685e70bd2027c031809d010a432478940858326153c17d804d010a057c796409d8bd21794046809f00c6027405790c91c2e3c6418180651cde1084755409d8bd2023404f806309ce469c04e8303219202bc0c98e0d0a7a20a465f87fb088e1d641fd8065097a3a841dd8fd71e360d5c04a409d813e17a40468cbf2192111c1718e6480c7018c04685e50bd20a4c04e8f331b5e0d4470a409d8bd20a4c031808d013e179404e8db11aca139c29e88290ff61d640328d871fae0d5c1ae82951b6502761498423013a00540328382813b00948a083ef1c2e39bc085809d1e31018e2f485e70252018c7894129811a432404fc5e90bce3c7404f85e90bca023403281331e6636bc7548025025104ce0328f231b523a8c27380150379027e2f385e91e3a17a42f2808d013e01941498f231d46383c79284e707ca277473387fb06061d640718f10813f17a40328293011a027c27385e91d46383c29e88290ff61d648c98294813f17a42f28f22811b17a4046809f0266007400c810f028b0a4c7094133811a17a47538149027d027e2f4808d028a3c54099810f0bce3c9c1418179013e39aa0a2c08d0266043c2f48065028905262f48064828b17a40468133021e179c7538f2705263c7c7098359218e05bc3ae8ce71fae0134299805523cd04ce2f483a3011b009c2f2808d1ee21784783408d80be009c2f38135011a04cc01b8e990106050e00c80d51c0d023602f808d0bc23d9c766802b060219ca046c31d004e3bf401b8f05011a00ac784906b1dd601d415e4135804e0eda099c01d03b50236013808c823f0f140374119804e3bfc0178f6e820f079403140fd88823cda07dc1e1003a105a079d1711ce1029e08280710a820d7c05340d980de017c04d802703ca0bf406c80eb8046242a06cc0d9013600bc2f080b91ec5036604d806f00b2061a04dc02700de016477a803700be3a542f38bcd03ca138c6cd8f7d100227740508efa80df009c0378037013601bc01380fc81a3178401b409b85b203e2037c06f031e017c04d806f004e00ac16782fd01aa074a04dc06f005e026c005843d1eaa3d7c015805f1d7a007438487010f261d647f1807a81030074064406f813610f40138ef500de015c77b406f804e017c74a8efb00de366c06a8080814f029c0d0819d034e1d6c13687e501b1026e21e809b031e061c2f081010056009c02f80d1005e447c40080eb1eca139c1d8909681d746a44ee40d185fa03fc0e9409b804e10f47798ef5045a017c0048080812f0b141d9873a8113009c02f80891c0a3a5c78180e306be1d6c18f87e50289022601582cf00be009c0dc806c8107367c00a8e988103009c74a8ef31c06056c77d407b8a820d7c56685c1033e116414b81bb07a101b674e80191c11010e1b8804280ab025c1da90e4809b0c1c02a4031855a03aa013c293004e08040f2804c804f017c013803104d201d408f854f061a0bec1418d2300f60804031819301020214171844700da080403181930506348c2a7830d0102021402f825f004e020a042c3630129020e13480750b8606bc0808e511d9e02a476b4031806201ee013805f1d7600ac03d85c3035e09a475e80750a7a39242318fe702023b0203dc05f004e3aec7578df302023b0403d81b91d7901ee013805f08d605a4761875f0e1a447c1af854101060552036c0bb1d95009e100802703ca018c1498135004d01360268063850645e40ff90cf05de0c341eb82e123460da489e40278526009a02ac28d22b60202013c0550946018c03682830a9e09a469182fb061a01d4013807b003202141ab829502ee0d7408c408585ee1ebc3ae83de80f709a4141817b04be040471a40279c4e39f429e802701a24012036c06300aa00ac2a782fb00da052400c82690056153c17d8149011201d418682831a46128c89d82af01e637ac89e808101520d8c721406da2f2087c015806d003201ec14b8453227901b6134807504a2379429e84631fce040416a40638062015403685bb0946017c79c81711c4e0b3c0118dc1032606cc29e81a300c6012c04a84bd06ae3f647eb82fb0eb607fc3c880fa80db0154251802b010a006438191410e8e013418380310202050c79f813300d90216018808480ab017c0bf81810136170c2a781af05f60154083867302023da204dc02b0506170c2a781af05f6097c04d8019029106060bf8181072e3d520c0c181003200ac2e1854f04d206bc17d80751cfe039e073900107dd06061cb8e2882ff00c40bf843d1ea905fe080817f00320134015870b0e061d1c1838143030204ce32086cd0096196c25e82fb026506060b4806d1e7505a63f487d30c8605a20bfce291f8206ba079c05f01e6)) (q (ReplayFast.packedGroup 6 0x46c021805700b6013c094800700163f543d78063003a099c02a867502f20e24025810106d20f540e1803108b2325407e8f2280c7010c09480570bc2458a02dc0570086018c09491c480af046c0168063008601b4037812922ce14f402b81170526460c2dd8e0d06da0df4048805a80db002c13480430252013c08d800b006e00b415f867501a631f4813804b192a0da422c81c305ad015e02180630252002c76d82691e21010e02781170236002c013802b00da010c01b867506ae01e474a82cf087e0bf470181051dee015c043407980da009c02780430016030c01b867506ae046c08b8053017a44ec74e404380da013c0158027022e002c01780790a7a0b3c0f9811d008501e6036804f0056045c00582cf015a074a036c063009e01a401582cf003a17846114069804e01b4773406380f201a40278063025201e408b811b1d46020470783c7014d02060278063025201e408b8ea3003a04a41338055059e009406a8da880f3013c03c8129009e018c864811b0102029e0258f24810304a4031853d022e3a8c08581a30526383a03cc0630252046c76d916b006e0d6429e804b1dca020408582cf03460f340538dfe80c7046c06c835900c600b403c9183017b00ac0139043059e020605e812502560bb40ce4079804e018c06c8359022e14f47e981011d39018e10480d8809f020403c812901a2013c013835900c60404780408180f204a40688359022e3a9429e90c9017a0c0476e407980f204cc29e8081009e00dc7798ee90cea0d5c031913b1e01013e0c78117019214f4027835d0bc20462040c129022e3b7478e8f1301be39a47e480bc80f304cc03c8129022e051c752808103e9051e00e81f50a7a04a408b811b1e3a037c05e804b06ba3cb2099c1290016009c1348f128253046c091c09b001904761ae80bc821b046c0254043815a010a085c35f01d2067202cc05904923c7a081c29300cd03fe05d8f1c81f7178479a40df9d4a0c0478e40db81b60a0478a40db80963cc41ae83bf0739034606c8f1c813f18b4201862a813b0acc065408782f219d41428086801f003c04dc33f00e1015673680d11cce10f473580531ce20314732854f02ce0b8a026c05500990256013802f006d02461ac91c0811b00948a04087812e0da201dc33f0076021c674403b8076344419f836f06420232002c00b000a04340b5408d8bd20cfc11b821a808b007402240898f0e003a043c237051a0c2a042cbed001901c66ab828d03f607fc186823680df003476c406d804e01b40808eee80db009c0368eeb0cc6014c06d406d80a6009c77880df1dd9014e235804b805a0282023c05f1da100b62ec85e5011a011c016804b00de01b42f0802b00e2007401780531eed01c6180823480db011c0138037011a01bc025802d0056017c2f28085011201c44008f7d0e16368c06a806c80e3011c01385e5011a00b4025806f00e202140448ce10056017c048870b0e1221643c987af010e3c3c29d835b05f23fe417b908b0d560f0c12c4087811a01bc04380708123009c01b814700da047407f80571e1d02260158fed0f521fe437e816121b90216038806f005a011c013808d0bce179478584e7023e021c7864071808e009c01b806f005a02342f280711e163bb433a83570a7a3f4a038c047004e00dc046806f005a00ac2f28071057e19d41ab808500be009c29e9121054902167f687a91fbd01c601381511ddd01be0168047004e02342f385e500e2021403781b91ddd0216023802700e200b404685e51df214f401380370056017c2738fe7033620a422c87fb0eb2027c05281fc80e31784023802f011a012c016802b0bca3d8c7b0853b09ce0a6a025c02d008e017c013808d0bce17940258071010a06e474e4085805e0214017802b011206ac76b40898bc214ec1ad8fd31da5021675c8eb701be3ad2038c05f00e201bc0e84071804e01bc749404b811a00b403885e5008e012c02f80271d2a1794025802f00be3b0c29d84e709561fe47c6902d083e048c1fb40718bca011c02f802700e1012e02f8027009601c676985e11d39012e01580270096030c0b980750f621c2c0f4803680970c74273802b0bb2083c86087810efe0bec3ff8427094e19bc25e868b0cb900b6023805f004e179c01680c91d2d00b6023808d0bce179401682c90bce00bc02583010bc243747b787af0a761ffc25484bd02c60fea025c5e7031d00b6025808d008e009c2f385e5006e3c040168ee90cea0d5c77980639fbe3f543d7402d804e00dc0168f0101360c740318071036d018e04d80870111012e2f3804b0d06179c023804b0bca0b2404880230d0e063a025c04700be009c2f385e51e023bfc6ce8433004608a40358ef2808f023404285e900c6179404a8ee309ce00dc77080470bb20274748804b09b61b3426a84bd071e040c25383570a7a1fe43fd8f8d0eb20dd47eb8d97036237fa04ec16d008d02562f485e5008e0234042809d01f617640b6804b09b61b3426a84bd071e040c56e83570a7a1e743fd80290eb202540ce8e1703463aaa07dc16d01f502562f48319011a02142738063008e02740858cbf088e0b348d69191012a0bac3a8410b89ce02742f4853d09563f2c43585e1021610040b68e1507423aa2085c4e70a7a01d415f867509560d5c3fc87fb1f1a1d646018407025a) (ReplayFast.packedGroup 6 0x422c25e80bd0f22296c2f087d71c29001e02d8323013a001c2f0808a802307c40f987ac800f0014003843d1e3e008421e8ce70052018c02c830101323a9a003c32302420c8c002818323f1001621e8007000a00340334007800a00ec00380531e05001e21e803b000a011477e853b000e3ba406c80390022017c74b802d0756068c1028060808b10f401d80050072001c7748efd01b2017c093802d029d00ee21e8039002200ec13780d9005e017c0228f6b1d8a0c0447640458076178408c846f01b100ee00382328073001c01c823300d900e621e803b00da017c06c807106b600e42378e831d8a0354076804480e300ec036802f00be3b2c00e80f900123a1a036c005001200da01dc43d000a00340814011800a06447024005887a01b414980051c6243247134005800a0044068806c800b00441498007000a2fb402080970bda013403b4011812610f40138f2700da001486280f105f609b447680531ed5001621e80051eaa14f4074801100fa0a548c98eba802301b47ac80e300763aea002c08f0026024c21e806d06b2431c0b790391f32007c11c8e83002201f403881c3064a00140c6809481274324036408f887a01b46e090c91b9501b6149843d000e01f47588e1d1e823ce4074853d1fae014c0844007800e063c0808007011e17840038301002a3db434990dd1b9a1ebc03c806d1d09023e00a800700be0322003c015004e001c01b406d803a4812026c093011e01b421e804c811f10f4047806d014a00b40548f2309ce005478888290ff6014c04f40a980da3c74052c0a5184a3702052c08f184a371c21e84e7192a32fc22c8447005a327467e83f7096a08e424e8456812737140498c2500da3c8204fc0e100b5024e21e806d001a3c82047c43d00da370c21e8f1f184a0032036c43d01b201b479d843d00da01d40538dc280db023c0dc808f00da01d40538dc080db036403680d5014a36da036c0d900da009c0d6846c811f03641008dc701aa029c03a808f005601b4167408f9e5603647a2408b802a3c5a044c641009d021621e808480db009c02f813a80c7033402a405d8056024a01dc305007500e616c808e806b036476d4017857e005c019c2bf00ea0f4401a864d013d005e115812e802b005c2da8015002e09ec15c8ab3006607fc288826480670a0c00bc089002b022c21e803900661a7c00a803f00c6015400f8075005a19d415f8c7d06d20ebc1da83b30c5e11645cc84e300d9005600a80390066005c03c80a900a9005e00081011b62139c44f8fb4802b00cc0128063002e004c00a805d006e02060048dfe80bb019402e8dee80c702e401cc43d007202fc024805d1c25012600c80651d4d00e6019804900ea015401480388093004400f800700aa00e60a0803380c6012401c80330166020405580c70092007c16780c28093018c08a80b1016a030c21e802d198610c402480c7802e006c6b2404980aa14f402488d8816b02cc05a8036818702cc05fc43d027d02ce08380628117014c02d406380a6018c22381031c2210f479380bf1d4a016c1fd84bd07763c72031c0bf1d4a040c708843d1e4e006429e81a3158a2b1c03187df0fca09b4392875b01163f5c0cc8357016646bc02a40bf887a3c9c78e90a5088e012c8148cbf158e016c3f280ff06ba1d6c17d80ac816b01d40084007800e02d205ec007027902c60038536815f001c0ab40ad800e0532053c0070309025e00387e6812b001c8f44087800e044203cc00701e901b600381748023001c008405b887a013e0038f3101f63b9403c805b1e5a013c1a382cf010e03dc0368f1a80b703ec77280791b663cc402d802500aa00241a382ce807700ec06b407380e602b2043c08701e5020e06e8082812747d406c408fa2e60362043c09502b9020685d807b816200da03cc07903ca3cb203cc05b00aa001c07a8f1b087a3cc4036d0c91e490026003800880c7023c221405b805205040a58ead003a006477282931c31013e02782931dc9013e0038111018e36cc07980e4809b0034195404385260d52018c221108d00860908092801700dc1ab835b0cea3baa003c0210086045c08d804f009a009c77e8e99006e00ac0038eeb00b6050c0158027006e010c08d8ef50016447c018405b804e00dc08b811b00863a6477a800b1b3e020c7be80318e0247d43f487590f1e3c1c03d83e11e11001e013811b008600ac01b81171d32001c00580530cea05e4821835707120e041b48e0707aa025c0e18031020a11640418b28809b046c021804f021e04a408d804320423c7c02680db002a36b400c80af1c25013608d8043025200847938ce7015e04a4021811b1e3e170c8a6835900423c9c67390211c26015c02d8fd70a66013202dc1290086046c8db8f1e80af0d6479880bf0611013e01080430252046c005804f1e4e408478f830100ae339c014805500b2453433a8179021a0d5c1c491e720e60da43d780970eba04147eb8e1280b30bfc06a8e1280af010c0949021003a046c78f87031f7611040258f30809f015c0108043022e046c0ed802f0bc23d9c7b9802b009d015e02182e88043010c08d8021004e015c1248f5a80af010c01080270bc20562010c1290086046c0f28dad00b23c7c810801501b6008402a829300ad010e01e804280af2f34239816505b5013e1ae80448087))) (q (q (ReplayFast.packedGroup 5 0x6001800d0002006c01a4001800200dc0098009001d004e01b800d1b2e004c0404001887a000c000800d004e007c6d6801d1b61007e001802700020034009801f0526007470b401f887a009c0068144803b0d840b9401b804e00340214015804e003400a80179e3e36a40468f22802b000c864843d004e003467380da801b10f4091400b800603641ac8703158a09dc3ce913f04221d6c23d855b0a16160414f82150259000e0068015004e000c01b8053002d000e0058005001a01fc001400b8036003400a82df0015006e0068015005e007400d805f003e01cc6fe401f8006002c1ae853f003600740f984b70f5e1eac3ae8853026d000e001801f001a005402f807303a5007e001800d002a009c01b807500be029c17e40038016003400a8027000600dc03a80a71b36008c08a80052282008477c40038016007c0068015006600140f2817d0e061d6c14880030e361c2c40087090f0209dc562803110522b742f085811a6a3a040128dc48067002c29e801f21b208ea012c22700a1007e0068075002a029c075843d001a0054017800b04ee116401681790cea0afc1438cc50c5d002e21e801f001a005402f8025001610f400a80270556020c03c8036801710f4012800d002a017c01380530492001401587030eb600cc74c8e071e12002c05b4033887a003400a805f004e0924002802b0e121ebc88f87e9006600e406084411c9900e621e8033001a00540138249000a00ac0298025008e38f4745830101cd00ce21e85e100a63dcc0068075014e00540138249000a447c3f48053004a2b3422c8032804b003400a805f00e5008689d800c802f003403a80a70012005a00fc00d026a0052007c02700be07f2006c43d001e0034775802701363c52007c03d000a007c0138021001e0154014846302723a84149814100323832010c02100fa007a010c43d005a007c0128039015e02146b380e9004100e600f80271d42369c06a8e0d0a7a03a47eb80a101223c42012c01f007a00140128411004e3a8405780cf059d007e21e803d001a007c037402180a601f46df8db5066a362200fc00500d200362f0843d03c20034003802f1ea210f40f0800d000e007c010805f1c423ad40778f3c804310f40d2401f887a17840f0800d000e00bc3eb8455097a007c0108005010e1b1c7a48f51014604c2010c0090bc2007c21e81e1001a001c0178f491ea200fc73b401f887a0784006800700be178400e8eb4800f10f41d18007064600541ae801f004238340778ea109c20fec22380bb158e40a465f82fb0fca1d6c0564021802a1f5c1e984bd1d420c04544401f86ba47e401087ff003e) (ReplayFast.packedGroup 3 0x2c02a80a721de012c02b400b887a00a4013800d028201240a24009887a000c01b800101aa002402f800b1d323c1c703801900b9002e00183fd006e0004020804d001200ac02f835901aa14f47e982a48013000c21e802d001a043c77184e710521fec06980e10111000621e800307fa003c00980011b3e368c2738053023e3692000c003087a004c0078001001201747834009801a003c1e680010012004c02f807b002a338c005401580061c2441f87af0f020c740358673113a3f7c273906b0ce2089413a89ed0b0e044a009c00d001e0f340008ee3087a4504087400f887a000400a4009887a000c00680d9002d)) (q (ReplayFast.packedGroup 2 0x4002801102a5001e00183590011001600080090202001c01580cb0009002600380d90005001e006800700030404000803d000900060068009004e0004005800f00aa000c013800d234e22e48638f22801f000c21e800b0082009c1fe800d009a031401680a1009d002e001843d004e003478f80651d4e) (ReplayFast.packedGroup 0 0x380090006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29081 : (runProg 6 (evenMask 217) (s29081,get4 s29081 0) p29081).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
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
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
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
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6667 := (m.poolC false [51, 58] [63] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h9 h13 h37 h50 h66 h75 h77 h89 h98 h101 h116 h118 h119 h122
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u58 := (R u122 Z2946 122)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s29081 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3706,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z936,Z4916,Z936,Z936⟩,⟨Z1772,Z5744,Z1772,Z1772⟩,⟨Z2647,Z6947,Z2647,Z2647⟩⟩,⟨⟨Z263,Z3998,Z263,Z263⟩,⟨Z1127,Z5087,Z1127,Z1127⟩,⟨(R u48 Z2039 48),Z6029,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3047,(R (R Z7122 u89 89) u116 116),Z3047,Z3047⟩⟩,⟨⟨Z378,Z4294,Z378,Z378⟩,⟨Z1315,Z5280,Z1315,Z1315⟩,⟨Z2232,Z6445,Z2232,Z2232⟩,⟨Z3321,Z7537,Z3321,Z3321⟩⟩,⟨⟨(R u75 Z594 75),Z4662,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u32 Z1533 32),Z5565,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2406 48),Z6746,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3761,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z992,Z4946,Z992,Z992⟩,⟨Z1824,Z5785,Z1824,Z1824⟩,⟨(R u119 Z2823 119),(R Z6976 u116 116),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z288,Z4062,Z288,Z288⟩,⟨Z1160,Z5138,Z1160,Z1160⟩,⟨(R u112 Z2076 112),Z6122,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3108,Z7215,Z3108,Z3108⟩⟩,⟨⟨Z472,Z4418,Z472,Z472⟩,⟨(R u75 Z1394 75),Z5312,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u112 Z2274 112),Z6486,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3355,(R (R Z7582 u89 89) u116 116),Z3355,Z3355⟩⟩,⟨⟨Z671,Z4738,Z671,Z671⟩,⟨(R u32 Z1576 32),Z5590,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2453,(R Z6800 u116 116),Z2453,Z2453⟩,Z3540⟩⟩,⟨⟨⟨Z141,Z3858,Z141,Z141⟩,⟨Z1027,Z5019,Z1027,Z1027⟩,⟨(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53),Z5852,(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53)⟩,⟨(R u122 (R u113 Z2924 113) 122),(R Z7026 u116 116),(R u122 (R u113 Z2924 113) 122),(R u122 (R u113 Z2924 113) 122)⟩⟩,⟨⟨Z319,Z4134,Z319,Z319⟩,⟨(R u119 Z1192 119),Z5181,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2143,(R Z6209 u116 116),Z2143,Z2143⟩,⟨Z3158,(R Z7246 u89 89),Z3158,Z3158⟩⟩,⟨⟨Z498,Z4498,Z498,Z498⟩,⟨(R u32 Z1432 32),Z5409,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u37 (R u13 Z2315 13) 37),Z6595,(R u37 (R u13 Z2315 13) 37),(R u37 (R u13 Z2315 13) 37)⟩,⟨Z3412,Z7653,Z3412,Z3412⟩⟩,⟨⟨(R Z749 u11 11),Z4769,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1608 96),Z5642,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2475 112),(R Z6830 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3616⟩⟩,⟨⟨⟨Z185,Z3876,Z185,Z185⟩,⟨Z1076,Z5058,Z1076,Z1076⟩,⟨(R u37 Z1988 37),Z5954,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨(R u122 (R Z2998 u114 114) 122),Z7093,(R u122 (R Z2998 u114 114) 122),(R u122 (R Z2998 u114 114) 122)⟩⟩,⟨⟨Z347,Z4222,Z347,Z347⟩,⟨(R u96 Z1232 96),Z5228,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u122 (R u98 Z2182 98) 122),Z6393,(R u122 (R u98 Z2182 98) 122),(R u122 (R u98 Z2182 98) 122)⟩,⟨(R u119 Z3252 119),(R Z7495 u116 116),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R u75 Z548 75),Z4570,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1501,Z5493,Z1501,Z1501⟩,⟨(R u48 Z2362 48),Z6714,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3452,(R (R Z7721 u89 89) u116 116),Z3452,Z3452⟩⟩,⟨⟨Z883,Z4854,Z883,Z883⟩,⟨(R u96 Z1650 96),Z5704,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u50 (R u49 Z2526 49) 50),Z6887,(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3712,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z960 u17 17) u51 51),Z4923,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R (R Z1788 u33 33) u51 51),Z5749,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u118 Z2776 118),Z6957,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R Z268 u5 5),Z4014,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u118 Z1131 118),Z5097,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u48 Z2047 48),Z6054,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3051,(R Z7152 u116 116),Z3051,Z3051⟩⟩,⟨⟨Z386,Z4310,Z386,Z386⟩,⟨(R u122 Z1349 122),Z5290,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨Z2242,(R Z6452 u89 89),Z2242,Z2242⟩,⟨Z3326,Z7551,Z3326,Z3326⟩⟩,⟨⟨Z605,Z4686,Z605,Z605⟩,⟨(R u96 Z1547 96),Z5571,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2410 48),Z6752,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3514⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3778,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z999,Z4971,Z999,Z999⟩,⟨Z1843,Z5816,Z1843,Z1843⟩,⟨(R u119 (R Z2835 u117 117) 119),(R Z6985 u89 89),(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨(R Z295 u66 66),Z4078,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R Z1174 u55 55),Z5144,(R Z1174 u55 55),(R Z1174 u55 55)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6145 u116 116),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7221 u116 116),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z478,Z4442,Z478,Z478⟩,⟨(R u75 Z1406 75),Z5362,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u112 Z2281 112),Z6492,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3378,(R Z7599 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u13 Z681 13),Z4743,(R u13 Z681 13),(R u13 Z681 13)⟩,⟨(R u32 Z1580 32),Z5611,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2459 48),(R Z6807 u89 89),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3555⟩⟩,⟨⟨⟨Z160,Z3862,Z160,Z160⟩,⟨(R Z1038 u116 116),Z5036,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R Z1950 u34 34) u54 54),Z5862,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u113 Z2936 113),(R Z7042 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z326 u5 5),Z4154,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1201,Z5185,Z1201,Z1201⟩,⟨(R (R Z2161 u34 34) u58 58),Z6349,(R (R Z2161 u34 34) u58 58),(R (R Z2161 u34 34) u58 58)⟩,⟨(R Z3182 u54 54),Z7263,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R Z507 u66 66),Z4514,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u96 Z1446 96),Z5414,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R Z2343 u77 77) u101 101),(R Z6632 u116 116),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3418,(R Z7667 u116 116),Z3418,Z3418⟩⟩,⟨⟨Z777,Z4775,Z777,Z777⟩,⟨(R u32 Z1634 32),Z5652,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2479 112),(R Z6838 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3620⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3880,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R Z1093 u117 117),Z5063,(R Z1093 u117 117),(R Z1093 u117 117)⟩,⟨(R u119 Z2009 119),Z5977,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z3009,Z7098,Z3009,Z3009⟩⟩,⟨⟨Z351,Z4246,Z351,Z351⟩,⟨(R u96 Z1241 96),Z5239,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2206,Z6400,Z2206,Z2206⟩,⟨Z3264,Z7503,Z3264,Z3264⟩⟩,⟨⟨(R u75 Z557 75),Z4586,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R (R Z1515 u77 77) u89 89),Z5515,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u112 Z2376 112),(R Z6720 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3460,Z7780,Z3460,Z3460⟩⟩,⟨⟨Z897,Z4881,Z897,Z897⟩,⟨(R u96 Z1654 96),Z5715,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u119 (R u113 Z2614 113) 119),(R Z6895 u116 116),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3718,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z971,Z4929,Z971,Z971⟩,⟨Z1798,Z5774,Z1798,Z1798⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),Z6962,(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩⟩,⟨⟨Z273,Z4030,Z273,Z273⟩,⟨(R u118 Z1139 118),Z5113,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u112 Z2061 112),Z6066,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3075 u58 58),Z7202,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z403,Z4334,Z403,Z403⟩,⟨(R u122 Z1353 122),Z5301,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u48 Z2249 48),Z6460,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3333,(R Z7567 u89 89),Z3333,Z3333⟩⟩,⟨⟨(R u13 Z622 13),Z4710,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u96 Z1557 96),Z5575,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2430 112),(R Z6758 u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3828,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1010,Z4985,Z1010,Z1010⟩,⟨(R u98 Z1848 98),Z5834,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2840,Z7002,Z2840,Z2840⟩⟩,⟨⟨Z300,Z4094,Z300,Z300⟩,⟨(R u119 Z1181 119),Z5151,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2121,Z6185,Z2121,Z2121⟩,⟨Z3138,Z7229,Z3138,Z3138⟩⟩,⟨⟨(R Z482 u9 9),Z4466,(R Z482 u9 9),(R Z482 u9 9)⟩,⟨(R u32 Z1418 32),Z5381,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2292,(R (R Z6509 u89 89) u116 116),Z2292,Z2292⟩,⟨Z3385,Z7617,Z3385,Z3385⟩⟩,⟨⟨(R Z718 u77 77),Z4751,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u96 Z1600 96),Z5630,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2464 48),Z6816,(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3561⟩⟩,⟨⟨⟨Z164,Z3868,Z164,Z164⟩,⟨Z1042,Z5042,Z1042,Z1042⟩,⟨(R u118 (R u98 Z1967 98) 118),Z5866,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨(R u122 Z2984 122),Z7051,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z334,Z4182,Z334,Z334⟩,⟨(R u32 Z1210 32),Z5194,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u122 (R u98 Z2170 98) 122),(R Z6358 u89 89),(R u122 (R u98 Z2170 98) 122),(R u122 (R u98 Z2170 98) 122)⟩,⟨Z3211,Z7277,Z3211,Z3211⟩⟩,⟨⟨(R u75 Z539 75),Z4530,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R u96 Z1456 96),Z5437,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R Z2347 u77 77) u101 101),Z6652,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3437,(R Z7677 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4779,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1642 32),Z5671,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2483 112),Z6855,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3884,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1103,Z5067,Z1103,Z1103⟩,⟨Z2021,Z5982,Z2021,Z2021⟩,⟨(R (R Z3025 u51 51) u57 57),Z7106,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z356,Z4262,Z356,Z356⟩,⟨(R u96 Z1247 96),Z5260,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2217,(R Z6406 u89 89),Z2217,Z2217⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7511,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u75 Z562 75),Z4626,(R u75 Z562 75),(R u75 Z562 75)⟩,⟨Z1519,Z5526,Z1519,Z1519⟩,⟨(R u112 Z2388 112),Z6729,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3465,(R Z7821 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u50 Z902 50),Z4904,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u96 Z1658 96),Z5730,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u50 Z2639 50),Z6905,(R u50 Z2639 50),(R u50 Z2639 50)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3756,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z985,Z4933,Z985,Z985⟩,⟨(R Z1814 u97 97),Z5780,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u119 Z2819 119),Z6970,(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨Z281,Z4046,Z281,Z281⟩,⟨Z1149,Z5125,Z1149,Z1149⟩,⟨(R u112 Z2070 112),Z6102,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u122 Z3082 122),Z7208,(R u122 Z3082 122),(R u122 Z3082 122)⟩⟩,⟨⟨(R u65 Z441 65),Z4358,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1371,Z5305,Z1371,Z1371⟩,⟨(R u48 Z2259 48),(R Z6470 u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3341,Z7576,Z3341,Z3341⟩⟩,⟨⟨(R u13 (R (R Z640 u5 5) u9 9) 13),Z4733,(R u13 (R (R Z640 u5 5) u9 9) 13),(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,⟨Z1572,Z5583,Z1572,Z1572⟩,⟨(R u112 Z2434 112),Z6794,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3852,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1017,Z5001,Z1017,Z1017⟩,⟨(R Z1869 u116 116),Z5842,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z2866 u54 54),(R Z7016 u116 116),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z309,Z4114,Z309,Z309⟩,⟨(R u119 Z1187 119),Z5172,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R Z2134 u97 97),Z6198,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R Z3153 u117 117),Z7237,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z489,Z4482,Z489,Z489⟩,⟨(R u32 Z1425 32),Z5397,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u37 (R u13 Z2310 13) 37),(R Z6532 u89 89),(R u37 (R u13 Z2310 13) 37),(R u37 (R u13 Z2310 13) 37)⟩,⟨Z3394,(R Z7634 u89 89),Z3394,Z3394⟩⟩,⟨⟨Z723,Z4760,Z723,Z723⟩,⟨(R u96 Z1604 96),Z5636,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2471 48),Z6822,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3579⟩⟩,⟨⟨⟨Z172,Z3872,Z172,Z172⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5050,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1977,Z5871,Z1977,Z1977⟩,⟨(R u122 (R Z2993 u114 114) 122),(R Z7084 u89 89),(R u122 (R Z2993 u114 114) 122),(R u122 (R Z2993 u114 114) 122)⟩⟩,⟨⟨Z341,Z4198,Z341,Z341⟩,⟨(R u32 Z1218 32),Z5217,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u122 Z2178 122),Z6374,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R u119 Z3248 119),Z7489,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R u75 Z544 75),Z4546,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u13 Z1483 13),Z5462,(R u13 Z1483 13),(R u13 Z1483 13)⟩,⟨(R u48 Z2352 48),(R Z6670 u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3445,(R Z7704 u89 89),Z3445,Z3445⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4818,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1646 96),Z5686,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2512 113),(R Z6872 u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3656⟩⟩,⟨⟨⟨Z247,Z3982,Z247,Z247⟩,⟨(R Z1121 u54 54),Z5071,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2030,Z6002,Z2030,Z2030⟩,⟨Z3032,Z7116,Z3032,Z3032⟩⟩,⟨⟨Z372,Z4278,Z372,Z372⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5265,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u75 Z2228 75),(R Z6425 u116 116),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7520 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z588 u11 11),Z4642,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1523 32),Z5551,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2402 48),Z6736,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3498⟩,⟨⟨(R Z931 u114 114),Z4911,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5738,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u50 Z2643 50),(R Z6911 u116 116),(R u50 Z2643 50),(R u50 Z2643 50)⟩,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3707,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z941,Z4919,Z941,Z941⟩,⟨Z1774,Z5745,Z1774,Z1774⟩,⟨Z2648,(R Z6948 u89 89),Z2648,Z2648⟩⟩,⟨⟨Z264,Z4002,Z264,Z264⟩,⟨(R u118 Z1128 118),Z5089,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u48 Z2041 48),Z6035,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3048,Z7138,Z3048,Z3048⟩⟩,⟨⟨Z379,Z4298,Z379,Z379⟩,⟨(R Z1333 u58 58),Z5287,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u75 Z2233 75),Z6448,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3323,Z7538,Z3323,Z3323⟩⟩,⟨⟨(R u75 Z595 75),Z4670,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R u32 Z1534 32),Z5566,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2407 48),Z6747,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z993,Z4960,Z993,Z993⟩,⟨Z1828,Z5786,Z1828,Z1828⟩,⟨(R u119 Z2832 119),Z6980,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z289,Z4066,Z289,Z289⟩,⟨Z1165,Z5139,Z1165,Z1165⟩,⟨Z2083,(R Z6126 u89 89),Z2083,Z2083⟩,⟨Z3109,(R Z7216 u89 89),Z3109,Z3109⟩⟩,⟨⟨Z475,Z4422,Z475,Z475⟩,⟨(R u75 Z1396 75),Z5333,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u112 Z2275 112),Z6488,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3357,(R Z7586 u89 89),Z3357,Z3357⟩⟩,⟨⟨(R u13 Z676 13),Z4739,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u32 Z1577 32),Z5597,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2456 48),Z6804,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3542⟩⟩,⟨⟨⟨Z147,Z3859,Z147,Z147⟩,⟨Z1029,Z5020,Z1029,Z1029⟩,⟨(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53),Z5855,(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53)⟩,⟨(R u122 (R u113 Z2927 113) 122),Z7036,(R u122 (R u113 Z2927 113) 122),(R u122 (R u113 Z2927 113) 122)⟩⟩,⟨⟨Z320,Z4138,Z320,Z320⟩,⟨(R u119 Z1193 119),Z5182,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R (R Z2157 u34 34) u58 58),(R Z6212 u116 116),(R (R Z2157 u34 34) u58 58),(R (R Z2157 u34 34) u58 58)⟩,⟨(R (R Z3179 u54 54) u58 58),(R Z7247 u89 89),(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨Z501,Z4502,Z501,Z501⟩,⟨(R u96 Z1440 96),Z5410,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2327,Z6596,Z2327,Z2327⟩,⟨Z3413,(R Z7654 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u75 Z767 75),Z4770,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u32 Z1628 32),Z5645,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2476 112),(R Z6832 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3617⟩⟩,⟨⟨⟨Z186,Z3877,Z186,Z186⟩,⟨Z1082,Z5059,Z1082,Z1082⟩,⟨(R u37 Z1990 37),Z5956,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨Z2999,Z7094,Z2999,Z2999⟩⟩,⟨⟨Z348,Z4230,Z348,Z348⟩,⟨(R u96 Z1235 96),Z5230,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2189,Z6395,Z2189,Z2189⟩,⟨(R u119 Z3254 119),Z7499,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R u75 Z550 75),Z4574,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨Z1507,Z5497,Z1507,Z1507⟩,⟨(R u48 Z2363 48),Z6717,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3454,(R (R Z7722 u89 89) u116 116),Z3454,Z3454⟩⟩,⟨⟨Z894,Z4868,Z894,Z894⟩,⟨(R u96 Z1651 96),Z5706,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R (R u50 (R Z2548 u34 34) 50) u54 54) u58 58),Z6889,(R (R (R u50 (R Z2548 u34 34) 50) u54 54) u58 58),(R (R (R u50 (R Z2548 u34 34) 50) u54 54) u58 58)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3713,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z962 u17 17) u51 51),Z4924,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R (R Z1789 u33 33) u51 51),Z5750,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u118 Z2780 118),Z6958,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R Z269 u5 5),Z4018,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1133,Z5107,Z1133,Z1133⟩,⟨(R u48 Z2048 48),Z6056,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3052,Z7157,Z3052,Z3052⟩⟩,⟨⟨Z389,Z4314,Z389,Z389⟩,⟨Z1350,Z5291,Z1350,Z1350⟩,⟨(R u48 Z2243 48),Z6457,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3327,(R Z7555 u116 116),Z3327,Z3327⟩⟩,⟨⟨Z606,Z4690,Z606,Z606⟩,⟨(R u96 Z1548 96),Z5572,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2411 48),(R Z6753 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1001,Z4973,Z1001,Z1001⟩,⟨(R Z1844 u34 34),Z5817,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u119 (R Z2836 u117 117) 119),(R (R Z6986 u89 89) u116 116),(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨(R Z296 u66 66),Z4082,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1175,Z5145,Z1175,Z1175⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6146 u116 116),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7225,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z479,Z4446,Z479,Z479⟩,⟨(R Z1408 u89 89),Z5368,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2285 112),(R Z6497 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3380,Z7603,Z3380,Z3380⟩⟩,⟨⟨Z697,Z4744,Z697,Z697⟩,⟨(R u32 Z1581 32),Z5615,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2460 48),Z6809,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3557⟩⟩,⟨⟨⟨Z161,Z3863,Z161,Z161⟩,⟨(R Z1039 u116 116),Z5037,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u118 (R u98 Z1962 98) 118),Z5863,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨(R u122 Z2975 122),Z7044,(R u122 Z2975 122),(R u122 Z2975 122)⟩⟩,⟨⟨Z328,Z4158,Z328,Z328⟩,⟨(R u32 Z1203 32),Z5186,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2162 u34 34) u58 58),Z6353,(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨(R (R Z3184 u54 54) u58 58),Z7264,(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨(R Z509 u66 66),Z4518,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u96 Z1450 96),Z5417,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2344 u77 77),Z6646,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3433,Z7671,Z3433,Z3433⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4776,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1636 32),Z5658,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2480 112),Z6849,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3644⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3881,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R Z1094 u117 117),Z5064,(R Z1094 u117 117),(R Z1094 u117 117)⟩,⟨Z2010,Z5978,Z2010,Z2010⟩,⟨Z3018,Z7100,Z3018,Z3018⟩⟩,⟨⟨Z352,Z4250,Z352,Z352⟩,⟨(R u96 Z1242 96),Z5251,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2211 u11 11),Z6401,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7505,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u75 Z559 75),Z4590,(R u75 Z559 75),(R u75 Z559 75)⟩,⟨(R Z1516 u77 77),Z5516,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u112 Z2378 112),Z6722,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3462,Z7781,Z3462,Z3462⟩⟩,⟨⟨(R u50 Z898 50),Z4892,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u96 Z1655 96),Z5716,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2615 113),Z6899,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3719,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z972,Z4930,Z972,Z972⟩,⟨Z1799,Z5777,Z1799,Z1799⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),Z6964,(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩⟩,⟨⟨Z275,Z4034,Z275,Z275⟩,⟨(R u118 Z1140 118),Z5114,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u112 Z2064 112),(R Z6077 u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3077,Z7203,Z3077,Z3077⟩⟩,⟨⟨Z404,Z4338,Z404,Z404⟩,⟨(R Z1354 u89 89),Z5302,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u48 Z2253 48),Z6465,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3335,Z7569,Z3335,Z3335⟩⟩,⟨⟨(R u13 Z628 13),Z4714,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u96 Z1559 96),Z5576,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2431 112),Z6762,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3829,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1014,Z4989,Z1014,Z1014⟩,⟨Z1851,Z5837,Z1851,Z1851⟩,⟨(R (R Z2861 u54 54) u55 55),(R Z7003 u116 116),(R (R Z2861 u54 54) u55 55),(R (R Z2861 u54 54) u55 55)⟩⟩,⟨⟨Z305,Z4098,Z305,Z305⟩,⟨(R u119 Z1184 119),Z5160,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R Z2130 u97 97),Z6188,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3141,Z7231,Z3141,Z3141⟩⟩,⟨⟨(R Z484 u9 9),Z4470,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1419 32),Z5390,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2295,(R (R Z6510 u89 89) u116 116),Z2295,Z2295⟩,⟨Z3386,(R Z7621 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R Z719 u77 77),Z4754,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u96 Z1601 96),Z5631,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2465 48),Z6817,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3566⟩⟩,⟨⟨⟨Z165,Z3869,Z165,Z165⟩,⟨Z1044,Z5045,Z1044,Z1044⟩,⟨(R u98 Z1968 98),Z5867,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u122 Z2985 122),Z7052,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z335,Z4186,Z335,Z335⟩,⟨(R u32 Z1212 32),Z5201,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u98 Z2171 98),Z6365,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3234,(R Z7281 u116 116),Z3234,Z3234⟩⟩,⟨⟨(R u75 Z541 75),Z4534,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R u96 Z1457 96),Z5438,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2349 48),(R Z6665 u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3439,Z7687,Z3439,Z3439⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4780,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1643 96),Z5680,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2484 112),(R Z6863 u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3885,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1116,Z5068,Z1116,Z1116⟩,⟨(R u119 Z2022 119),Z5984,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z3029,(R Z7107 u89 89),Z3029,Z3029⟩⟩,⟨⟨Z357,Z4266,Z357,Z357⟩,⟨Z1255,Z5261,Z1255,Z1255⟩,⟨(R u75 Z2224 75),Z6413,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7513 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u75 Z563 75),Z4630,(R u75 Z563 75),(R u75 Z563 75)⟩,⟨(R u32 Z1520 32),Z5529,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2389 112),Z6730,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3467,(R Z7822 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u50 Z903 50),Z4906,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u98 Z1749 98),Z5731,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u50 Z2640 50),(R Z6906 u89 89),(R u50 Z2640 50),(R u50 Z2640 50)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3758,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z986,Z4934,Z986,Z986⟩,⟨(R Z1815 u97 97),Z5781,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u119 Z2820 119),(R Z6971 u89 89),(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨Z282,Z4050,Z282,Z282⟩,⟨Z1151,Z5132,Z1151,Z1151⟩,⟨(R u112 Z2071 112),Z6113,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u122 Z3094 122),(R Z7209 u116 116),(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4366,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨Z1373,Z5306,Z1373,Z1373⟩,⟨(R u48 Z2261 48),(R Z6471 u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3351,Z7577,Z3351,Z3351⟩⟩,⟨⟨(R u13 (R Z641 u9 9) 13),Z4734,(R u13 (R Z641 u9 9) 13),(R u13 (R Z641 u9 9) 13)⟩,⟨(R u32 Z1573 32),Z5585,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2435 112),(R Z6795 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3531⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3854,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨Z1018,Z5007,Z1018,Z1018⟩,⟨(R u37 Z1873 37),Z5845,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u119 (R u118 Z2869 118) 119),Z7020,(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨Z310,Z4118,Z310,Z310⟩,⟨Z1188,Z5173,Z1188,Z1188⟩,⟨(R Z2135 u97 97),Z6200,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R Z3155 u117 117),(R Z7239 u89 89),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z491,Z4486,Z491,Z491⟩,⟨(R u32 Z1426 32),Z5402,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u37 Z2312 37),Z6574,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3395,(R Z7636 u89 89),Z3395,Z3395⟩⟩,⟨⟨Z724,Z4761,Z724,Z724⟩,⟨(R u96 Z1605 96),Z5637,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2472 112),(R Z6823 u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3613⟩⟩,⟨⟨⟨Z176,Z3873,Z176,Z176⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5053,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u37 Z1978 37),Z5872,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨(R u122 (R Z2994 u114 114) 122),Z7086,(R u122 (R Z2994 u114 114) 122),(R u122 (R Z2994 u114 114) 122)⟩⟩,⟨⟨Z342,Z4202,Z342,Z342⟩,⟨(R u32 Z1219 32),Z5222,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u122 (R u98 Z2179 98) 122),Z6376,(R u122 (R u98 Z2179 98) 122),(R u122 (R u98 Z2179 98) 122)⟩,⟨Z3249,(R Z7490 u89 89),Z3249,Z3249⟩⟩,⟨⟨(R u75 Z545 75),Z4550,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1484,Z5488,Z1484,Z1484⟩,⟨(R u48 Z2359 48),(R Z6672 u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3446,(R (R Z7712 u89 89) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4821,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1647 96),Z5687,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2514 113),(R Z6873 u116 116),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3658⟩⟩,⟨⟨⟨Z258,Z3986,Z258,Z258⟩,⟨Z1122,Z5072,Z1122,Z1122⟩,⟨(R u48 Z2032 48),(R Z6005 u116 116),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3035,Z7117,Z3035,Z3035⟩⟩,⟨⟨Z374,Z4282,Z374,Z374⟩,⟨Z1307,Z5266,Z1307,Z1307⟩,⟨Z2229,(R Z6427 u116 116),Z2229,Z2229⟩,⟨Z3317,(R Z7521 u89 89),Z3317,Z3317⟩⟩,⟨⟨(R Z590 u11 11),Z4646,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1530 32),Z5561,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2403 48),(R Z6737 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3500⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4912,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5741,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u50 Z2644 50),Z6915,(R u50 Z2644 50),(R u50 Z2644 50)⟩,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3708,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z953,Z4921,Z953,Z953⟩,⟨Z1783,Z5746,Z1783,Z1783⟩,⟨(R u118 Z2774 118),Z6950,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z265,Z4006,Z265,Z265⟩,⟨Z1129,Z5095,Z1129,Z1129⟩,⟨(R u48 Z2044 48),Z6050,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3049,(R Z7139 u116 116),Z3049,Z3049⟩⟩,⟨⟨Z380,Z4302,Z380,Z380⟩,⟨Z1347,Z5288,Z1347,Z1347⟩,⟨(R u75 Z2235 75),(R Z6449 u89 89),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3324,(R Z7546 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u75 Z600 75),Z4678,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1535 32),Z5567,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2408 48),Z6750,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z995,Z4961,Z995,Z995⟩,⟨(R Z1839 u34 34),Z5787,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u119 Z2833 119),Z6981,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z293,Z4070,Z293,Z293⟩,⟨(R Z1170 u55 55),Z5141,(R Z1170 u55 55),(R Z1170 u55 55)⟩,⟨Z2084,Z6133,Z2084,Z2084⟩,⟨Z3115,Z7218,Z3115,Z3115⟩⟩,⟨⟨Z476,Z4426,Z476,Z476⟩,⟨(R u75 Z1403 75),Z5338,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u112 Z2279 112),Z6489,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3372,(R Z7587 u89 89),Z3372,Z3372⟩⟩,⟨⟨(R u13 Z677 13),Z4740,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u32 Z1578 32),Z5603,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2457 48),Z6805,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3543⟩⟩,⟨⟨⟨Z158,Z3860,Z158,Z158⟩,⟨Z1036,Z5030,Z1036,Z1036⟩,⟨(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53),Z5856,(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53)⟩,⟨(R u113 Z2930 113),Z7039,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z321 u5 5),Z4146,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R u119 Z1194 119),Z5183,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R Z2158 u34 34),Z6230,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R (R Z3180 u54 54) u58 58),Z7258,(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩,⟨⟨Z504,Z4506,Z504,Z504⟩,⟨(R u96 Z1444 96),Z5411,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2333,Z6600,Z2333,Z2333⟩,⟨Z3415,Z7658,Z3415,Z3415⟩⟩,⟨⟨(R u75 Z768 75),Z4771,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u32 Z1629 32),Z5646,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2477 112),(R (R Z6833 u89 89) u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3618⟩⟩,⟨⟨⟨Z187,Z3878,Z187,Z187⟩,⟨(R Z1090 u117 117),Z5060,(R Z1090 u117 117),(R Z1090 u117 117)⟩,⟨(R u37 Z1992 37),Z5958,(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨Z3005,Z7095,Z3005,Z3005⟩⟩,⟨⟨Z349,Z4234,Z349,Z349⟩,⟨(R u96 Z1236 96),Z5233,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2201,Z6397,Z2201,Z2201⟩,⟨(R u119 Z3255 119),Z7500,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R u75 Z551 75),Z4578,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R (R Z1513 u77 77) u89 89),Z5501,(R (R Z1513 u77 77) u89 89),(R (R Z1513 u77 77) u89 89)⟩,⟨(R u48 Z2364 48),Z6718,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3455,(R Z7732 u89 89),Z3455,Z3455⟩⟩,⟨⟨Z895,Z4878,Z895,Z895⟩,⟨(R u96 Z1652 96),Z5707,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u119 (R u113 Z2612 113) 119),(R Z6890 u89 89),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3715,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z967,Z4926,Z967,Z967⟩,⟨(R (R Z1791 u33 33) u51 51),Z5751,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),Z6959,(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩⟩,⟨⟨(R Z270 u5 5),Z4022,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u118 Z1134 118),Z5108,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u48 Z2050 48),(R Z6058 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3061,(R Z7161 u116 116),Z3061,Z3061⟩⟩,⟨⟨Z391,Z4326,Z391,Z391⟩,⟨(R u122 Z1351 122),Z5292,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u48 Z2247 48),Z6458,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3328,(R Z7556 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z617,Z4694,Z617,Z617⟩,⟨(R u96 Z1549 96),Z5573,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2428 112),Z6755,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3826,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1005,Z4974,Z1005,Z1005⟩,⟨(R u98 Z1845 98),Z5826,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u119 (R Z2837 u117 117) 119),(R Z6990 u89 89),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨(R Z298 u66 66),Z4086,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1177,Z5146,Z1177,Z1177⟩,⟨Z2110,(R Z6148 u116 116),Z2110,Z2110⟩,⟨(R (R Z3131 u53 53) u57 57),Z7226,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z480 u9 9),Z4450,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1413,Z5371,Z1413,Z1413⟩,⟨(R u112 Z2286 112),(R Z6498 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3382,Z7604,Z3382,Z3382⟩⟩,⟨⟨Z714,Z4745,Z714,Z714⟩,⟨(R u32 Z1582 32),Z5616,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2461 48),Z6811,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3559⟩⟩,⟨⟨⟨Z162,Z3864,Z162,Z162⟩,⟨(R Z1040 u116 116),Z5040,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u98 Z1963 98),Z5864,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u122 Z2978 122),Z7046,(R u122 Z2978 122),(R u122 Z2978 122)⟩⟩,⟨⟨Z329,Z4166,Z329,Z329⟩,⟨(R u32 Z1206 32),Z5189,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u98 Z2164 98),Z6356,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u122 (R u118 Z3189 118) 122),(R Z7272 u116 116),(R u122 (R u118 Z3189 118) 122),(R u122 (R u118 Z3189 118) 122)⟩⟩,⟨⟨(R Z510 u66 66),Z4522,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1451 96),Z5432,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2345 u77 77) u101 101),Z6649,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3434,Z7672,Z3434,Z3434⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4777,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1637 32),Z5661,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2481 112),(R Z6850 u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3645⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3882,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1095,Z5065,Z1095,Z1095⟩,⟨(R u119 Z2013 119),Z5980,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7101 u116 116),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z353,Z4254,Z353,Z353⟩,⟨(R u96 Z1244 96),Z5252,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2212 u11 11),Z6402,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7506 u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u75 Z560 75),Z4606,(R u75 Z560 75),(R u75 Z560 75)⟩,⟨(R (R Z1517 u77 77) u89 89),Z5519,(R (R Z1517 u77 77) u89 89),(R (R Z1517 u77 77) u89 89)⟩,⟨(R u112 Z2385 112),Z6724,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3463,(R Z7785 u116 116),Z3463,Z3463⟩⟩,⟨⟨(R u50 Z899 50),Z4900,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u96 Z1656 96),Z5720,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2616 113),Z6903,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3721,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z980,Z4931,Z980,Z980⟩,⟨(R Z1812 u97 97),Z5778,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z6965 u116 116),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z276,Z4038,Z276,Z276⟩,⟨Z1142,Z5116,Z1142,Z1142⟩,⟨(R u112 Z2065 112),(R Z6080 u116 116),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3078 u58 58),(R Z7204 u89 89),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z405,Z4346,Z405,Z405⟩,⟨Z1360,Z5303,Z1360,Z1360⟩,⟨(R u48 Z2254 48),Z6468,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3337,Z7571,Z3337,Z3337⟩⟩,⟨⟨(R u13 Z634 13),Z4718,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u96 Z1560 96),Z5579,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2432 112),Z6763,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3525⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3830,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨Z1015,Z4997,Z1015,Z1015⟩,⟨(R u98 Z1857 98),Z5838,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R (R Z2864 u54 54) u55 55),Z7007,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨Z306,Z4102,Z306,Z306⟩,⟨Z1185,Z5166,Z1185,Z1185⟩,⟨(R Z2131 u97 97),(R Z6190 u89 89),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3147,(R Z7232 u116 116),Z3147,Z3147⟩⟩,⟨⟨Z486,Z4474,Z486,Z486⟩,⟨(R u32 Z1420 32),Z5395,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u37 (R u13 Z2304 13) 37),(R (R Z6511 u89 89) u116 116),(R u37 (R u13 Z2304 13) 37),(R u37 (R u13 Z2304 13) 37)⟩,⟨Z3388,(R Z7622 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R Z720 u77 77),Z4757,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u96 Z1602 96),Z5632,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2467 48),(R Z6818 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3572⟩⟩,⟨⟨⟨Z166,Z3870,Z166,Z166⟩,⟨(R (R Z1064 u17 17) u53 53),Z5046,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u118 (R u98 Z1969 98) 118),Z5868,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨(R u122 Z2988 122),Z7082,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z336,Z4190,Z336,Z336⟩,⟨(R u32 Z1215 32),Z5206,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u122 (R u98 Z2176 98) 122),Z6366,(R u122 (R u98 Z2176 98) 122),(R u122 (R u98 Z2176 98) 122)⟩,⟨(R Z3235 u55 55),(R Z7282 u116 116),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u75 Z542 75),Z4538,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R u96 Z1458 96),Z5441,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2350 48),(R Z6667 u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3441,(R Z7698 u89 89),Z3441,Z3441⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4782,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1644 96),Z5681,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2485 112),Z6867,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3886,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1117 u54 54),Z5069,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨(R u119 Z2023 119),(R Z5986 u89 89),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z3030,Z7111,Z3030,Z3030⟩⟩,⟨⟨Z359,Z4270,Z359,Z359⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5263,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u75 Z2225 75),Z6414,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7515 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u75 Z564 75),Z4634,(R u75 Z564 75),(R u75 Z564 75)⟩,⟨(R u32 Z1521 32),Z5537,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2390 112),Z6731,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3488,Z7832,Z3488,Z3488⟩⟩,⟨⟨(R Z904 u17 17),Z4907,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5733,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u50 Z2641 50),Z6908,(R u50 Z2641 50),(R u50 Z2641 50)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3759,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z988,Z4935,Z988,Z988⟩,⟨(R Z1817 u97 97),Z5782,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u119 Z2821 119),Z6973,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z283,Z4054,Z283,Z283⟩,⟨Z1154,Z5136,Z1154,Z1154⟩,⟨(R u112 Z2073 112),Z6116,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3103 u116 116),Z7213,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z459,Z4378,Z459,Z459⟩,⟨Z1375,Z5308,Z1375,Z1375⟩,⟨(R u112 Z2269 112),(R Z6472 u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3352,(R Z7579 u89 89),Z3352,Z3352⟩⟩,⟨⟨(R u13 (R (R Z643 u5 5) u9 9) 13),Z4736,(R u13 (R (R Z643 u5 5) u9 9) 13),(R u13 (R (R Z643 u5 5) u9 9) 13)⟩,⟨(R u32 Z1574 32),Z5586,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2436 112),Z6797,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3533⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3855,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1021,Z5010,Z1021,Z1021⟩,⟨(R (R u37 (R Z1892 u33 33) 37) u53 53),Z5846,(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R u37 (R Z1892 u33 33) 37) u53 53)⟩,⟨(R u119 (R u118 Z2870 118) 119),Z7021,(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨Z317,Z4122,Z317,Z317⟩,⟨(R u119 Z1189 119),Z5176,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z2136,Z6206,Z2136,Z2136⟩,⟨(R Z3156 u117 117),(R Z7241 u89 89),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z492,Z4490,Z492,Z492⟩,⟨(R u32 Z1430 32),Z5406,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u37 (R u13 Z2313 13) 37),(R Z6578 u116 116),(R u37 (R u13 Z2313 13) 37),(R u37 (R u13 Z2313 13) 37)⟩,⟨Z3397,(R (R Z7637 u89 89) u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u13 Z739 13),Z4763,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R u96 Z1606 96),Z5638,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2473 112),Z6827,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3614⟩⟩,⟨⟨⟨Z177,Z3874,Z177,Z177⟩,⟨Z1070,Z5056,Z1070,Z1070⟩,⟨(R u37 Z1981 37),Z5903,(R u37 Z1981 37),(R u37 Z1981 37)⟩,⟨(R u122 (R Z2996 u114 114) 122),Z7088,(R u122 (R Z2996 u114 114) 122),(R u122 (R Z2996 u114 114) 122)⟩⟩,⟨⟨Z345,Z4210,Z345,Z345⟩,⟨(R u32 Z1221 32),Z5224,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u98 Z2180 98),(R Z6377 u116 116),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3250,Z7492,Z3250,Z3250⟩⟩,⟨⟨(R u75 Z546 75),Z4558,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u13 Z1485 13),Z5489,(R u13 Z1485 13),(R u13 Z1485 13)⟩,⟨(R u48 Z2360 48),Z6712,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3447,(R Z7716 u89 89),Z3447,Z3447⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4843,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1648 96),Z5692,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2519 113),Z6883,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3660⟩⟩,⟨⟨⟨Z261,Z3990,Z261,Z261⟩,⟨Z1124,Z5082,Z1124,Z1124⟩,⟨(R u48 Z2035 48),(R Z6008 u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3044,(R Z7119 u89 89),Z3044,Z3044⟩⟩,⟨⟨Z375,Z4286,Z375,Z375⟩,⟨Z1312,Z5267,Z1312,Z1312⟩,⟨(R u75 Z2230 75),(R Z6428 u116 116),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3319,Z7532,Z3319,Z3319⟩⟩,⟨⟨Z591,Z4650,Z591,Z591⟩,⟨(R u32 Z1531 32),Z5562,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2404 48),Z6741,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3501⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4913,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1765,Z5742,Z1765,Z1765⟩,⟨Z2645,Z6916,Z2645,Z2645⟩,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z959 u17 17) u51 51),Z4922,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5748,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u118 Z2775 118),Z6952,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z267,Z4010,Z267,Z267⟩,⟨(R u118 Z1130 118),Z5096,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u48 Z2045 48),Z6053,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3050,Z7144,Z3050,Z3050⟩⟩,⟨⟨Z385,Z4306,Z385,Z385⟩,⟨(R u122 Z1348 122),Z5289,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨Z2236,(R Z6450 u89 89),Z2236,Z2236⟩,⟨Z3325,Z7550,Z3325,Z3325⟩⟩,⟨⟨(R u75 Z601 75),Z4682,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1546 96),Z5570,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2409 48),Z6751,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3764,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z996,Z4964,Z996,Z996⟩,⟨(R Z1840 u34 34),Z5788,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u119 (R Z2834 u117 117) 119),(R Z6983 u89 89),(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨(R Z294 u66 66),Z4074,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R Z1173 u55 55),Z5143,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6134,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3121,Z7220,Z3121,Z3121⟩⟩,⟨⟨Z477,Z4438,Z477,Z477⟩,⟨(R u75 Z1405 75),Z5361,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u112 Z2280 112),Z6491,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3375,Z7598,Z3375,Z3375⟩⟩,⟨⟨(R u13 Z678 13),Z4742,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R u32 Z1579 32),Z5606,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2458 48),Z6806,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3553⟩⟩,⟨⟨⟨Z159,Z3861,Z159,Z159⟩,⟨(R Z1037 u116 116),Z5034,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1924,Z5859,Z1924,Z1924⟩,⟨(R u113 Z2933 113),Z7041,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z322 u5 5),Z4150,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨Z1195,Z5184,Z1195,Z1195⟩,⟨(R Z2159 u58 58),Z6232,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R Z3181 u58 58),(R Z7259 u116 116),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨(R Z506 u66 66),Z4510,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u96 Z1445 96),Z5412,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2342 u101 101),(R Z6630 u116 116),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3417,Z7659,Z3417,Z3417⟩⟩,⟨⟨(R Z774 u77 77),Z4773,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u32 Z1630 32),Z5649,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2478 112),(R Z6837 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3619⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3879,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R Z1091 u117 117),Z5062,(R Z1091 u117 117),(R Z1091 u117 117)⟩,⟨(R Z2002 u55 55),Z5973,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z3006,(R Z7096 u89 89),Z3006,Z3006⟩⟩,⟨⟨Z350,Z4238,Z350,Z350⟩,⟨(R u96 Z1238 96),Z5236,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2203,Z6398,Z2203,Z2203⟩,⟨Z3260,(R Z7501 u89 89),Z3260,Z3260⟩⟩,⟨⟨(R u75 Z554 75),Z4582,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R Z1514 u89 89),Z5505,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u112 Z2375 112),Z6719,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3456,(R Z7776 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u50 Z896 50),Z4880,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u96 Z1653 96),Z5712,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6892,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3716,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z970,Z4928,Z970,Z970⟩,⟨Z1797,Z5768,Z1797,Z1797⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R Z6960 u89 89),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩⟩,⟨⟨(R Z272 u5 5),Z4026,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1138,Z5109,Z1138,Z1138⟩,⟨(R u112 Z2058 112),Z6065,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3074 u58 58),(R Z7162 u116 116),(R Z3074 u58 58),(R Z3074 u58 58)⟩⟩,⟨⟨Z401,Z4330,Z401,Z401⟩,⟨(R u122 Z1352 122),Z5297,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u48 Z2248 48),Z6459,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3331,Z7566,Z3331,Z3331⟩⟩,⟨⟨(R u13 Z621 13),Z4698,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u96 Z1556 96),Z5574,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2429 112),Z6757,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3521⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3827,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨Z1008,Z4977,Z1008,Z1008⟩,⟨(R u98 Z1846 98),Z5827,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u119 (R Z2839 u117 117) 119),(R Z6991 u89 89),(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨(R Z299 u66 66),Z4090,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u119 Z1178 119),Z5147,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z2116,Z6168,Z2116,Z2116⟩,⟨Z3134,(R Z7227 u89 89),Z3134,Z3134⟩⟩,⟨⟨(R Z481 u9 9),Z4462,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u32 Z1414 32),Z5372,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2287 112),(R Z6506 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3384,(R Z7612 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z715,Z4746,Z715,Z715⟩,⟨(R u96 Z1599 96),Z5626,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2462 48),(R Z6812 u116 116),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3560⟩⟩,⟨⟨⟨Z163,Z3866,Z163,Z163⟩,⟨(R Z1041 u116 116),Z5041,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u118 Z1966 118),Z5865,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u122 Z2979 122),(R Z7047 u116 116),(R u122 Z2979 122),(R u122 Z2979 122)⟩⟩,⟨⟨Z330,Z4170,Z330,Z330⟩,⟨(R u32 Z1209 32),Z5192,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u98 Z2167 98),(R Z6357 u89 89),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R u122 Z3191 122),Z7276,(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨(R Z511 u66 66),Z4526,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1452 96),Z5436,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2346 u77 77) u101 101),Z6650,(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3436,(R Z7676 u116 116),Z3436,Z3436⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4778,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1639 32),Z5670,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2482 112),Z6854,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3647⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3883,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1101,Z5066,Z1101,Z1101⟩,⟨(R u119 Z2020 119),Z5981,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7105,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z354,Z4258,Z354,Z354⟩,⟨(R u96 Z1245 96),Z5259,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2214 u11 11),Z6404,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7510,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u75 Z561 75),Z4610,(R u75 Z561 75),(R u75 Z561 75)⟩,⟨(R (R Z1518 u77 77) u89 89),Z5525,(R (R Z1518 u77 77) u89 89),(R (R Z1518 u77 77) u89 89)⟩,⟨(R u112 Z2387 112),(R Z6725 u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3464,(R Z7786 u116 116),Z3464,Z3464⟩⟩,⟨⟨(R u50 Z901 50),Z4903,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u96 Z1657 96),Z5727,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2617 113),Z6904,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3724,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z983,Z4932,Z983,Z983⟩,⟨(R Z1813 u97 97),Z5779,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u119 Z2818 119),Z6969,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨Z277,Z4042,Z277,Z277⟩,⟨Z1148,Z5122,Z1148,Z1148⟩,⟨(R u112 Z2067 112),Z6098,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u122 Z3081 122),Z7206,(R u122 Z3081 122),(R u122 Z3081 122)⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4354,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨Z1362,Z5304,Z1362,Z1362⟩,⟨(R u48 Z2255 48),(R Z6469 u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3339,(R Z7572 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u13 (R (R Z639 u5 5) u9 9) 13),Z4730,(R u13 (R (R Z639 u5 5) u9 9) 13),(R u13 (R (R Z639 u5 5) u9 9) 13)⟩,⟨(R u96 Z1561 96),Z5580,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2433 112),Z6793,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3831,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1016,Z5000,Z1016,Z1016⟩,⟨(R u98 Z1859 98),Z5841,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R Z2865 u55 55),Z7008,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z308,Z4106,Z308,Z308⟩,⟨Z1186,Z5170,Z1186,Z1186⟩,⟨(R Z2133 u97 97),Z6197,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z3152 u117 117),Z7236,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z488,Z4478,Z488,Z488⟩,⟨(R u32 Z1424 32),Z5396,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u13 Z2308 13),(R Z6528 u89 89),(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨Z3393,Z7632,Z3393,Z3393⟩⟩,⟨⟨(R Z721 u77 77),Z4758,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1603 96),Z5633,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2469 48),Z6820,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3575⟩⟩,⟨⟨⟨Z167,Z3871,Z167,Z167⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5049,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u118 Z1970 118),Z5870,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u122 Z2991 122),Z7083,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z340,Z4194,Z340,Z340⟩,⟨(R u32 Z1216 32),Z5211,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u98 Z2177 98),Z6373,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R Z3236 u55 55),Z7292,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u75 Z543 75),Z4542,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨Z1466,Z5459,Z1466,Z1466⟩,⟨(R u48 Z2351 48),(R Z6668 u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3443,(R (R Z7699 u89 89) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4817,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1645 96),Z5685,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2487 112),Z6868,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3654⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u101 101),Z3974,(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,⟨(R Z1119 u54 54),Z5070,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R Z2025 u101 101),Z5994,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z3031,(R Z7112 u116 116),Z3031,Z3031⟩⟩,⟨⟨Z360,Z4274,Z360,Z360⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5264,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2226,Z6422,Z2226,Z2226⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7516 u89 89) u116 116),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z565,Z4638,Z565,Z565⟩,⟨(R u32 Z1522 32),Z5541,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2401,Z6734,Z2401,Z2401⟩,⟨Z3495,(R Z7842 u116 116),Z3495,Z3495⟩⟩,⟨⟨Z920,Z4910,Z920,Z920⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5736,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u50 Z2642 50),Z6910,(R u50 Z2642 50),(R u50 Z2642 50)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨Z88,Z3760,Z88,Z88⟩,⟨Z989,Z4936,Z989,Z989⟩,⟨Z1818,Z5784,Z1818,Z1818⟩,⟨(R u119 Z2822 119),Z6975,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z287,Z4058,Z287,Z287⟩,⟨Z1159,Z5137,Z1159,Z1159⟩,⟨(R u112 Z2074 112),Z6121,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3105,Z7214,Z3105,Z3105⟩⟩,⟨⟨Z471,Z4398,Z471,Z471⟩,⟨(R Z1385 u11 11),Z5309,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u112 Z2273 112),Z6485,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3353,(R Z7581 u89 89),Z3353,Z3353⟩⟩,⟨⟨(R u13 (R (R Z644 u5 5) u9 9) 13),Z4737,(R u13 (R (R Z644 u5 5) u9 9) 13),(R u13 (R (R Z644 u5 5) u9 9) 13)⟩,⟨(R u32 Z1575 32),Z5588,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2437 112),Z6799,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3856,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1023,Z5015,Z1023,Z1023⟩,⟨(R u37 (R (R Z1893 u5 5) u33 33) 37),Z5849,(R u37 (R (R Z1893 u5 5) u33 33) 37),(R u37 (R (R Z1893 u5 5) u33 33) 37)⟩,⟨(R u122 (R u113 Z2921 113) 122),(R Z7025 u116 116),(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩⟩,⟨⟨Z318,Z4126,Z318,Z318⟩,⟨(R u119 Z1190 119),Z5177,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z2140,Z6208,Z2140,Z2140⟩,⟨(R Z3157 u117 117),(R (R Z7242 u89 89) u116 116),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z497,Z4494,Z497,Z497⟩,⟨(R u32 Z1431 32),Z5407,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u13 Z2314 13),(R Z6580 u116 116),(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨Z3399,(R Z7641 u89 89),Z3399,Z3399⟩⟩,⟨⟨(R u13 Z740 13),Z4768,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨(R u96 Z1607 96),Z5641,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2474 112),Z6828,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3615⟩⟩,⟨⟨⟨Z184,Z3875,Z184,Z184⟩,⟨Z1071,Z5057,Z1071,Z1071⟩,⟨Z1984,Z5907,Z1984,Z1984⟩,⟨(R u122 (R Z2997 u114 114) 122),(R Z7089 u116 116),(R u122 (R Z2997 u114 114) 122),(R u122 (R Z2997 u114 114) 122)⟩⟩,⟨⟨Z346,Z4214,Z346,Z346⟩,⟨(R u96 Z1229 96),Z5226,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u122 Z2181 122),(R Z6380 u116 116),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u119 Z3251 119),Z7494,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R u75 Z547 75),Z4566,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u13 Z1486 13),Z5492,(R u13 Z1486 13),(R u13 Z1486 13)⟩,⟨(R u48 Z2361 48),Z6713,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3449,(R Z7717 u89 89),Z3449,Z3449⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4848,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u96 Z1649 96),Z5700,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u117 117),Z6884,(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u117 117),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u117 117)⟩,Z3661⟩⟩,⟨⟨⟨Z262,Z3994,Z262,Z262⟩,⟨(R u118 Z1125 118),Z5083,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u48 Z2038 48),Z6024,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3046,(R Z7121 u89 89),Z3046,Z3046⟩⟩,⟨⟨Z377,Z4290,Z377,Z377⟩,⟨Z1313,Z5277,Z1313,Z1313⟩,⟨(R u75 Z2231 75),Z6444,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3320,(R Z7533 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u75 Z593 75),Z4654,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R u32 Z1532 32),Z5564,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2405 48),(R Z6742 u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3503⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4915,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1770,Z5743,Z1770,Z1770⟩,⟨Z2646,Z6946,Z2646,Z2646⟩,Z3704⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29081 ok29081)
