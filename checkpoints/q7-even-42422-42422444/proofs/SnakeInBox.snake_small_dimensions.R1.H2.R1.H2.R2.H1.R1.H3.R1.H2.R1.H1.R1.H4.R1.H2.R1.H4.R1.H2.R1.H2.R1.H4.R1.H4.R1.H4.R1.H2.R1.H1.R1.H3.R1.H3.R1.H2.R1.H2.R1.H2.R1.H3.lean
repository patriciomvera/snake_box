import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s26286 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 8043618169236979400728) (lf 2113540) (lf 2113540)) (node (lf 59926403964965) (lf 7305649321597894688782) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027432081) (lf 945847188595556390) (lf 14027432081) (lf 14027432081)) (lf 1056893)) (node (node (lf 25840603766799) (lf 8043555122140730982430) (lf 25840603766799) (lf 25840603766799)) (node (lf 846777897163456660) (lf 747678909788897300) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14564368537) (lf 1062958371496099910) (lf 14564368537) (lf 14564368537)) (lf 3244331)) (node (node (lf 5972893719) (lf 8043618184630142189620) (lf 5972893719) (lf 5972893719)) (node (lf 4228309023) (lf 945838392502534166) (lf 4228309023) (lf 4228309023)) (lf 1892547) (lf 3162479)) (node (node (lf 1351717) (lf 747687708901818404) (lf 1351717) (lf 1351717)) (node (lf 1044953874766045380) (lf 8560036937906308562980) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 9298240007368016167116) (lf 7527109330774125920272))) (node (node (node (lf 1351813) (lf 7526983236581629083676) (lf 1351813) (lf 1351813)) (node (lf 8707709976289488486564) (lf 8707628892800135020558) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 46734814781461) (lf 7748524317148222898218) (lf 46734814781461) (lf 46734814781461)) (lf 3449251)) (node (node (lf 1187857) (lf 7896044219945569435678) (lf 1187857) (lf 1187857)) (node (lf 3825639449) (lf 8560235087493820203028) (lf 3825639449) (lf 3825639449)) (node (lf 14698569931) (lf 1062977063193772136) (lf 14698569931) (lf 14698569931)) (lf 3375425)) (node (node (lf 120409073885339) (lf 725160913396727822) (lf 120409073885339) (lf 120409073885339)) (node (lf 1630403) (lf 7231871359099246788634) (lf 1630403) (lf 1630403)) (lf 66528037642313) (lf 3506553)) (node (node (lf 161631296618535) (lf 91270270533670) (lf 161631296618535) (lf 161631296618535)) (node (lf 1679437) (lf 882795694300626980) (lf 1679437) (lf 1679437)) (lf 132507057660081) (lf 7600761203478323494936))) (node (node (node (lf 4899282949) (lf 6862972507520915324956) (lf 4899282949) (lf 4899282949)) (node (lf 96218677297294) (lf 1044913186258354190) (lf 96218677297294) (lf 96218677297294)) (node (lf 990910679573217428) (lf 1062942978333311018) (lf 990910679573217428) (lf 990910679573217428)) (lf 3178773)) (node (node (lf 99516339658901) (lf 9298086841542593069086) (lf 99516339658901) (lf 99516339658901)) (node (lf 1414164371881812010) (lf 7453223278585886048278) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 14832853205) (lf 3293511)) (node (node (lf 12684861595) (lf 747686058761961492) (lf 12684861595) (lf 12684861595)) (node (lf 8412670172895966150788) (lf 7305793443383040573466) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9150666052579047833768) (lf 981891931620196380)) (node (node (lf 31338833174565) (lf 1044943976006484038) (lf 31338833174565) (lf 31338833174565)) (node (lf 15906513101) (lf 1044925281288912932) (lf 15906513101) (lf 15906513101)) (lf 68727329169461) (lf 9297870665461944008728))) (node (node (node (lf 11476885643) (lf 8043735265026314502172) (lf 11476885643) (lf 11476885643)) (node (lf 12550856885) (lf 693635714260353044) (lf 12550856885) (lf 12550856885)) (node (lf 14430134423) (lf 1062957271581818948) (lf 14430134423) (lf 14430134423)) (lf 3359007)) (node (node (lf 1252047977422454807) (lf 8043681228427855724584) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4094009373) (lf 7453250300183650320406) (lf 4094009373) (lf 4094009373)) (lf 1056863) (lf 3375457)) (node (node (lf 86441664369572614550798350) (lf 1044923634303172630) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1646665) (lf 909811794909413402) (lf 1646665) (lf 1646665)) (lf 13429788193594314162220) (lf 7379400270195359711248)) (node (node (lf 1044936280432255140) (lf 5682272792713718054926) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 114912858267791) (lf 8707745999584586399782) (lf 114912858267791) (lf 114912858267791)) (lf 2072795) (lf 6715398552731947221016)))) (node (node (node (node (lf 1138823) (lf 9150485864056349065240) (lf 1138823) (lf 1138823)) (node (lf 11879686315) (lf 738668411999256590) (lf 11879686315) (lf 11879686315)) (node (lf 1728595) (lf 1044926380800540710) (lf 1728595) (lf 1728595)) (lf 3187075)) (node (node (lf 1215997190170869775) (lf 8043564129339985739806) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 1396149973103861782) (lf 7748398204264028389396) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 9150562459341049888920) (lf 945866979804856394) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3391789)) (node (node (lf 972865490711134356) (lf 8043699252721969889338) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 516145) (lf 1062931983217033238) (lf 516145) (lf 516145)) (lf 15638241445) (lf 3309935)) (node (node (lf 1315079681179164676) (lf 909817295487451172) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 181424653697099) (lf 7231889378995314442276) (lf 181424653697099) (lf 181424653697099)) (lf 9298226494919463764140) (lf 7600959357463881646096))) (node (node (node (lf 13221798021) (lf 8043492070646436053020) (lf 13221798021) (lf 13221798021)) (node (lf 25841409253391) (lf 7453367389375915655182) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135043605) (lf 891806192492920874) (lf 64327135043605) (lf 64327135043605)) (lf 3383707)) (node (node (lf 11879456911) (lf 9297996769550045495326) (lf 11879456911) (lf 11879456911)) (node (lf 12416639157) (lf 1044916485195890708) (lf 12416639157) (lf 12416639157)) (lf 990912328639266970) (lf 3506497)) (node (node (lf 981886983952629915) (lf 747686058359308302) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 46734412161093) (lf 8560036932408750424090) (lf 46734412161093) (lf 46734412161093)) (lf 1621361843598065704) (lf 3391869)) (node (node (lf 96218610196615) (lf 945849391041364010) (lf 96218610196615) (lf 96218610196615)) (node (lf 12249052440094493458500) (lf 8560181053094384680996) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 132506722107568) (lf 6420178589958019465240))) (node (node (node (lf 4899282969) (lf 6863008536317934354460) (lf 4899282969) (lf 4899282969)) (node (lf 3288670225) (lf 6124994653782087483412) (lf 3288670225) (lf 3288670225)) (node (lf 1761367) (lf 8560181070686570725444) (lf 1761367) (lf 1761367)) (lf 3227927)) (node (node (lf 117110136348821) (lf 9150566932148176764958) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548475) (lf 738672809643114518) (lf 1548475) (lf 1548475)) (lf 16980353237) (lf 3244363)) (node (node (lf 8117414157133615939732) (lf 909815645347594260) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1468220762757857351) (lf 8707745992987516633114) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 15906726059) (lf 954870334929666092)) (node (node (lf 3288670245) (lf 1044946175029739594) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132676) (lf 7231889380094826070054) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16711868599) (lf 6715371531134182948888))) (node (node (node (lf 13758734475) (lf 6346436652957855711262) (lf 13758734475) (lf 13758734475)) (node (lf 1482805) (lf 7305649324896429572116) (lf 1482805) (lf 1482805)) (node (lf 5973401685) (lf 8560199086184591867974) (lf 5973401685) (lf 5973401685)) (lf 3227941)) (node (node (lf 100615582834823) (lf 8043618181331607306286) (lf 100615582834823) (lf 100615582834823)) (node (lf 12685107373) (lf 7305793441184017317910) (lf 12685107373) (lf 12685107373)) (lf 106390194915959185433296928) (lf 3490145)) (node (node (lf 87971601793174) (lf 738678859909857306) (lf 87971601793174) (lf 87971601793174)) (node (lf 7047028805) (lf 945840591928442906) (lf 7047028805) (lf 7047028805)) (lf 139104127639757) (lf 9297861653864642740240)) (node (node (lf 1342104577880981547) (lf 8707538820807587446798) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 114363102478478) (lf 7748524314949199642662) (lf 114363102478478) (lf 114363102478478)) (lf 1925307) (lf 7822203197156533583896)))) (node (node (node (node (lf 1089541) (lf 8855419023669752184856) (lf 1089541) (lf 1089541)) (node (lf 15906218155) (lf 7748380186566983991310) (lf 15906218155) (lf 15906218155)) (node (lf 6107619411) (lf 7305793452179133595690) (lf 6107619411) (lf 6107619411)) (lf 3252619)) (node (node (lf 113809185431687) (lf 7379508364282998194206) (lf 113809185431687) (lf 113809185431687)) (node (lf 12282290327) (lf 7305793440084505690132) (lf 12282290327) (lf 12282290327)) (node (lf 50033349713947) (lf 1062960570519355466) (lf 50033349713947) (lf 50033349713947)) (lf 3522861)) (node (node (lf 32437673631771) (lf 9150566947541339553850) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548473) (lf 7305649328194964455450) (lf 1548473) (lf 1548473)) (lf 1062977070777794724) (lf 3457393)) (node (node (lf 125906229502117) (lf 90168611422244) (lf 125906229502117) (lf 125906229502117)) (node (lf 129206509478091) (lf 8560054952304818077732) (lf 129206509478091) (lf 129206509478091)) (lf 1648379043718479918) (lf 8043699229632225706000))) (node (node (node (lf 11208417415) (lf 6641584557038233780252) (lf 11208417415) (lf 11208417415)) (node (lf 61026049777679) (lf 7748524301755060109326) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311307530389) (lf 909820590599782442) (lf 119311307530389) (lf 119311307530389)) (lf 3326217)) (node (node (lf 15944596496389) (lf 7896107270340352737310) (lf 15944596496389) (lf 15944596496389)) (node (lf 12416622761) (lf 7231817313704694988822) (lf 12416622761) (lf 12416622761)) (lf 8389369947) (lf 3195205)) (node (node (lf 33537051025429) (lf 909815644944941070) (lf 33537051025429) (lf 33537051025429)) (node (lf 1459212463857246212) (lf 7231889373497756303386) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 128108474212521) (lf 3539325)) (node (node (lf 127005338427527) (lf 891820489163980868) (lf 127005338427527) (lf 127005338427527)) (node (lf 14027432139) (lf 8560199067492894195748) (lf 14027432139) (lf 14027432139)) (lf 8121131093) (lf 7379409281792660979736))) (node (node (node (lf 1188989886728962052) (lf 7822257242551085383708) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 11879702673) (lf 6125012668180596998164) (lf 11879702673) (lf 11879702673)) (node (lf 47834326425623) (lf 7748542345840383574084) (lf 47834326425623) (lf 47834326425623)) (lf 3490073)) (node (node (lf 954862087250813060) (lf 7379508369780556333096) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1548349) (lf 7305658333195195957270) (lf 1548349) (lf 1548349)) (lf 16980353181) (lf 3391821)) (node (node (lf 52228882915351) (lf 725164212468531222) (lf 52228882915351) (lf 52228882915351)) (node (lf 118211393167559) (lf 7748524308352129875994) (lf 118211393167559) (lf 118211393167559)) (lf 1941613) (lf 981891933633462330)) (node (node (lf 128104447402149) (lf 115459526393938) (lf 128104447402149) (lf 128104447402149)) (node (lf 61028197556295) (lf 8560054953404329705510) (lf 61028197556295) (lf 61028197556295)) (lf 15503909047) (lf 7600815246673852039192))) (node (node (node (lf 13758734493) (lf 7379454321087469649950) (lf 13758734493) (lf 13758734493)) (node (lf 11363464596172608667668) (lf 738671710534139924) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 5973385241) (lf 8560235114981610897478) (lf 5973385241) (lf 5973385241)) (lf 3162407)) (node (node (lf 819742003801809030) (lf 7896107279136445759534) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 16980091061) (lf 7453376400973216923670) (lf 16980091061) (lf 16980091061)) (lf 1777873) (lf 3211625)) (node (node (lf 270367) (lf 891801247240732698) (lf 270367) (lf 270367)) (node (lf 128107668906183) (lf 1062934181837635610) (lf 128107668906183) (lf 128107668906183)) (lf 132507057823917) (lf 8043492064049366286352)) (node (node (lf 102816082665643) (lf 7453178238191565750286) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436448785) (lf 891803993469665318) (lf 5436448785) (lf 5436448785)) (lf 2072701) (lf 7379508360984463310872)))) (node (node (node (node (lf 2483200005) (lf 6641539521041959993372) (lf 2483200005) (lf 2483200005)) (node (lf 12684992677) (lf 7231889366900686536718) (lf 12684992677) (lf 12684992677)) (node (lf 119860996235458) (lf 8707746001783609655338) (lf 119860996235458) (lf 119860996235458)) (lf 3318163)) (node (node (lf 7600842263877932630150) (lf 7379517371482252951582) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1515577) (lf 7748524305053594992660) (lf 1515577) (lf 1515577)) (node (lf 121510733439179) (lf 1044950570056351826) (lf 121510733439179) (lf 121510733439179)) (lf 3359035)) (node (node (lf 1270046982769180699) (lf 8043744299713359953998) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1515681) (lf 8707601877799440515098) (lf 1515681) (lf 1515681)) (lf 1892551) (lf 3252619)) (node (node (lf 1026919682631049348) (lf 891803996489564198) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8043708269824413548682) (lf 7453367401470543560740) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 111225898279995991998988336) (lf 6198808653873847435288))) (node (node (node (lf 1677860869) (lf 6862963500321660567580) (lf 1677860869) (lf 1677860869)) (node (lf 792729753094504590) (lf 8560199055398266290190) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 119311307415701) (lf 945849387618811946) (lf 119311307415701) (lf 119311307415701)) (lf 3375377)) (node (node (lf 46732801187861) (lf 8043699237328807100446) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622825) (lf 6125057705276382412822) (lf 16711622825) (lf 16711622825)) (lf 6241820701) (lf 3162439)) (node (node (lf 10478164998020239958042) (lf 88520216395790) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8412670172896167502018) (lf 8560054946807259938842) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 136904835670185) (lf 878297595049787416)) (node (node (lf 1035923583082487942) (lf 1062957275004371012) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14832738507) (lf 8560235096289913225252) (lf 14832738507) (lf 14832738507)) (lf 7852433461) (lf 7895918115857467949080))) (node (node (node (lf 1663115) (lf 9150422815860589019164) (lf 1663115) (lf 1663115)) (node (lf 16174686381) (lf 7453178241490100633620) (lf 16174686381) (lf 16174686381)) (node (lf 14564384967) (lf 8560235113882099269700) (lf 14564384967) (lf 14564384967)) (lf 3391773)) (node (node (lf 47830836387863) (lf 7527172394363048755240) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107771) (lf 747680008897871894) (lf 8389107771) (lf 8389107771)) (lf 6376054863) (lf 3359063)) (node (node (lf 34636696838159) (lf 882794047717539862) (lf 34636696838159) (lf 34636696838159)) (node (lf 7896134315035445444742) (lf 891797396399898650) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 68726792233005) (lf 8043465042451602014224)) (node (node (lf 8560118009301034123428) (lf 6124985643284297842702) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 61028197523471) (lf 7305793449980110340134) (lf 61028197523471) (lf 61028197523471)) (lf 113643749955257345633878072) (lf 8855193843688383250456))) (node (node (node (lf 918828892453732490) (lf 9150341752166807830558) (lf 918828892453732490) (lf 918828892453732490)) (node (lf 12685058213) (lf 7453232284685629177876) (lf 12685058213) (lf 12685058213)) (node (lf 14564384969) (lf 8707908146763358076998) (lf 14564384969) (lf 14564384969)) (lf 3309863)) (node (node (lf 963870386419851398) (lf 8855364992568851546158) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4228341815) (lf 891795197376643094) (lf 4228341815) (lf 4228341815)) (lf 1892581) (lf 3178861)) (node (node (lf 1319071) (lf 945840592800858138) (lf 1319071) (lf 1319071)) (node (lf 972891882211819716) (lf 7231871364596804927524) (lf 972891882211819716) (lf 972891882211819716)) (lf 139104127590605) (lf 8043555114444149587984)) (node (node (lf 1053944578930204810) (lf 693632415725469710) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 14027448521) (lf 909818391576526886) (lf 14027448521) (lf 14027448521)) (lf 14020102025498824769596) (lf 7379517368183718068248))))) (node (node (node (node (node (lf 1106053) (lf 7822320290746845429784) (lf 1106053) (lf 1106053)) (node (lf 11068316686594672508964) (lf 7453223274187839537166) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 16174948553) (lf 945847188998209574) (lf 16174948553) (lf 16174948553)) (lf 1056889)) (node (node (lf 43432789811215) (lf 7379481342685233922078) (lf 43432789811215) (lf 43432789811215)) (node (lf 1499191) (lf 7231889370199221420052) (lf 1499191) (lf 1499191)) (node (lf 16711885001) (lf 108859436679238) (lf 16711885001) (lf 16711885001)) (lf 3260715)) (node (node (lf 84628054252200188107210772) (lf 8043618185729653817398) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228243487) (lf 1044917584304865302) (lf 4228243487) (lf 4228243487)) (lf 128658297356482) (lf 3211631)) (node (node (lf 29140078370853) (lf 765702107411333156) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663051) (lf 8707610890496253411364) (lf 1663051) (lf 1663051)) (lf 9298240007368016167084) (lf 7600896307069098344464))) (node (node (node (lf 1613957) (lf 7600770212876601507868) (lf 1613957) (lf 1613957)) (node (lf 1433647) (lf 765690009360875534) (lf 1433647) (lf 1433647)) (node (lf 64327135158293) (lf 8560181056392919564330) (lf 64327135158293) (lf 64327135158293)) (lf 3482023)) (node (node (lf 3288473615) (lf 8043618172535514284062) (lf 3288473615) (lf 3288473615)) (node (lf 8120639541) (lf 8707809040083765051412) (lf 8120639541) (lf 8120639541)) (node (lf 120410684874907) (lf 127551134351464) (lf 120410684874907) (lf 120410684874907)) (lf 3408193)) (node (node (lf 120409073901723) (lf 725162012908371982) (lf 120409073901723) (lf 120409073901723)) (node (lf 1663171) (lf 7305658335394219212826) (lf 1663171) (lf 1663171)) (lf 66528037642281) (lf 3539321)) (node (node (lf 161631833489447) (lf 882798996258062378) (lf 161631833489447) (lf 161631833489447)) (node (lf 59928820162635) (lf 882795694703280164) (lf 59928820162635) (lf 59928820162635)) (lf 132506990739664) (lf 8043483061248158040088))) (node (node (node (lf 2751668241) (lf 7379481341585722294300) (lf 2751668241) (lf 2751668241)) (node (lf 3288719401) (lf 1044913186661007374) (lf 3288719401) (lf 3288719401)) (node (lf 972894631594852500) (lf 93466273890346) (lf 972894631594852500) (lf 972894631594852500)) (lf 3277077)) (node (node (lf 117108525703317) (lf 8043735266125826129950) (lf 117108525703317) (lf 117108525703317)) (node (lf 1414164371881811994) (lf 7748371183765775745046) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 14832853197) (lf 3342663)) (node (node (lf 14832345243) (lf 765700457271476244) (lf 14832345243) (lf 14832345243)) (node (lf 1630279) (lf 7453367395972985421850) (lf 1630279) (lf 1630279)) (lf 9150666052578913616040) (lf 878294296917508126)) (node (node (lf 2751782949) (lf 108862456578118) (lf 2751782949) (lf 2751782949)) (node (lf 14832738501) (lf 1062939679395774500) (lf 14832738501) (lf 14832738501)) (lf 2040023) (lf 6346436649659320827928))) (node (node (node (lf 13624369291) (lf 8855419025868775440412) (lf 13624369291) (lf 13624369291)) (node (lf 1491124) (lf 6125057704176870785044) (lf 1491124) (lf 1491124)) (node (lf 14430036119) (lf 1062957271984472132) (lf 14430036119) (lf 14430036119)) (lf 3408159)) (node (node (lf 1252047979033067543) (lf 9150485872852442087464) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8389107757) (lf 7748398205363540017174) (lf 8389107757) (lf 8389107757)) (lf 761945) (lf 3408225)) (node (node (lf 87421577519247) (lf 1062938032812687382) (lf 87421577519247) (lf 87421577519247)) (node (lf 57729259987013) (lf 8560235090792355086362) (lf 57729259987013) (lf 57729259987013)) (lf 1639378441399271468) (lf 7526974222785304559632)) (node (node (lf 1400875) (lf 6051207674188580175886) (lf 1400875) (lf 1400875)) (node (lf 113813078204559) (lf 882796793812254758) (lf 113813078204559) (lf 113813078204559)) (lf 2072763) (lf 7379481339386699038744)))) (node (node (node (node (lf 1597575) (lf 9298059816646293913624) (lf 1597575) (lf 1597575)) (node (lf 11611234469) (lf 7231871352502177021966) (lf 11611234469) (lf 11611234469)) (node (lf 50033618231379) (lf 1062940778907402278) (lf 50033618231379) (lf 50033618231379)) (lf 3195139)) (node (node (lf 1216014782356914191) (lf 8855220868584682405918) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12416639143) (lf 8707628896098669903892) (lf 12416639143) (lf 12416639143)) (node (lf 1794139) (lf 1044946171607187530) (lf 1794139) (lf 1794139)) (lf 3440941)) (node (node (lf 972878685320454294) (lf 8043708259921224646714) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1056829) (lf 6125057707475405668378) (lf 1056829) (lf 1056829)) (lf 15906676933) (lf 3342703)) (node (node (lf 1315079681447600132) (lf 909817293339967524) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 181425459003467) (lf 7305676355290286866468) (lf 181425459003467) (lf 181425459003467)) (lf 9298240007367613317292) (lf 7822320286348798918672))) (node (node (node (lf 10134610055) (lf 8855148809891132719132) (lf 10134610055) (lf 10134610055)) (node (lf 61026049810471) (lf 7748515294555805351950) (lf 61026049810471) (lf 61026049810471)) (node (lf 102762089264516544363790356) (lf 7748542331546732412970) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3178761)) (node (node (lf 14026940559) (lf 7527172388865490616350) (lf 14026940559) (lf 14026940559)) (node (lf 12416639145) (lf 1062930883705405460) (lf 12416639145) (lf 12416639145)) (lf 1810525) (lf 3522881)) (node (node (lf 981886983818403978) (lf 765700456868823054) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1459212463857270853) (lf 8707610884998695272474) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 132506789404841) (lf 3416479)) (node (node (lf 100616656707719) (lf 1044928582843695146) (lf 100616656707719) (lf 100616656707719)) (node (lf 12249124504285802504266) (lf 891802893555384356) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 1085497268139327664) (lf 6641539518842936737816))) (node (node (node (lf 1188972293469110276) (lf 8043600157037493141532) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 7583703057) (lf 6272568606372032331796) (lf 7583703057) (lf 7583703057)) (node (lf 48934106587159) (lf 8707755023276515573828) (lf 48934106587159) (lf 48934106587159)) (lf 3277079)) (node (node (lf 810733705035423876) (lf 9298140884738121613342) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12550758555) (lf 738672810045767702) (lf 12550758555) (lf 12550758555)) (lf 14832803997) (lf 3260747)) (node (node (lf 1302559) (lf 945844442366623764) (lf 1302559) (lf 1302559)) (node (lf 179225630408775) (lf 882790196742488090) (lf 179225630408775) (lf 179225630408775)) (lf 1925323) (lf 900827139535339566)) (node (node (lf 7046766629) (lf 111061479833674) (lf 7046766629) (lf 7046766629)) (node (lf 1695823) (lf 7305676356389798494246) (lf 1695823) (lf 1695823)) (lf 1892567) (lf 6862945483724127797272))) (node (node (node (lf 13758505093) (lf 6420223629252828135454) (lf 13758505093) (lf 13758505093)) (node (lf 64325255864341) (lf 7453223277486374420500) (lf 64325255864341) (lf 64325255864341)) (node (lf 8120901719) (lf 8707773038774536716358) (lf 8120901719) (lf 8120901719)) (lf 3260709)) (node (node (lf 118207768879239) (lf 7527172397661583638574) (lf 118207768879239) (lf 118207768879239)) (node (lf 12685107357) (lf 7453367393773962166294) (lf 12685107357) (lf 12685107357)) (lf 1810649) (lf 3514795)) (node (node (lf 87971601793166) (lf 747686059164614682) (lf 87971601793166) (lf 87971601793166)) (node (lf 114912455614661) (lf 8707908122574102265882) (lf 114912455614661) (lf 114912455614661)) (lf 139104127639725) (lf 6346391609265000529936)) (node (node (lf 163830319906859) (lf 675618016813301774) (lf 163830319906859) (lf 163830319906859)) (node (lf 114363102445710) (lf 8560181054193896308774) (lf 114363102445710) (lf 114363102445710)) (lf 1794235) (lf 7895990173451506008088)))) (node (node (node (node (lf 172037) (lf 6198817663272125448220) (lf 172037) (lf 172037)) (node (lf 11879686309) (lf 8707610878401625505806) (lf 11879686309) (lf 11879686309)) (node (lf 120410953392339) (lf 7453367404769078444074) (lf 120410953392339) (lf 120410953392339)) (lf 3260675)) (node (node (lf 113810124955783) (lf 7600869293167915466782) (lf 113810124955783) (lf 113810124955783)) (node (lf 1499303) (lf 7453367392674450538516) (lf 1499303) (lf 1499303)) (node (lf 12765570287955625001034) (lf 111058459934794) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3391797)) (node (node (lf 50029859676187) (lf 9298140900131284402234) (lf 50029859676187) (lf 50029859676187)) (node (lf 1548465) (lf 7453223280784909303834) (lf 1548465) (lf 1548465)) (lf 1908967) (lf 3482023)) (node (node (lf 810742502202318980) (lf 90170758955044) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 129207314784459) (lf 765702103988781092) (lf 129207314784459) (lf 129207314784459)) (lf 201218077605934) (lf 8043708236831480463376))) (node (node (node (lf 13355901063) (lf 6862945485923151052828) (lf 13355901063) (lf 13355901063)) (node (lf 97318524510375) (lf 8560181040999756775438) (lf 97318524510375) (lf 97318524510375)) (node (lf 121510330785989) (lf 909820591002435626) (lf 121510330785989) (lf 121510330785989)) (lf 3211535)) (node (node (lf 29139004497941) (lf 8043681222930297585694) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622745) (lf 7453178242589612261398) (lf 12416622745) (lf 12416622745)) (lf 6241869853) (lf 3227973)) (node (node (lf 51129237069845) (lf 945844441963970574) (lf 51129237069845) (lf 51129237069845)) (node (lf 117111747322053) (lf 7305676349792728727578) (lf 117111747322053) (lf 117111747322053)) (lf 136905372803273) (lf 3383707)) (node (node (lf 127005875298439) (lf 909834887673495620) (lf 127005875298439) (lf 127005875298439)) (node (lf 121509793849541) (lf 8707773020082839044132) (lf 121509793849541) (lf 121509793849541)) (lf 8121131061) (lf 7526983234382605828120))) (node (node (node (lf 1171595) (lf 7896044218846057807900) (lf 1171595) (lf 1171595)) (node (lf 16174686383) (lf 6272586620770541846548) (lf 16174686383) (lf 16174686383)) (node (lf 12617996333166656897094) (lf 8707773037675025088580) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 3195163)) (node (node (lf 954862087519248516) (lf 7822230227550390878248) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4094124085) (lf 7453232285785140805654) (lf 4094124085) (lf 4094124085)) (lf 6376087639) (lf 3457357)) (node (node (lf 34636696870927) (lf 738678859641421846) (lf 34636696870927) (lf 34636696870927)) (node (lf 127007486189767) (lf 8560181047596826542106) (lf 127007486189767) (lf 127007486189767)) (lf 68727060930637) (lf 5829855753602429288464)) (node (node (lf 128104984289447) (lf 127554154250344) (lf 128104984289447) (lf 128104984289447)) (node (lf 43435743043599) (lf 8707628905994274553894) (lf 43435743043599) (lf 43435743043599)) (lf 136354878636214) (lf 7822176175558769311768))) (node (node (node (lf 774704907479498884) (lf 7527028273677414498334) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 93091568025198314593222676) (lf 6272640663966070390804) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973286937) (lf 8707809067571555745862) (lf 5973286937) (lf 5973286937)) (lf 3211559)) (node (node (lf 963857191877664902) (lf 8043681231726390607918) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12684992669) (lf 7748524306153106620438) (lf 12684992669) (lf 12684992669)) (lf 1777825) (lf 3228009)) (node (node (lf 270365) (lf 909815645750247450) (lf 270365) (lf 270365)) (node (lf 128107132035269) (lf 1062934182240288794) (lf 128107132035269) (lf 128107132035269)) (lf 139104396091597) (lf 9297870661063897497616)) (node (node (lf 129205167038635) (lf 7748326143371455447054) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436416017) (lf 7748542329347709157414) (lf 5436416017) (lf 5436416017)) (lf 68727329366109) (lf 7600869289869380583448)))) (node (node (node (node (lf 4630683653) (lf 6715326497336932417564) (lf 4630683653) (lf 4630683653)) (node (lf 130304812884133) (lf 7305676343195658960910) (lf 130304812884133) (lf 130304812884133)) (node (lf 119861130453186) (lf 882798992835510314) (lf 119861130453186) (lf 119861130453186)) (lf 3326211)) (node (node (lf 7600842271574581174410) (lf 8043600158137004769310) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 3825655861) (lf 891794097865015316) (lf 3825655861) (lf 3825655861)) (node (lf 14832853203) (lf 1062964968163213394) (lf 14832853203) (lf 14832853203)) (lf 3391803)) (node (node (lf 1270064574955225115) (lf 88520619204628) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1450145) (lf 738675008666370074) (lf 1450145) (lf 1450145)) (lf 1892519) (lf 3408249)) (node (node (lf 1368103) (lf 909818394999078950) (lf 1368103) (lf 1368103)) (node (lf 8634004080183119200394) (lf 7748515306650433257508) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 111225898279994892218925104) (lf 6420169582758764707864))) (node (node (node (lf 2751602693) (lf 8043555121041219354652) (lf 2751602693) (lf 2751602693)) (node (lf 96768768688294) (lf 8560235084195285319694) (lf 96768768688294) (lf 96768768688294)) (node (lf 121510330671253) (lf 945849388021465130) (lf 121510330671253) (lf 121510330671253)) (lf 3457297)) (node (node (lf 10182836931263069331460) (lf 8043708244528061857822) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 16711622809) (lf 6272631657866327261206) (lf 16711622809) (lf 16711622809)) (lf 8389369933) (lf 3211591)) (node (node (lf 10478164998020239958036) (lf 725162013311025172) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 7822338331541218279556) (lf 8707628899397204787226) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 9150666052579048063176) (lf 900827138058944536)) (node (node (lf 1035927981128999046) (lf 107762944950340) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 15906480331) (lf 8707809048879858073636) (lf 15906480331) (lf 15906480331)) (lf 68727597867093) (lf 8043492068447412797464))) (node (node (node (lf 10403045515) (lf 9297996768450533867548) (lf 10403045515) (lf 10403045515)) (node (lf 11879653521) (lf 7748326146669990330388) (lf 11879653521) (lf 11879653521)) (node (lf 119311441649815) (lf 945863681269973060) (lf 119311441649815) (lf 119311441649815)) (lf 3440925)) (node (node (lf 47832447000599) (lf 7600959370658021179432) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094074925) (lf 747680009300525078) (lf 4094074925) (lf 4094074925)) (lf 6375989279) (lf 3359067)) (node (node (lf 52228882882575) (lf 891801246972297238) (lf 52228882882575) (lf 52228882882575)) (node (lf 8486430125394151096454) (lf 7748542322750639390746) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1639378441600868428) (lf 5829873768000938803216)) (node (node (lf 1044931881915957412) (lf 7231790287708884205582) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 61029271330831) (lf 7453367402570055188518) (lf 61029271330831) (lf 61029271330831)) (lf 16712016089) (lf 9150341748868272947224))) (node (node (node (lf 918828892453683332) (lf 6862963501421172195358) (lf 918828892453683332) (lf 918828892453683332)) (node (lf 12685058197) (lf 7748380189865518874644) (lf 12685058197) (lf 12685058197)) (node (lf 14564384921) (lf 1044943972583931974) (lf 14564384921) (lf 14564384921)) (lf 3326247)) (node (node (lf 1253401) (lf 9150512897748741242926) (lf 1253401) (lf 1253401)) (node (lf 4228341807) (lf 8560199059796312801302) (lf 4228341807) (lf 4228341807)) (lf 1925349) (lf 3244397)) (node (node (lf 1319069) (lf 1062938033081122842) (lf 1319069) (lf 1319069)) (node (lf 1044949476249747652) (lf 7305658340891777351716) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 139104127590573) (lf 7379481334988652527632)) (node (node (lf 1053944579064422538) (lf 6125057700878335901710) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 16174948559) (lf 909818391979180070) (lf 16174948559) (lf 16174948559)) (lf 14020102025498287898684) (lf 7600878297068635340824))))) (node (node (node (node (node (lf 1138821) (lf 7896107267041817853976) (lf 1138821) (lf 1138821)) (node (lf 11068532865974057410602) (lf 7748371179367729233934) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 14027399313) (lf 8707908129171172032550) (lf 14027399313) (lf 14027399313)) (lf 1056881)) (node (node (lf 43433863553039) (lf 7600842271570151194654) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339772698647) (lf 7305676346494193844244) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564270233) (lf 8560235117180634153034) (lf 14564270233) (lf 14564270233)) (lf 3309867)) (node (node (lf 119307280507029) (lf 7896107283534492270646) (lf 119307280507029) (lf 119307280507029)) (node (lf 516157) (lf 1044917584707518486) (lf 516157) (lf 516157)) (lf 15906709733) (lf 3244399)) (node (node (lf 1315079681447624741) (lf 882795697723179044) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 50033081294923) (lf 747687705479266340) (lf 50033081294923) (lf 50033081294923)) (lf 8855504637150434525356) (lf 7822257235954015617040))) (node (node (node (lf 11074183301) (lf 7822131141761518780444) (lf 11074183301) (lf 11074183301)) (node (lf 26941189349415) (lf 765690009763528718) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327403610181) (lf 8707755008982864412714) (lf 64327403610181) (lf 64327403610181)) (lf 3514795)) (node (node (lf 5435957263) (lf 8855274911780210950174) (lf 5435957263) (lf 5435957263)) (node (lf 3825541145) (lf 945837292990906388) (lf 3825541145) (lf 3825541145)) (node (lf 14698569883) (lf 129750157607020) (lf 14698569883) (lf 14698569883)) (lf 3440961)) (node (node (lf 837756402579759242) (lf 725164211931660302) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1728707) (lf 7453232287984164061210) (lf 1728707) (lf 1728707)) (lf 1621361844068098120) (lf 3187075)) (node (node (lf 161631833538599) (lf 891806195512819754) (lf 161631833538599) (lf 161631833538599)) (node (lf 59928551710789) (lf 7453376408669798318116) (lf 59928551710789) (lf 59928551710789)) (lf 132506990739632) (lf 6198817661073102192664))) (node (node (node (lf 4899151889) (lf 7600842270470639566876) (lf 4899151889) (lf 4899151889)) (node (lf 3288719377) (lf 1062927585170522126) (lf 3288719377) (lf 3288719377)) (node (lf 990909030104334484) (lf 7453376426261984362564) (lf 990909030104334484) (lf 990909030104334484)) (lf 3326229)) (node (node (lf 99516071190661) (lf 8043744273325080887326) (lf 99516071190661) (lf 99516071190661)) (node (lf 12685107371) (lf 8560027923010472411158) (lf 12685107371) (lf 12685107371)) (lf 14832853149) (lf 3162443)) (node (node (lf 12684861589) (lf 882794047583322132) (lf 12684861589) (lf 12684861589)) (node (lf 47834058006599) (lf 7748515301152875118618) (lf 47834058006599) (lf 47834058006599)) (lf 1941739) (lf 878304192522305566)) (node (node (lf 57727112241189) (lf 108862456627270) (lf 57727112241189) (lf 57727112241189)) (node (lf 15906480325) (lf 1062939679798427684) (lf 15906480325) (lf 15906480325)) (lf 2039991) (lf 6420223625954293252120))) (node (node (node (lf 13624500363) (lf 9150566931048665137180) (lf 13624500363) (lf 13624500363)) (node (lf 1523892) (lf 6272631656766815633428) (lf 1523892) (lf 1523892)) (node (lf 972895731106496662) (lf 107759925051460) (lf 972895731106496662) (lf 972895731106496662)) (lf 3178789)) (node (node (lf 1252047979033116695) (lf 8043618180232095678508) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8389107741) (lf 765694407407386646) (lf 8389107741) (lf 8389107741)) (lf 1056861) (lf 3440993)) (node (node (lf 720663361889681550) (lf 88520753266710) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 4899528773) (lf 8707809043382299934746) (lf 4899528773) (lf 4899528773)) (lf 132507057873101) (lf 7600761199080276983824)) (node (node (lf 32438747504683) (lf 7231799294908138962958) (lf 32438747504683) (lf 32438747504683)) (node (lf 114363102478534) (lf 882796794214907942) (lf 114363102478534) (lf 114363102478534)) (lf 16980336827) (lf 7527055291976643887128)))) (node (node (node (node (lf 1597579) (lf 9150512885654113337368) (lf 1597579) (lf 1597579)) (node (lf 130303739125925) (lf 7305658328797149446158) (lf 130303739125925) (lf 130303739125925)) (node (lf 5839167571) (lf 1062940779310055462) (lf 5839167571) (lf 5839167571)) (lf 3219847)) (node (node (lf 1216014783430656015) (lf 9297942726354516951070) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 1515703) (lf 765693307895758868) (lf 1515703) (lf 1515703)) (node (lf 52232909905947) (lf 1044946172009840714) (lf 52232909905947) (lf 52232909905947)) (lf 3457325)) (node (node (lf 972878685320454292) (lf 8043735281518988918842) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 466993) (lf 6272631660065350516762) (lf 466993) (lf 466993)) (lf 15906676901) (lf 3408241)) (node (node (lf 99517413531813) (lf 1044925284308811812) (lf 99517413531813) (lf 99517413531813)) (node (lf 181425459019851) (lf 7453250307880231714852) (lf 181425459019851) (lf 181425459019851)) (lf 201218144985166) (lf 7896107262643771342864))) (node (node (node (lf 11208351879) (lf 9150296715071022415900) (lf 11208351879) (lf 11208351879)) (node (lf 34637770743823) (lf 882783599672721422) (lf 34637770743823) (lf 34637770743823)) (node (lf 102762974726248130400518164) (lf 8560199070791429079082) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3211529)) (node (node (lf 936845490254913678) (lf 7600959365160463040542) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12416639129) (lf 81371645984788) (lf 12416639129) (lf 12416639129)) (lf 6241869909) (lf 3547567)) (node (node (lf 981886983952621706) (lf 882794047180668942) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1459208065542299652) (lf 747682207921127450) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 128108608430249) (lf 3473789)) (node (node (lf 127004935774343) (lf 93469293789226) (lf 127004935774343) (lf 127004935774343)) (node (lf 12249124504285802504260) (lf 891802893958037540) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 958547) (lf 6715326495137909162008))) (node (node (node (lf 1188989885655154692) (lf 7379535384781250838556) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 11879702701) (lf 7748308132271480815636) (lf 11879702701) (lf 11879702701)) (node (lf 48934106488855) (lf 891820485741428804) (lf 48934106488855) (lf 48934106488855)) (lf 3408153)) (node (node (lf 954848893111279748) (lf 9298239963929923944478) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1532075) (lf 6272640665065582018582) (lf 1532075) (lf 1532075)) (lf 16980353229) (lf 3293515)) (node (node (lf 17044242358287) (lf 1044923634168954900) (lf 17044242358287) (lf 17044242358287)) (node (lf 179226167279687) (lf 882790197145141274) (lf 179226167279687) (lf 179226167279687)) (lf 1925291) (lf 954870335063883822)) (node (node (lf 97318121824421) (lf 111061479882826) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535523139655) (lf 7453250308979743342630) (lf 44535523139655) (lf 44535523139655)) (lf 1892535) (lf 7379454317788934766616))) (node (node (node (lf 13758603397) (lf 6641584558137745408030) (lf 13758603397) (lf 13758603397)) (node (lf 64325524299813) (lf 7748371182666264117268) (lf 64325524299813) (lf 64325524299813)) (node (lf 5973401625) (lf 909835983762571334) (lf 5973401625) (lf 5973401625)) (lf 3309861)) (node (node (lf 100615985488007) (lf 7600959373956556062766) (lf 100615985488007) (lf 100615985488007)) (node (lf 12685058221) (lf 7748515298953851863062) (lf 12685058221) (lf 12685058221)) (lf 1810641) (lf 3539297)) (node (node (lf 87971601760398) (lf 765700457674129434) (lf 87971601760398) (lf 87971601760398)) (node (lf 119310502125765) (lf 1044919783328120858) (lf 119310502125765) (lf 119310502125765)) (lf 130307900154029) (lf 6862900443329807499280)) (node (node (lf 163831125213227) (lf 6051225688587089690638) (lf 163831125213227) (lf 163831125213227)) (node (lf 113813011087502) (lf 8707755006783841157158) (lf 113813011087502) (lf 113813011087502)) (lf 15772377275) (lf 8043564126041450856472)))) (node (node (node (node (lf 303109) (lf 6346391615862070296604) (lf 303109) (lf 303109)) (node (lf 130304007577765) (lf 747675610851360782) (lf 130304007577765) (lf 130304007577765)) (node (lf 981902380739748034) (lf 7748515309948968140842) (lf 981902380739748034) (lf 981902380739748034)) (lf 3285391)) (node (node (lf 6420178585566483398790) (lf 8043591150937750011934) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1499287) (lf 7748515297854340235284) (lf 1499287) (lf 1499287)) (node (lf 12765570287955625000986) (lf 8707908153360427843666) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3424565)) (node (node (lf 50031738724379) (lf 8855365006862502707272) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548449) (lf 7748371185964799000602) (lf 1548449) (lf 1548449)) (lf 15638257863) (lf 3506545)) (node (node (lf 1026915284316102788) (lf 765703206922960934) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 120410416439435) (lf 765702104391434276) (lf 120410416439435) (lf 120410416439435)) (lf 1974385) (lf 8043744265628499492880))) (node (node (node (lf 13356032135) (lf 7379454319987958022172) (lf 13356032135) (lf 13356032135)) (node (lf 97318524477583) (lf 8707754993589701623822) (lf 97318524477583) (lf 97318524477583)) (node (lf 121510330785941) (lf 8560235099588448108586) (lf 121510330785941) (lf 121510330785941)) (lf 3244303)) (node (node (lf 46731190542357) (lf 9150485867354883948574) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622837) (lf 8707556839604143472662) (lf 16711622837) (lf 16711622837)) (lf 6241820749) (lf 3293509)) (node (node (lf 10478020867438799962132) (lf 1044923633766301710) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 125907840344261) (lf 7453250302382673575962) (lf 125907840344261) (lf 125907840344261)) (lf 136905372803241) (lf 878288798956634136)) (node (node (lf 819750800968704134) (lf 945863684692525124) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 130305886871749) (lf 909817292064899108) (lf 130305886871749) (lf 130305886871749)) (lf 8389566549) (lf 7600770210677578252312))) (node (node (node (lf 1269899) (lf 8043618171436002656284) (lf 1269899) (lf 1269899)) (node (lf 11879686313) (lf 7231817312605183361044) (lf 11879686313) (lf 11879686313)) (node (lf 119311441748167) (lf 909834884250943556) (lf 119311441748167) (lf 119311441748167)) (lf 3277083)) (node (node (lf 1237015) (lf 7379535391378320605224) (lf 1237015) (lf 1237015)) (node (lf 4094124077) (lf 7748380190965030502422) (lf 4094124077) (lf 4094124077)) (lf 6376087631) (lf 3490125)) (node (node (lf 52228882915343) (lf 747686058896179222) (lf 52228882915343) (lf 52228882915343)) (node (lf 113812943986823) (lf 8707755000186771390490) (lf 113812943986823) (lf 113812943986823)) (lf 68727060930605) (lf 6862873421732043227152)) (node (node (lf 128104984289445) (lf 127554154299496) (lf 128104984289445) (lf 128104984289445)) (node (lf 52232104534031) (lf 765703203500408870) (lf 52232104534031) (lf 52232104534031)) (lf 13872528070710125068344) (lf 7895963151853741735960))) (node (node (node (lf 918820095555354756) (lf 7822176178857304195102) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 12416622757) (lf 7231871355800711905300) (lf 12416622757) (lf 12416622757)) (node (lf 8120901657) (lf 945864780781600838) (lf 8120901657) (lf 8120901657)) (lf 3227943)) (node (node (lf 963870386419859607) (lf 9150485876150976970798) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16980091053) (lf 8707754997987748134934) (lf 16980091053) (lf 16980091053)) (lf 1712289) (lf 3309929)) (node (node (lf 270361) (lf 945840589646340122) (lf 270361) (lf 270361)) (node (lf 128107668906181) (lf 84670180868122) (lf 128107668906181) (lf 128107668906181)) (lf 139104396091565) (lf 7379454313390888255504)) (node (node (lf 1053944579064430763) (lf 8707556835206096961550) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 7583965201) (lf 8560199068592405823526) (lf 7583965201) (lf 7583965201)) (lf 68727329366077) (lf 7822230218754297856024)))) (node (node (node (node (lf 4630814725) (lf 6862900449926877265948) (lf 4630814725) (lf 4630814725)) (node (lf 15906218149) (lf 7453250295785603809294) (lf 15906218149) (lf 15906218149)) (node (lf 1744981) (lf 882798993238163498) (lf 1744981) (lf 1744981)) (lf 3350935)) (node (node (lf 7600842271574581174406) (lf 7379535385880762466334) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3825655833) (lf 7748542319452104507412) (lf 3825655833) (lf 3825655833)) (node (lf 121510733439131) (lf 1062964968565866578) (lf 121510733439131) (lf 121510733439131)) (lf 3522875)) (node (node (lf 1270064576834289691) (lf 88521021857818) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 103366442483872) (lf 738675009069023258) (lf 103366442483872) (lf 103366442483872)) (lf 15503777959) (lf 3424633)) (node (node (lf 1324087980348211239) (lf 945847192018108454) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8634058123378647646346) (lf 8560172045895129923620) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 132507057856721) (lf 6862891440528599253016))) (node (node (node (lf 4899086341) (lf 8855211860285916020764) (lf 4899086341) (lf 4899086341)) (node (lf 96768768688270) (lf 8707809036785230168078) (lf 96768768688270) (lf 96768768688270)) (node (lf 990910679573217476) (lf 8707908131370195288106) (lf 990910679573217476) (lf 990910679573217476)) (lf 3490065)) (node (node (lf 10182981046451145187332) (lf 8855364983772758523934) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1531963) (lf 7231862349700968775702) (lf 1531963) (lf 1531963)) (lf 6241755165) (lf 3227975)) (node (node (lf 10537361557) (lf 725164212334313492) (lf 10537361557) (lf 10537361557)) (node (lf 8412634141899923931268) (lf 765696606430642202) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8855486620552901755048) (lf 878288799225069596)) (node (node (lf 1035927981531652230) (lf 107762944999492) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130306155323589) (lf 945846089083928612) (lf 130306155323589) (lf 130306155323589)) (lf 68727597867061) (lf 8855148807692109463576))) (node (node (node (lf 11476787339) (lf 8043681221830785957916) (lf 11476787339) (lf 11476787339)) (node (lf 16174686377) (lf 8559982885914686996500) (lf 16174686377) (lf 16174686377)) (node (lf 14430134471) (lf 1044942873072304196) (lf 14430134471) (lf 14430134471)) (lf 3473693)) (node (node (lf 47832447049751) (lf 7822320299542938452008) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074909) (lf 7231889371298733047830) (lf 4094074909) (lf 4094074909)) (lf 778333) (lf 3539291)) (node (node (lf 86441664234464075638292494) (lf 909815645481811990) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 8486466154191170060422) (lf 8560199061995336056858) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1639378441600868396) (lf 6346382602065745772560)) (node (node (lf 1044936279962468516) (lf 7748299121773691174926) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 114912858300615) (lf 7748515307749944885286) (lf 114912858300615) (lf 114912858300615)) (lf 136904768684216) (lf 7379472332187444281368))) (node (node (node (lf 918828892453732484) (lf 7379472335485979164702) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12148056213) (lf 8560036929110215540756) (lf 12148056213) (lf 12148056213)) (node (lf 14564368585) (lf 1044943972986585158) (lf 14564368585) (lf 14564368585)) (lf 3162411)) (node (node (lf 1677910037) (lf 9298086850338686091310) (lf 1677910037) (lf 1677910037)) (node (lf 4228341791) (lf 8707773012386257649686) (lf 4228341791) (lf 4228341791)) (lf 1876163) (lf 3309933)) (node (node (lf 1319065) (lf 88521021702170) (lf 1319065) (lf 1319065)) (node (lf 1044953874296258756) (lf 7453232293481722200100) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 130307497500845) (lf 7600842263873569800208)) (node (node (lf 1417261) (lf 6272631653468280750094) (lf 1417261) (lf 1417261)) (node (lf 14027448465) (lf 8560235097389424853030) (lf 14027448465) (lf 14027448465)) (lf 16980484285) (lf 7379535382582227583000))))) (node (node (node (node (node (lf 1597573) (lf 8043681219631762702360) (lf 1597573) (lf 1597573)) (node (lf 11068532865974057410596) (lf 738668411596603406) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 16174948497) (lf 1044926380397887526) (lf 16174948497) (lf 16174948497)) (lf 3162371)) (node (node (lf 43433863667727) (lf 7822203200455068467230) (lf 43433863667727) (lf 43433863667727)) (node (lf 34638307581975) (lf 7453250299084138692628) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711884953) (lf 8707809069770579001418) (lf 16711884953) (lf 16711884953)) (lf 3326251)) (node (node (lf 828750302635278484) (lf 8043681238323460374586) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 516153) (lf 1062931982814380054) (lf 516153) (lf 516153)) (lf 15638241477) (lf 3285391)) (node (node (lf 1315075283132653572) (lf 891802896977936420) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1486237360290627659) (lf 747687705881919524) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 9298240007368015970476) (lf 8043618164838932889616))) (node (node (node (lf 13221666949) (lf 7895918118056491204636) (lf 13221666949) (lf 13221666949)) (node (lf 34637770743847) (lf 7305793436785970806798) (lf 34637770743847) (lf 34637770743847)) (node (lf 64327672045637) (lf 891806192090267690) (lf 64327672045637) (lf 64327672045637)) (lf 3547567)) (node (node (lf 10035389090458612408334) (lf 9150422816960100646942) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 8120639513) (lf 1044916484793237524) (lf 8120639513) (lf 8120639513)) (lf 14698504347) (lf 3473729)) (node (node (lf 981871590655615114) (lf 738678859104550926) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1613893) (lf 7748380193164053757978) (lf 1613893) (lf 1613893)) (lf 1621357445551554600) (lf 3219847)) (node (node (lf 100617059377319) (lf 909820594022334506) (lf 100617059377319) (lf 100617059377319)) (node (lf 59929625469003) (lf 7748524313849688014884) (lf 59929625469003) (lf 59929625469003)) (lf 132506990543024) (lf 6346391613663047041048))) (node (node (node (lf 4899282961) (lf 6862999529118679597084) (lf 4899282961) (lf 4899282961)) (node (lf 3288702993) (lf 78073111101454) (lf 3288702993) (lf 3288702993)) (node (lf 990910679573102740) (lf 7748524331441874059332) (lf 990910679573102740) (lf 990910679573102740)) (lf 3211543)) (node (node (lf 117110136316053) (lf 8855419026968287068190) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685107355) (lf 8707601875600417259542) (lf 12685107355) (lf 12685107355)) (lf 14832804045) (lf 3195211)) (node (node (lf 14832345237) (lf 891801246838079508) (lf 14832345237) (lf 14832345237)) (node (lf 1468220762757857351) (lf 8560172040397571784730) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 15906726091) (lf 981891931754414110)) (node (node (lf 7046766631) (lf 945866983227408458) (lf 7046766631) (lf 7046766631)) (node (lf 15906611405) (lf 90167739007012) (lf 15906611405) (lf 15906611405)) (lf 16711999671) (lf 6641584554839210524696))) (node (node (node (lf 13758603403) (lf 9298140883638609985564) (lf 13758603403) (lf 13758603403)) (node (lf 1523894) (lf 7231862348601457147924) (lf 1523894) (lf 1523894)) (node (lf 1777753) (lf 7748542346939895201862) (lf 1777753) (lf 1777753)) (lf 3195173)) (node (node (lf 100615985504407) (lf 7379508373079091216430) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685107381) (lf 765694407810039830) (lf 12685107381) (lf 12685107381)) (lf 1056857) (lf 3473761)) (node (node (lf 720663361889681550) (lf 88520753315862) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 7047028807) (lf 945840591525789722) (lf 7047028807) (lf 7047028807)) (lf 132507057873069) (lf 8043483056850111528976)) (node (node (lf 1342104577880981547) (lf 8559964868217642598414) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 936862535504150670) (lf 7453376409769309945894) (lf 936862535504150670) (lf 936862535504150670)) (lf 1925339) (lf 7600842268271616311320)))) (node (node (node (node (lf 106661890015364) (lf 8043744270026546003992) (lf 106661890015364) (lf 106661890015364)) (node (lf 12684992683) (lf 7453232281387094294542) (lf 12684992683) (lf 12684992683)) (node (lf 6107603027) (lf 91267250634790) (lf 6107603027) (lf 6107603027)) (lf 3227907)) (node (node (lf 1216014783430770703) (lf 6862999530218191224862) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416639143) (lf 765693308298412052) (lf 12416639143) (lf 12416639143)) (node (lf 52232909840411) (lf 1062960570116702282) (lf 52232909840411) (lf 52232909840411)) (lf 3506477)) (node (node (lf 1269787) (lf 8855419042361449857082) (lf 1269787) (lf 1269787)) (node (lf 96718788214909369626001440) (lf 7231862351899992031258) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 15369543845) (lf 3441009)) (node (node (lf 125905692598437) (lf 90170758905892) (lf 125905692598437) (lf 125905692598437)) (node (lf 120410416455883) (lf 7748398213060121411620) (lf 120410416455883) (lf 120410416455883)) (lf 1648379043718479918) (lf 8043681215233716191248))) (node (node (node (lf 13355835527) (lf 9297870667660967264284) (lf 13355835527) (lf 13355835527)) (node (lf 61026049810447) (lf 882783600075374606) (lf 61026049810447) (lf 61026049810447)) (node (lf 119311307530437) (lf 8707773023381373927466) (lf 119311307530437) (lf 119311307530437)) (lf 3293449)) (node (node (lf 1220629) (lf 7822320294045380313118) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 6051225692985136201750) (lf 16711622839) (lf 16711622839)) (lf 6241869901) (lf 3178821)) (node (node (lf 1286173) (lf 891801246435426318) (lf 1286173) (lf 1286173)) (node (lf 1459212463588810756) (lf 747682208323780634) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 136904835899593) (lf 3506557)) (node (node (lf 100617059360903) (lf 93469293838378) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912724082885) (lf 7748542328248197529636) (lf 114912724082885) (lf 114912724082885)) (lf 8389599349) (lf 6862900447727854010392))) (node (node (node (lf 1188989886728896516) (lf 7527109337371195686940) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 11879702697) (lf 6051225691885624573972) (lf 11879702697) (lf 11879702697)) (node (lf 52232641470487) (lf 891820486144081988) (lf 52232641470487) (lf 52232641470487)) (lf 3424537)) (node (node (lf 954862087519273109) (lf 7600842277067709333544) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1532059) (lf 7231871356900223533078) (lf 1532059) (lf 1532059)) (lf 14832738461) (lf 3342667)) (node (node (lf 34636696870935) (lf 88520619048980) (lf 34636696870935) (lf 34636696870935)) (node (lf 179226167328839) (lf 7453376403172240179226) (lf 179226167328839) (lf 179226167328839)) (lf 15772246187) (lf 954870335869190202)) (node (node (lf 101716168335525) (lf 115459526344786) (lf 101716168335525) (lf 101716168335525)) (node (lf 52232104534087) (lf 7748398214159633039398) (lf 52232104534087) (lf 52232104534087)) (lf 1761463) (lf 7527028270378879615000))) (node (node (node (lf 13758734469) (lf 6862945487022662680606) (lf 13758734469) (lf 13758734469)) (node (lf 64324987297813) (lf 738671710131486740) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120901717) (lf 909835984165224518) (lf 8120901717) (lf 8120901717)) (lf 3326245)) (node (node (lf 118209782210711) (lf 7822320302841473335342) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058205) (lf 8707745990788493377558) (lf 12685058205) (lf 12685058205)) (lf 1810593) (lf 3178857)) (node (node (lf 1318945) (lf 882794047985975322) (lf 1318945) (lf 1318945)) (node (lf 128106595147973) (lf 1044919783730774042) (lf 128106595147973) (lf 128106595147973)) (lf 132507057823949) (lf 7379409277394614468624)) (node (node (lf 163831125229611) (lf 7231817309306648477710) (lf 163831125229611) (lf 163831125229611)) (node (lf 5436465225) (lf 891803993067012134) (lf 5436465225) (lf 5436465225)) (lf 138554170359994) (lf 9150368770466037219352)))) (node (node (node (node (lf 565253) (lf 6420178592157042720796) (lf 565253) (lf 565253)) (node (lf 15906250925) (lf 747675611254013966) (lf 15906250925) (lf 15906250925)) (node (lf 117661972979906) (lf 8560172049193664806954) (lf 117661972979906) (lf 117661972979906)) (lf 3293443)) (node (node (lf 7600770206283894702214) (lf 6863008537417445982238) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12282290327) (lf 882786898610257940) (lf 12282290327) (lf 12282290327)) (node (lf 12765570287955624935450) (lf 1044950569653698642) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3359031)) (node (node (lf 50031738740763) (lf 8043744296414825070664) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515697) (lf 8560027925209495666714) (lf 1515697) (lf 1515697)) (lf 15638257831) (lf 3539313)) (node (node (lf 1026919682362613892) (lf 882796797234806822) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8634058124478226456770) (lf 7305793448880598712356) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 62129856946281) (lf 5829873772398985314328))) (node (node (node (lf 891803995751956615) (lf 8043537106642709839900) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 96218744414351) (lf 7748542316153569624078) (lf 96218744414351) (lf 96218744414351)) (node (lf 117112149942421) (lf 8707809052178392956970) (lf 117112149942421) (lf 117112149942421)) (lf 3293455)) (node (node (lf 46732801155093) (lf 9298059819944828796958) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416524441) (lf 693636813369327638) (lf 12416524441) (lf 12416524441)) (lf 8389369941) (lf 3342661)) (node (node (lf 10478164982626875818004) (lf 1062938032275816462) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 125908377247941) (lf 7748398207562563272730) (lf 125908377247941) (lf 125908377247941)) (lf 132506789159081) (lf 878294296514854936)) (node (node (lf 1035927981531660455) (lf 1044942876494856260) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 13758980293) (lf 909817292467552292) (lf 13758980293) (lf 13758980293)) (lf 8389566517) (lf 7822131139562495524888))) (node (node (node (lf 1400971) (lf 8855274910680699322396) (lf 1400971) (lf 1400971)) (node (lf 11879686289) (lf 7305604288900155785236) (lf 11879686289) (lf 11879686289)) (node (lf 14564384979) (lf 909834884653596740) (lf 14564384979) (lf 14564384979)) (lf 3375389)) (node (node (lf 30238650343447) (lf 8043618178033072422952) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124061) (lf 8707610882799672016918) (lf 4094124061) (lf 4094124061)) (lf 6376087583) (lf 3391829)) (node (node (lf 52231030431771) (lf 765700457405693974) (lf 52231030431771) (lf 52231030431771)) (node (lf 8486466157489772093634) (lf 891797395997245466) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 62129722466349) (lf 7379382255796850196496)) (node (node (lf 828759099802173604) (lf 6051198666989325418510) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 61028197556239) (lf 765703203903062054) (lf 61028197556239) (lf 61028197556239)) (lf 13872528070709319761976) (lf 8043537104443686584344))) (node (node (node (lf 918828891648376964) (lf 8043537107742221467678) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 12416622741) (lf 7305658332095684329492) (lf 12416622741) (lf 12416622741)) (node (lf 14564384981) (lf 945864781184254022) (lf 14564384981) (lf 14564384981)) (lf 3260711)) (node (node (lf 963870386017198214) (lf 8043708253324154880046) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 16980091037) (lf 891795196973989910) (lf 16980091037) (lf 16980091037)) (lf 120960776274080) (lf 3342697)) (node (node (lf 270353) (lf 945844442769276954) (lf 270353) (lf 270353)) (node (lf 8560262142083443769540) (lf 6272640672762163413028) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 132507057627309) (lf 6862963493724590800912)) (node (node (lf 1053937981860438154) (lf 693632415322816526) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14027448525) (lf 8707773021182350671910) (lf 14027448525) (lf 14027448525)) (lf 14020102025498824900668) (lf 9297969744653746339864)))) (node (node (node (node (lf 1220741) (lf 7379409283991684235292) (lf 1220741) (lf 1220741)) (node (lf 15906349229) (lf 7748398200965493506062) (lf 15906349229) (lf 15906349229)) (node (lf 64327135158341) (lf 7453376411968333201450) (lf 64327135158341) (lf 64327135158341)) (lf 3416479)) (node (node (lf 7600842271574514024582) (lf 7600896314765679738910) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3825639465) (lf 909808496374530068) (lf 3825639465) (lf 3825639465)) (node (lf 14832853195) (lf 115456506445906) (lf 14832853195) (lf 14832853195)) (lf 3350935)) (node (node (lf 120407060603019) (lf 10805583988) (lf 120407060603019) (lf 120407060603019)) (node (lf 1614019) (lf 6272640667264605274138) (lf 1614019) (lf 1614019)) (lf 1908841) (lf 3449251)) (node (node (lf 1324087980348211239) (lf 1044926383820439590) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8634058124478159274122) (lf 8707745998485074772004) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 132507057856689) (lf 7379400274593406222360))) (node (node (node (lf 2751668229) (lf 9297933718055750565916) (lf 2751668229) (lf 2751668229)) (node (lf 96768768655502) (lf 945833994456023054) (lf 96768768655502) (lf 96768768655502)) (node (lf 8117540287063797563540) (lf 1044928579823796266) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3522833)) (node (node (lf 10182981059645284720644) (lf 9150512888952648220702) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 34638576050203) (lf 7305649325995941199894) (lf 34638576050203) (lf 34638576050203)) (lf 8389369885) (lf 3260743)) (node (node (lf 103914386186389) (lf 738678859507204116) (lf 103914386186389) (lf 103914386186389)) (node (lf 8412670170696942895236) (lf 765696606833295386) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9150634525732254580904) (lf 878304192388087836)) (node (node (lf 1384489) (lf 909835987185123398) (lf 1384489) (lf 1384489)) (node (lf 14027432133) (lf 1044925280886259748) (lf 14027432133) (lf 14027432133)) (lf 66528305913909) (lf 9150296712871999160344))) (node (node (node (lf 13624270987) (lf 8043699236229295472668) (lf 13624270987) (lf 13624270987)) (node (lf 16174686353) (lf 693635713857699860) (lf 16174686353) (lf 16174686353)) (node (lf 118211661586583) (lf 1044942873474957380) (lf 118211661586583) (lf 118211661586583)) (lf 3490077)) (node (node (lf 1252030385236410391) (lf 7896107275837910876200) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8389107765) (lf 7305676347593705472022) (lf 8389107765) (lf 8389107765)) (lf 778321) (lf 3318163)) (node (node (lf 86441664369572614550798358) (lf 945844442500841494) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8486466157489704943750) (lf 909811794506760218) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1639371844329504812) (lf 6862891436130552741904)) (node (node (lf 1044936280432255142) (lf 666610817961197582) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 114912858300559) (lf 8560172046994641551398) (lf 114912858300559) (lf 114912858300559)) (lf 2072811) (lf 6641611576436974796824))) (node (node (node (lf 1171471) (lf 7600833264370896437278) (lf 1171471) (lf 1171471)) (node (lf 103915996881045) (lf 747678909386244116) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711885013) (lf 1062958371093446726) (lf 16711885013) (lf 16711885013)) (lf 3195179)) (node (node (lf 3825410071) (lf 8855401021365870575662) (lf 3825410071) (lf 3825410071)) (node (lf 4228309039) (lf 8707809041183276679190) (lf 4228309039) (lf 4228309039)) (lf 1925351) (lf 3342701)) (node (node (lf 1319057) (lf 88521021751322) (lf 1319057) (lf 1319057)) (node (lf 1044953874766045382) (lf 7748380198661611896868) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 139104127393965) (lf 8043564121643404345360)) (node (node (lf 33538124898341) (lf 7231862345302922264590) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027432137) (lf 8707809049979369701414) (lf 14027432137) (lf 14027432137)) (lf 139104060407996) (lf 7600896311467144855576))))))
set_option maxRecDepth 524288 in
private def p26286 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7bc5c64a878026005c54381ef18252a1e008850f033209f40f78a869a7707f40f38bcd134e2e34145898b8432084c18e4493835a0164006800909660454142814d021e035401c80a502ee01fc0098017002a0044133826309c219dc5be8b8d131607bc33f860d0c66191c04780e1079613542248493174a14741af467785ce09f413a8a931292041c2878165063a065412787a889c3099c13182e703662df44c48a6b04ee0c741268255036906b62598115050a04bc0a680d5007200ec05281770142004c00b8015002201cc03a81fd035a079c33f860d0c66191c04780e101be0a0c270831f06420c8c192867709220f4c623467783662e62270c44909aa0f2c245800f09c219dc24883d30836099c1318d3916fe00d45d34d3985d2084c13e827512960c7233bc6770367099c0d982628cef2df44c5803509262e920d9c2e9042609f413a81b192920c720d6c3a10916043c03f8013002e00540088d27063e0edc00786770366124469681b1035a21ac694c17902c906ce5e68b8d150e06cc30446778916004c00b8015002219dc69484911a6a0f5c2724d35811e0e24699c6330e4e1b1a696c31f14e634d45e74d2989f62f345c68a8704fa098c0d581968cef0c7c245867709220c7c281850f1515349e4d18bc917122a0c13e82631a4b33c4065828b178519de5c686771825348618f83251829347654686bc999732b43634bc38902042a5cfc08f0cea2a3638c86348cef143c281460984fa098a185c3230a9e0e7a142c039029a349409780a1050a088c118808506161824227cd31071a0af4363860d0c8e332c06f444b889e112c2744609802e122c248867700ae182460d4a8b971e34d45324677807a028400880750742136433b86f986961b6635d86d18c1a1b1c1c444d98a9a136233bc0170c12304460a864b8642117420d4609802613922b0c037001d139618f8a8d1a6a30e2229c7330d310ea61928d34861704bc00b801500220ea4039807508a6082c1858bb489b30b340fd445398620edc60d43a980ae0164618430b876e2e82142c03b029a34e4699848b007600e40a68d25025e02840098017002a00441e58285173e0f5c1e98491034219dc30a864b01c211242728009001a015c185807d0752114a185c30b09b23042272c07300ea139410582111785139622984d986420c2c60d445397160874612430b878a30dc69a8a8a850b00ec694828505ca0c2c6998015002605dc0518d25007600e40a68d1d1a76114c1c2856288a712cc00a801302ee028c01d80391a3a34ec09781a1079600e405281770142005c00886770c2a192c070844909b2114c36844e18a960e7a229c009001a015c02c8c1f075314641af42859a6612cc00a801302ee028c692803b0072053468e8d3b050e0a140978d4109ca04ec31486590cba1b6430f86230d461b4c696803b029a34e430284e709c200ec01c814d014a02840098017002a00441d48d270c121be42b08b9f08a63484070445387a6124422943a9870a0ea269cc08f185f18d4308867503412e7e69c807300ea30bc1058211173e0edc5d94d3980ae016469c8b8d04fa2a1a1abc32106ad34ce01d814d1a6600ec01c8d1d1a470a0c6914d339a660472272c6570d4213926a0c601097e0c3c09d86a31a7f1cac32c4d3d861e1c4438986a69a770b8410186890d1a187c31186a30cba13962728d2c985f30bc10e83bb171930be61783b7183134e602b8059171a304c617850f1a6f08740cc4d35886e1062698c11d0caa1854365838c8927114422684930dc313a436d87330dc11b46698807489b313641e9844d09d21b8c30f86d10752158a699ccdd0ca534c61d085629a5f015c10580729a5b0a14143830e9a571c9437c4d259a4a00ec1148cdd0cfe07aa692c03b007205341148d1d050e0a1409780a302ee02840098015002207f41708d250276196432e861f0c461a8c346830f040e1804302807d0742156c694c6f90c12349e33881a09a4b053401c803b0452347414184b3034219cc3068653023a348e15e82669a43192c30a86770341347e34986950c3e1884351865b061e1396272813a9a3b067406f86771a371c1c3254d019a020d2a360c6df0d813466676838c9a2f34440f7460f8c1e000268ac22903dd344e332867099e7014c679461d8c3a1a1a688c6850c33000430bc6190c2d343e1c68d0d99be07ba685c61d0cf5342633d834f1a0f18743614d058e4e18ca681c45f006603e2680c6c10dbe19e2364c7190d911a0634081870c2219a2337c61d0cdd33fe1918023076e0d0267ec18b19f7199433e4cc1800233040c546418e4a190267cc22b03d533de11881a499eb0d8c1a54cf38046003a678c02501a51996392866499df0e2c676c0010d9233ae38c860e99d3014c04c4ce7803a061a672c05319b5338e366838c99c3333c1964cdf8d0a1b3636f86cc99bb183433981a099b700bc007419f8c1a19cc0cf4cd98c1a19cc664ccc904cd335e1e88cd5871a0d3c669ccb90d8d33461c58331199f1b14357c7250d5d333600d833099970a0c1334cc985060692663c02b001d33160c48cc38002330633287250c0d32fe029800e997b0e941984cbb8032062a65cc7270d7532de38c8680996b117c20d4cb3995232c60d28caf8cfe32b6393867299570f441a74ca9845607ba653c22b0349) (q (ReplayFast.packedGroup 6 0xc7412781b1010a1ed40bd814707f213dc69ac47d01a1191e39386469a5b043c06a807f1a5121f6169829b061e21f4138456183a20c7c1b785609a4f1f7c04287f2916f1e6c04287a082cf035403f817d020e34ec2338481090a121c0b38871115e22d440f8603018222442df82a3045a10b425b88b705ee0c7243ec6930e561a8a216c603085a1b5c345c61f0e361752116c255049e21f40d882db04e61a4c34a861f0c421a8c345830f045a080a692c0110195347e4c2831c99e301f4039819907fe0164287850909ca13ac1c04bc38a0e0cfa545c51d0a052a1e29c85dc915715142c2465385ba194a435c221078a299a368c54b07911b2e0be831c8d070ccc21e46778a9a140a329c2f90c93347c13846338a0a140a30ac2ed04aa0c72272c50d0a1e0f22270c17d020d13361998380889f151428142858cbe0c3c31286a8841f250418e420982f205f43d241b3932a0c720d8c8831a821ea2085c285025e053401c80a10022042c02b807300ea0824108820f04160e8400b8015002206b414180df0c8e183436381b303620e2c245854d059a17bc26685fe8367015c19183b7001e2de40d784d883632df44c48cf0835b0b3413341658b5a2a3a085c1ad025e053401c807f021606c4227810f01aa00e401d80a1002a0044272828301be191c30686530cfe1b1c08e82bd04ca06cc15481fd05da07ac4c1816509c20c72272c10f00760284008826704c60af4694811d0caa185434186cb03660b9c15e8013002a07f427081e714ca260c13b831c8363042c0d6812f029a00e40d8844f810a113a0d8c0390142004c00881b10506037c323860d0ca619fc363811d057a0994154827904fa06cc0fe821303d6337a0d8c0a1002600441338263057a09f413a811d0caa185434186cb036206ce03e83a1071506c617382bd03fa084c0f38cde8217005408581b100b22e342728015021606c402c828516fa2e340d6814d052606ca270c24d04aa21aa0d9c267057a047432a86150d0607ba0d8c10b035a04bc0a680390142005c00a801100e601d40fe81b303622e220d9c1fd029a00e400b8015076e2e340d8c1b10c6607aa0d8c67f0d06183430a86470caa037c691811c821706b4142812f029a043c03f8013002e042c0048059036206cc2878a9304fa099413182bd150d06c606a8013002e00441118d351a4a086410981b1178506ce06a80390026005c00881b3033222ac33b82668367004c00a82190426138454381b1857a06c4132410b821e035401e8039007602840098017002201cc03a82190426042c0d9828301be191c3068653023a0af413282a904fa18464a2831c8927120469d41ad892612440d68085022a122c142812f029a043c03f8017002a1b4400686110c92004c00a8a8b045e2ef420c843714dd184603f810f029a04bc142848b022a06b4042849309221b4406a80390142004c00b80150022184414180df0c8e183433f86c71a5a349c0f6838903fa0e8403e4d2d802234b403e83a1071134b6287800d002600440fe80690432084c1a0833d08fa07b4696828b1a76337c690c27d0195337e4a1831c8c2301fc087814d025e0a142458115035a021424984910da20034004822301aa00e401d80a10026005c00a801104c6184413e807d0742337c6938d2d1a8a06d266fc22f07121b1c306864701c2112420d8aa48da303540508013002e0054008807300ea07f41d086d10e86349c6908a8a8e870e2466f81ec8da302840088075074201cc06a80390076004c308828301be1b44323461184ce098c694818d0e8634e2249c1ad04460454142812f029a03540098017002a0044249800900b22f0c69286109a870a4c0de4d259a6a22ac2878a9313662f6c13e8d24915706640ca82a904f209f453c8949115534d6133826305ce09f413a8a79129222ac0da4bc38072004c00a81fd09c20a0c06f86470c1a19fc5e181fd0432084c0f68bcd134e33c6145831c892706b409780a1002e00540088075092618ca5e1c1ed171918ce3198649971208bc5d04633876e18465c684e5845e2ed2249c12f0142004403981fd00ea0454142814d021e035401e8039007601fc0098017002a0864109810b0506037c323860d0cfe06cc0f68d2683670c7c1db800f036606c6154827d036106ce28783b7032e124c0d582ab019633c44cd8bc28217098c0d98d2904fa063413a83b710e21e944a2810a89270edc2878a791292065c0e7831c835b124c248811509160a14097814d01aa00e40098017002a00440d6828301be191c324860d0c2219fc31a808f07ae07bc2728d26835b124c24881ad001a04542458285025e053408780d50072028403f8013002e0054008826704c634a4319807d0742351c6a181ef1a6a19fc1eb860d0c8e0384224841b1779351e1318013002e09f46a38a950832106c23b84c7088d351e131827504fa099c17380110a1e06546a281ef0cfe183432380e10892106c53d894b11553516131827504fa099c1738d2d128622ae0e6831c8c670034245803d007200ec0098017002a00440fe80691a7222ac1c2808f0c66183433f81e71a872a2c69348ab90e61ecc45582b11a8305f4085c485021534e613a8d39031a106420d87a508ee34ee0be810a892706b402c8115050a05342498a878072005414180df0c8e183433f8d3b150e) (ReplayFast.packedGroup 6 0xa1416b82e10f961f0c0f8823c85ff0fe418b86030c0a1f6c3ec829b8a6616a2143c2b3055a098a0d4c509032d056e09a829908de01c401c80a30026005c00a801105620aac15b82b902b606a414382b705560ac418c8177014201fc02a869300ea0bfc69781f114ce04a4308833501061ba414d42ff862e0c4411c81cf10d50a1e0bb87e1050e020417f87970f5609c43df42878f521e6c3ef87ef04e70564138c2dd0c060a120d4c2b705560ac418b829902ee028403f8a4f039e34bc5288a53047208a43f0879b0fbe0a1c16e864882b704d415b82b11a4904d6237807101aa00f401c803b014a05dc00981a9026a1f3443888351a76056c2338481090e237447184b90c061a2209ac1a908de01c406a80390076028c0528177014201fc0098017002a00446a087a50102020c3e287d1026a004400a8017002609cc0088693049a015403a8271024909ce49e8a4f14aa143c0cb819504070934176831c826b03546a0813500aa080c066413581aa35043cc80cb04e61f2c16b81350cb2197430f86230dc61a3406a8d410f32032c13987cb05ae0fe4066820300b2112c3e1807d040e0ccc26385510791112e02c83f9049a15841768069063a10dc3e783e712ee247425e835108961f52139c2e7019a09f44b48b0f063a0ccc126807c840711f41fc835500ea0ccc1bc41a988de00f401c80a100fe1b5c10181a90f6202043f1873b0022093c02a8693001e09cc09241b183621a1a0d4c5310352080c0508013002a004438e82550d251c7638e86928dd30c7c1fc86a30dd213dc1c7847d06811c760c682ed0d2914c60d482030dae028400b801500221c74066452d8a5a14c4281471d80aa1a4c03a8255031a0bb41998d1e85371e843f987ff05361fea308c7970f5a1ebc14d87aa84e30e840fe8013002e005400882bd05d21a546978cdf0e860c744a283b7129106c60428083036106a600886d7040611bc03880d50072028403f8013002e00541388055049e032c092807305d21a540d4861084e3015413846a38982130c1a0427184e2049a34ac93f063909c603f80a100ea09c4310c3ff06aa0e3c1f3427182ee22dc69382dd026a196c310869504e20a8c406871c8d0f1ed404087e68ce71a8c1874561961e25bc43641a9863e158400781a903bd09fe2cb858e84331a1c683834a84071b5c2378071007a00e4051817700fe004c00b8015002209fc3d8879f01021f8c1278219040621e43ee4203849e0b8409a865d0c461a3410181e304790866065893d149e2954287831d0432066213fc6d708de01c401e8039007602840098017002a004443a887d079609fc49e8a4f0c2a34bc039807d14a601641d08a5907121b1c306867304f20c740e68a5104520682374c3f90dd213da3f0c7ad01021f8243ec0a110ea035413f893d149e34bc529887d04f20c7243ec24f039a294411481b101061f9a13fc0cd014221e403e847d07fe0ccc587838112de09fc0ea831c90f306344b4861490eb032c49e8a4f19e20954436c21906391b5e06a8d3b090205f4083846f00e200f40508017002a004443686d701a521b669d8485090205f408380a100fe21d4069886d10e521d669d848109e205f408380d30c2a01cc02c83e890e721cc0428083110521ce456808111d921b630a824f00e6003469d8485090205f408386cb04fe07845e18b0e90d3075c0f0851703791a6618f833e8c53195c3148699058520362418a868e3b203404287ee8dd30db41f34653871e01d21aac32106aa003a14dc29b0ca51b5e30a869380aa01ca347c6270dd911be03f846e8d17188438e4689826e189627486590e561b8a237c17901aa05b2085c4ad02150a16142813488171cac34441458956131426587bb0f6e042e269840a80e300ec01c803d029a042c0a2807f01aa043c69480710f4a11a615882ab04c50b6e17c887c84e707c40d4823880e30c6414c80d50026005c00a82b3056e0aec409887110da21e42428109018621d42df846f04e60b6c434807110e612d421642738c0609cc345869288571a3c3d9440b88d2102c274842b0dc61cac36b45c18c4a1ba42744145829a00e400a8017002605dc05280a3007600f4087810b02ce34b43cb817b0f621e9439a8011028a0bbc53881490996133c26885c10f661f043d382e31a8929c60a68039002a005c0098177014a028c01d803d021e042c0b38d2d0f2e0514177817b0f621e9439a80d500fe004406487b70b821e9c18e825d049e1ef40d880850f6a29c434781d30f651a3e25a85570d1d074e1fc8067001e0d5469c81d306f60edc1f34d3986aa00da538c039007a00ec3d287970022005400b87350f6203242e087a705aa0b8c3d785e30f8117061778255031a01c468f81e105a314c41a04145802a005c0098177014a028c01d8039007a043c0a6810b02ce34b43d887a50f2e00443d581451a720b4417982f70f4e1f046a284b70f66133c6a387b70b8229c40cc850f152d351e19984469a7305ec0a4831d099e134412a87b30f821e9c16f8d44828b053401c8015002e004c0bb80a3007600f4087810b02ce34b43cb81451a7112de233848308fa1efc3db82a30b7e12dc2164d4589761564347c207075a1a3c36ac6eb0da934e60bb80a3007205340858015002e004c01d803d021e059c696879702f61ec43d280d50022))) (q (q (ReplayFast.packedGroup 6 0x17431e479b8a9208440fc4799850a0d32309c61300011e2611b802d03790a6614c834a8eff0074197474b83460a0c131473b8506112435a4739973e069231bc6df0c6d0d5600e83548e6f071c0d14735803a0cc2394c8f90aaa23f238fc34f0e3b32e433f47058e321c1238dccad0d61185e00086170cf11c4622886ea8e071124375c34f0d77000435d87270c151b5e36385930d971c9c38146b59a120692352c50109f2008c19e46978d2e1dc4043877e8d2f020c04288888d13147411d468790e61e2233dc14d0c6b023c0008ceb0c6919862c783890d9a1c221bec40704be02b21bdc37b09e20df232fc3ff098613da32cc2e50bf51946285833c8c9f142c1a0464d805602520d4c025035119260bb84bd027518fe0b982e10275047e08f81a28c7b08dc0fd463b8522098a315c01f0a81189e00f862580ae003a311c059001d18861db861f80b201d230ac7150c231bac31e460d84960fd405340c5818a003a2dfc6eb0cbd162e1908cb48b0f34f42cd457980b6336a138c2e5097e17e413885d48827104c21f45618a12150e2898502867f143c19f446b82ea12fc059846a8a83015400745318e3e193a25bc01f001d12d6352830e89571ccc34b446f8dd6194219ac05f066911ae172813a872b0c7c1e2839488cf188c31d444b8e661982216c60d0d760d2a215c31f072b142c1afc02706810d5619881b1836206221a8c6270c7d0cd6016800e86230cb40d8818685ff1964395864c85c7188c38842db8b1613ec2c342d18a8613e42a0429b869a0a6619782858d5e1ae2139c24b07ea166a138c71b04a71cac394424d803a0cc435b866f0315074e68981a2836319b40d5c6df0d69059e034800e828b0a04131413f859e099a09ac2cf02490486392862a823f19ec683834c8217117c038410780b6003a060c26f1975029629a85dc8147028c16c82d5107d028e41c82e310b501c6190835e80cf189409d403b807a00e401d80a502ee01fc0098017002211bc03880a305320a1c23487a50f9a020c3e882ff02421f4c0a2846708f2120c3ea87db01ba042c3e487d705521f1c2df842d096a019c3e740a380e211bc01e8039007602940bb80a100fe004c00b8011014603043d287cd0102020c3e287d1020e0bbc39b817b01aa04d409087d3028a13ac23c87d501ba042c3e487d7063a093409f811f001e06bc69c413f827e0e541c7807682430fe40bd84cb08fa13da083c7c70f9a0fe409a81070fa60514233847909061f543ed810b054616fc3eb842d096a04843e7415b8af2140a0a2c7d307f21cdc13881450fae042c3ea41078f9a11f408341358c0604d43ed414587f205ec1a884f706fe0de42678507068104d61fc86050fb2094c14d410782b61f32061c05500ed03060bd80d502ee01fc0838d3b1a820304061846709e2121c23d887111a2237447188df010616fc30182a30216236c21688e1096a2364090c38f07d1028e038846f007a00e401d80a3014a004c00b8015026a04843d880810fc6051413941218022005400b8013014a028c01d8039007a11bc038813502f603540b382ef0242074c2758479090611f40d5824f063906ae04080d502ee01fc0d887390fd61fbc3f480dd0c061f8408581ab0fd9074e0a281d2845b015409641d3810203540bb807f03621ce411687eb01ba1f8414287e907f209c43f6810b0c062a1c3f741218242051612782ef05a104860bb80a100fe06c40a284eb08f2120c23e87b90f7e1edc301810b02421eea0d5c1ab023e0e5409f41218f6e1cd4177817b063a185412e87a70f7a074c090811f0f5e188416a842a83a704fc02c81d300ed0a16177817b099603240a4805503570d5400781ab006d051639a822d028909c60bd828482cf004400a801700260294051803b007200f42378071026a059c1388273849e09cc13242d182f60c72142c4c509ed09c604080d502ee01fc0d887df04e2119c23c848308fa1fac3f787e90c060a8c2df810b085a1fb425a87e500cf019c310427187f2020439c8177150e1fbc301822d0fd60b4426284cb0fda042c3f441678022005400b8013014a028c01d8039007a11bc038813500fe1eac0b3824f050a1eb4138880d0f7d09c6038817b08de00e40518177002600543018270850b093c0d3823e84e30b6c13887ae82cf1eac0bd80d502ee01fc0d8828502ce119c2758479090611f425b87b90f7e1edc3e08603054616fc08582f7085a1eec0a484b5023e18843d941458f722a1c3df8603028a0fe4168c17b09ed0a1669a81678e6a08b40b3427382f609c6175831c845b0fe40bd835109ee0dfc1bc84cb099e0b420b3c7ab02f620343df82a307f21ee4235815b0f6e16fc21684ab09ed056e1fc817b099613da09ac17b01aa05dc0838d3b1a820304061846709d6121c23d81350102056c127826505d61b2a0adc17710e623bc478874b11ce23d42df82a30c0610b408584b511e623ac1c7813d027f105c254413581aa34ec243817b020e030c0608d41025e22bc0b38891116a16fc09f82a30c0608b4365407188de01c401e80390076028c0bb8013026a0a640ad82730f9a21c441a82b305760564468827111c509ce14c82b1056e0ae43f887b10f3e09cc404415b826a0c5c14c846f00e200e401d80a302ee01fc009815b050e1e943cc808102b2020c3e287d105fe) (ReplayFast.packedGroup 6 0x379e250839c9bcb0e941c44de385e605222e3c05f0a960e72157c2af0bba171c3194a8788c2105a15cc2b9150d378625f82530bf50a8e15185bd0ba9356e1da8d5a9bbf11e424280f69bbb007c06542ff85fe040a469c4870bb920c63e388d3016a20c26edc4a10831376626184c70831375e03d807504ae02b26eac0d3019a0acc69d47cb9a0a191c04787cb01c918ce2a286329ba71ffc1974dd188920d226e7c3a11b9b0f2c1cd4dcb9b66232a6e4c11310b5371e3328186910300740d8c1b1065d217e42f88b90222242243dc8151102045443d4dc58106020445a483d8aa620f26e1c4bf0275370601d861a9b7f04e430684670cb936f601481949b7700543404db986c20d2a6dbc7d11b6b00546614db3922604444334db184021f226d7c14900f136b6220833a9b0300646c04dab805e05c26d4c01d0659369e34586a89b4b107c1974da380aa04f403d4da1803e04f40694d9f8386047a6cec637011d366e0c882649b3301641ce4d9791b2023a6cac06503f1364e010801f0501364603281fa9b1f01641db839a9b1b088403946f987a61be2479c3a111e524562cb83d1122915662ac81ea9b1700d41ae4d89804e0cf26c3c18d0441343668683889b0b07140d04d83852203c26bcc3c51af1360613781888623005c1884d7f87d20d6a6becd0b0ded35ee141826904c522d645a83889af3008c3284d77829a023a6bac3e31ac935ce0e281a29ae308c40d04d6f8a1a113a6b6c617034535ae31886c29ad31c740f54d67805a05c26b2c54700b20eec1cd4d6386c60cb46b0c2850695357e28685029abb0a041324d5b8a8e0e6a6acc0290679355e01a81bc9aab11f423b83569aa724b427b4d518d760d2a6a7c3610a7932ce1328263057a0a0c6594d4d87a20e226a5c3d10dd525864b0831c9a931c143648cb707ae08bc2ab81ea9a8f0e941988d458716107424584189a8309f41324d3d889234e620e84169a6b129420d47ef83fa1fba2a0c3250a81046e3098655023534be4bb831c9a5b34440f54d27883e2a02692c2790fc1347e00086af1979341e12c85a68dc31b8424a4cf38506068a2fac5f509621a3a678c6c907151f7e0fe87de99d70ac40ef47d580361ffc3ea4ce1804232fa666c01b085232f245ac8b50d9d155e1c485570b1d32ee27c835a90d318743854371806a00bc50841b590d206d2085c45f02160d741fc835d08360dc447c4a678c1e23b4364872480fb005c0098a6680f301f40028078996b0bc42ff4cb1822e023a5e1c50706de0cf25cfc41d14e31ffc1984435886a1062392c3610e49293e2458449083525261b0833c91f3126c27b48f5803229d2479c023067923c633287d091df02a403948ed8ffe0cb2475c0130c25238e16786f091c3165c2934143824e05ec0a184f691b318dc34248b799c20e2245ac61d03d522be1b5835a8fa3070c3e848ad845e07aa441c3f706790d1e1e8834690fb005430c487989160e3243ac229034921b665881ea90d7141c011879b10730cf423b84c709ed203667d81ea90130c7c28385028fff1abc00047fb845207aa3f9c36706991fb6014850f03fa1fb43f7c1bf03291fb61d08557067a0d8429347eb8d0a07aa3f4c0fd00261f960718d1b0c251f8e009861a8fc30b2413247138a1e1c4a3efc2bd03d91f761e183408fb7004c30c47d984021f4a3ebc01715791c96392835a8fab0e942108ccc8fa7072c3e8c015030d1f3e141813e8f9711241e580708f93183c0008cb70cca1f160f6818b0f870af436f42f585ea17fa340c1bd0376088c0df868103d51f0614882668f7f07ac399c1bf044606e2395c50f06811c9e287802906811bbe01983210ddd1c961e583888e330b3c132471380520662383c36107420cf237dc60b19720d32378c055027a04aa356c3210d591bbe01085408dbf09a413246ad8066150234fc3d3069d196617186e280cf05cc03342718c0209c22fbc6010cb1176630185d88baf180c2eb413982e604e209bc173026d04ee0b9813a8bab180c2ea459b8c0217da053c177014d05d6302859a820705d408145f98c0217e22fdc6010bf5166630285988d3b1ab434e46918d5a1a4230dc69f0c35191634f86448c631a7c318462f8dbe18ba369c7130da51a36389868c8d371cac34d46db8e661b6a32ac7070ca9190e38386428ddb1c6437d46e78e4e1bc2316c7270c591b9639286ee89d31bb427446e38dce13a2354c6e509d11a9e37184e8861f1aa418746078d4e0c3a000c6070001186e30d80008c17182c0004171863e33ca0aec17102b9057e0b8815e82c305c40b046218046188219fc029067d194618f86508c9f0c7c327460d82ee1832139c60504e50d7e18f835e821700cc08546a3863e1a8a3dec0211a5d1e6e18f8bc2815b05fc056414982f6052219ec31f06790e6e191839a82db05e40b6416982f205a219dc31f06750d0618f8340882f0c9420b4415864a105219cc31f06710d76190835c86b30c841ac435b86420d6a20cc3250831106e192841a872f0c8c1cb439f86460e7a086c17d021904260be810887330c8c1cc439d86460e720b5c17902d51aae02b879a86fb05fc1be430b80ca0c2a347c30f09d21a3c35546a1861e0b0c22986a08f731a8418747b3861e1ab435547ad846208bc5e547ab87b219ea3d4c14d11091e8665c86668c7b)) (q (ReplayFast.packedGroup 6 0x8840f182c08b3713d418d85370b5514d60bc86050c06231c29a88c88977152c281428982f60c5427782890bfe219a144c17902f620a417e817f0ece392c27a82d90512219425d851f0b36091c125883b1a0e218a2cdc475054e18040b787b30e4616bc2ec44bb854e11d4300817b02fe1d9c0b784f5063616ac431824b0f661c8c2eb873102f60c6c27a85ab10c617c40bc84ef0a4221742f9859b0bf616ec25d886110be0ccc36885ee8be71cc439185f30b5e17e22f9c4750be638ba255c2670b9e106a144c2d90c0205e40bd882905fa05fc3b38e4b02de13d418d85c51096035c14e85a710c6092c3dc84ab0511394e0bf81790eda092c452485982f205ec453811310b137260bc817b1b9139460bc817b02fa1e7408987ae9c9f219408888c89c9b044425f88ca9c9705e40bd817d0f7604443d14da78c060a9c23a8da70bad14d627a831b0a6a16aa6e4cdc911511b661498266868f0f4434c834106c20e8436c83469b1b0c6c18a817b02fe3632262c4c5029139262628de2858f0b1c1324e47858a099270ece0f1c39391615980c709020432721c23703713906117858e9c7f00741d64e118a9e384215ac2b50bb938f6240843c9c730ed41ce4d3387ae08c46994e0f86ba0fe40384cfd99fa07b26cbcd9703dd37e61ce83f7073d37d61b481cb0fa6149c373c6e70ccd37ae00b8e0e9b730f5c68c47dd80461f726c1c2651aa70aa41334d1387ee376420d8deb0831252e217879a9237190c33548e78a26202246ec17f02f60c5427a84ef06360f2446ac07911220882468c23b012922460bf817b004201d2438c4a712dd20d627784f509e6354c1c08369016d202e0bf81790636026c04b802d0475201e0bc817d0062360a401c361037e14fa3fec7cd01b221c23f8c6c11b711e7e0bf81790f1f00bc1f180968f1706fc0d0896a8ec326146fa89968eaf344c0c3465383860c4225ac36512e111c600f807488270d9405b430788ba105a17fc1c312a50a961b289a4839305fc0bc817b012a026c001865282b300b404a413789e613d42778d53084224ca07fc3190636078205bc4f302fe05ec277817d0046007c05b87610eae03fc05a8e3881ff05fc05b817d0eae05ec3b0801f0042008c001800500220c6418a831b1236251434a813702b2104c07f878b097211c417f817f02fa1d5c0bd876102de1e7c44882a503920b74081853109690bfe182830705fe04ea0acc17f02f21dbc0bd8761024e1e3c089893c81ff000c18c801f062a0c6c01086950022001405b8023128a1fc40e1820f037e072c4a685170372088c0e4817f02f21dbc0be875701fe04dc48d817b0ec205bc209878b0972183c4488cb705ba060c09d85bf061e056417e892103ce37e44a1413782fe05e43b7817d0eae03cc3c680d9127502de00f80b7026e010c18a831900420c6c34a8023128a00443cf47f1862a0c6418d86950f3f05fc0bd800111da19941d08835030d04de09b817d02f21ec40bd879f022604443fe817d0bd6201a09bc17902f6001400f80b7127a049c252800502f605e400f80b7127a0494093817d0f3e008c4a284f309de252c21f88030972107c09b85bf0e5e179440582e50bf102de05b80230042007c0be817b0f3e13cc27787f10172111c40147f186320c540be82810fe12246000866502fe05ec476818b10870e8441ac1fd00f102de00f80210046000c0bc817d016e03f4021895901e603c41418dff089203f44ac84f3063205ec277831b132e075c08f8835136202d422f843f11b9051618c8315028902de008800500060084421817f02f6186c00088ed0d6e19941d0832f00f202dc0fe818a90870c640bf817902f60c6c0be80fd0086254c0788891103e20d40eb81a7012a38f4421489182fa05e407e895301e2010c18c817f063602cc46a88d11122075c0d3809511ce38f6040892691ab05f40bc80f1063205ec18d8dff04c2075c09288d510e204444b44e3b8a3606ea0d8c0b5016606c2209c4f309de104a71cc4470f1534de316860a85630ac415481ba8353008469b409d84fa06a204dc09b0012027271bc2631c6b0b9c1334e3387a61baa67ac3d919e90266005800d04b6093c04c4e318556093c0d381de9c5f0a9c2ea46a5876e1a92716c47d08ee0d7210dc21b042a0c72715c1ab0de938a602f83e30735389e28b853c9c4b146c281404f8242013a322c6450d6d388e1fe83ea87f70fec2d14e2180420eec10e80769b3b36743844e1f80ae082c0fc4e1d87020d72241c5090a2619da19fc48308fe0cfa395c0290a1e1cac1ce8d5908fa13041fc84f69c37153c708830b06b611e40384e19844607da70bc3690659100e20185a89c2b118c07b4e1383a2145c0ca800303753846032839a8c6318c435b4e0f86ca0cb2025c0810095355e28e8d569c1b03f4028465f8942106a23cc4790cbd382e1eb838c9c13147401a81b903f6381e0fb82ab05d103be077816c9c0b0f5c699c38d1a66023a6cac54f1b290ba612a82e90639380e214832e9c0300b46fc4dff82f205f46c14dfd82f205ec16581249bf705fc0bc8df89a4300940bd817d1a4137e611b80949bef10841984df58386068447886708f4b05e40be8cb9195a0d3c0d180db01ba1e926f9c027019937c60bd817d019937be36086f49bdb100c2d14deb88ee13da6f4c5eb04cd) (ReplayFast.packedGroup 6 0x9c44bd82a112e63714492805312da3714492817f02f205741c586c70d9e32e4656861d03d6088c12980950c9a00bc016895112e225ac1a5834f008e03740d1415d92da0d446e2891d09ae158c2af84b102b90d4637e86ff0d9a18741c4825303d505760b7817b02fa0fd4306863908ce112c371815d02c2040418282fd1b7e1e72150c2a102f205ec094815712f60a244b6827102fe14cc034862112de005c29a84d70a720e0c03f879f12e237ac35986ed0ac6157c229860d06a21b7229ac15702f205ec094897b02fe0a24299862112de0a84034896d04e213cc27a8535124a1e7c4b884b506f237ac42e86b30dda158c2af84bf1b7e0b5c4834535802e14d2299c17902f604a40ab828912da09c40bf817902f6188402c8073002214cc3c78539924a14d60408d2c8a6725bc27984f5096a12361bc80b688a712c424b42a182ae05e40bd812905120a8413842df99da0e22150c96d02fe05ec18a831b00f20884448805300b224946e28972851313bc18a85ff0a6909c627783150bfe0a2416f82d7054205e40bd812902ae25ec0bf84f512fa17bc2a5854d12e625b4229848d0aa6123c492805310160f2c1f282711169123e1eb822f116912360bf817909ea232c3b984b31b7e01fc1eb83e91181114e16b817f02f20c6c2aa81e511961dcc44684b31b7e01fc11e42df851205e445184b302fe1db4150817b0252055c4bd897d08e6152c2a685df12e625b445482e50aa615543a183d71b7d094e111817f02f20f2c12942a182f205ec094815712f60a8416f822312fa114c2f885910bde1c24385854b0a9a1b3430e897312da15641c442df8542055c0bc817b025205fc27a831b0b4e22f422985f10bde152c1f283e9005e0b7a229c97b12fa05fc0bd858d0e0234ac2ad88430ab90b7e029809485430a8422982de84a7026c12942df89de0c540bc85ff11990a861e5815702f205ec09485f112fa17bc2a5854d12e60f5c492805310150a260bc817b09ea0c6c14485a710550a260bc817b0252055c4bd897d0b7620bc2a98555104220542f7854b0a9a25cc4b6806905120f2c1eb880b12490a260bf817902f613d441188b507ca0fa4138c223005e0252129c0851249055e0bd815704e2045c0bc81150542206427783150bfe20bc16c84b1051205fc3ad845310560fd4302817d0f2e05bc18d82df0bde1a9c2a682530bf6155443d8221031a0a8e0218812854309c40bc8157022e04540bd84ef062a17fc41782d909620a240bf875b08a620ac1fa824b0c0a05f43cb816f05420b7c354868f0d160be4151881b0b8a20b216fc17b02f205f43cb846d08ea209c2e1882c8513055c138811702f605e408a831509de134c247848d09aa209c299882284e305fc0bc84f5063609c43b6828907ea169c452428982ae394416f885908ea0a9c144817902f609c440e84b302de0c5427785390b821c842ea85ff0b5e372229cc15702f209c4269848f091a13544508539113d11ce18a84ef08e514e618a84ef0a6714cc27a83e508ba271a299c54b08e717fc2f742df851205e413881570a6611cc16f84d30b862282144c17904e20c542778601051111ce0bc827102ae3944279831908e622742ee817902fe1db429c804310dd14ce0bc817f0eda13d418d83f507e6229444e85330b550b7e0ab817902f609c440e84b302fe1db4728816f09ea0c6c2e086a70e5e34fc16f88a50b5614cc237c04511390b7e0ab817902f609c440e84b31ca20c5427785ff1b9217dc2aa887b05be11ac44742df82f205ec40e82e502fe1db418c83151b8602bc0218281031a21ba144c5ff115109c60bd8157022613d418d82710b4e215a138c27102ae044c0bd831509de11bc42c828902ae394423a82a702fe05ec089875f07ea092c302827109ae05bc18a84ef0636369c3478523106617fc6e485ef01460b7c2a68d87108d11be0bf817b02261d7c1fa824b0c0a135c728817902de0c54277817d0b8a170c42480f510a6035c14e896308da17fc4b385f51b910a2625885ff10b509c60bf817b02ae044c3af8e5106060c044208849008620cc2dd81a70b35055e13884f50636055c2d3890e82af05f4138880105122444368817b10aa05fc3c38179114605bc18a84ef02a617620aac15507ea092c347830f02661844237860d029a040a0aac24b02a9054e12582a705ca054c0aac15702aa0c3c308860c82a70b9425f83f5049611d4153868f09d2054c1a8860c8da309c40bc88a302f60c5427786010bb10a26138817d100205fc3c382890bf3010c46b428984e20a222f9c17911460c042e289028bb317fc6d9428982fa20040bf878709e6011415c890684e305e47258289022209c42368475118a170c46442c182f20be42e2889a84e305e4144811102fe1dc47258271008621da138c179051204447258271053a0a9c44d85c5119109c6144811102f20b0417c889b0b76232c0bc85c5119216bc138459b8636166a2ddc31509de17fa2cdc23b0a6b15342f7445389ea0c6c2d342c1851204440bf81790ee213d418d82c10496169c46342c1851204440bf81790ee2392c279804511660b0415c88c885830a2408881791c9605fc3b8816f0a6a0b5c02288b30b36231c3dc84530f661cc418a84ef0bfe0a2416b811102f205ec18a831b1c9a232c2fb85f90b7a155444a887b031a)))) (q (q (ReplayFast.packedGroup 6 0x1dc412582fd020205ec123887b0ae2159c12288890e8e1aac0ac8502820705e40af80670222392c081846d08ea23142e18288820705e40af80670222392c081829d054e226c2e28288820705fc0bc815f00ce04443b882d71c9604042a884f302de05ec27a86070f6619cc34686d305c61cc469f8045116604ec0218103029e1a3c72684bd0972217c461857306660bf41c0851f0709053e0af8067022205e445982d70202154426e814f0b320bf40a885fb058505460bc815f00ce044416b8e4b020215440bd85750ae621ec45c82070c7e0eb471f81b0829f137403f817902be019c08887470202154427a83db11760fa41f583830a8e0d4c2f7815b075622e2081c16f00ce0b5c339813b02fe05e40af811102061dc209dc17f02f2057c03381110ee20b5c080855102f60fc41fa885f05fa15cc6f082c28207181c23380a680cf05f44008067051211d4301810305ba05fc3c3817911461d440af810102de04ec487815506060c0447482710a8a010c02288d7120e14b4718413b8ea2040427a831b0b520296289863280cf040c03382dd02fe1e1c0be880102021544279831902de17cc48f85dd0a3e0e1448780a50bf1040e0be8801054e0a2414e82710ea2040427982ae80cf05f44008751020213cc033829d054e09c4157828880cf0404277854502fa20043a884f300ce02bc05a890d088e1104285826708361744281406782fe1e1c03388e5048e0b740be880102de040c27384e308ea18fc14485bf0be60c3a081c1010a8a05fc3c3817d10021d440af84f302f205ec27a8045120e040c25e84b910be2434021833311ae14b41c0410382fe1e1c0be880100ce23940228907048e0b740bc88a302be13cc0b7863f0cb616fc021853111ae040c15c814f0512180c187408382f601e2033c2dd02fe1e1c0be880102f2228c0af810109e60c6418a82e50586180425f8083061a092412588d7121e02942bb8289121216f423a83f11202063414080af0276019c32d81510a62040a041c2e5058612fc0bf878702f2228c080855109ea054c487857712120fc41d184670da6029c1d5807f01060b821d1c17f0f0e040417282c302a6243c2bb890905ba05f44008319062a1974324846b015e240410e828082a7180416e817f0f0e05f440081791146057c080855109e60c640b78153051217742f9851f04e61c5c3d9829d0b8a09c2172c2dd02fa200408085750afe243c48484bd05ca197409d80af016a243427784f309561102172c17f0f0e0fd412581010aa213d423386d305c618341d5859900fe0f5c170c38307d2242a16ec2e105ba0b9448988e5020215ac480817f0f0e05f4400875106320c6c021804511ae241c0c6852d03c10e1612583f50b0d0d461fa865904e50bf60bc817b10c60444463428982be0a2448842c382be05e40bd8dca854308340fa428982f205ec727427182be05e40bd8903112e044c424415b8a8a056a129c2230135057e0bc817b025225fc18c8315063616b42558d2e810305fc0bc88bb0f26020447b415d863608f20acc4f5063616a428b823a82af092c2cc41398a8e01641dd839c820313d40bd817f020207f40bc812902ae25ec144896d040225a4010807300b2014c09c83e902f604040fe817f02f204a40ab897b051225b41008969004201cc02c897300f20e841c486c71a0a014c492815d0f060794046413982f205ec0948157020207f40bf897b051225b41008969004201cc029892500b225cc1eb897c82030574144827102f205ec094815712f624740bf816f062a0c6c0be8351044205641d0889100b225cc1d183a704a61d9c3ac878705ae0bf415081390f26195c69f84db08961a9c080815e84a7055c0bc817b02520a2418a831b06a208840ac83a1112201644b9838512f60e9c0ae827102fe0a843b282530f050a86144831506360d4411081590742224402c805309ea0fa2129c2fd08a505660ae817b02fe05643c0879109ca1d8a0b0c4f509de0c8c18f83c882b305642a5847282b305841a88069051205e40bd812902ae25b44b9838b0d9e18740f5897d044605fc0bc848f045624940ac896a82c30d441448315063608840ae817902f604a40ab896d04e205840bf817b0ebe25ec0f6867d1a56094c172856284a705fc0bd875f096605f43aa84d709e613bc09c86570db612542048d21127a02d4220878482c309c426b815d02ae058412984b305ae04e424b86db0cad094e17e84d70586094c0bf817b062a13bc150416182ba13941618160854312c415042c382fe05ec18a84ef05b20a862ff876882c309c426b827105fa055c0b086630d360b0a0b0c15702f205ec094828912da09c4150816089cb09c417e81570966114e16b862902710d460ae815702f205ec094828912da09c40bf80790eee1de43ae83a105fa135c25982d70272195c22586db02c2125c150c48f12f9094e24b86dd0d3a0b0a0aec15702f205ec094828904e20574129897300b20e840bf817b062a0c6c46a4253874225ec4b6817f02f60c5418d83a512de01e401181fd044201d40298925010207ac3428d210fb624f20aec17902f604a40ab897b051225b4138817f09ea13bc0ae81fd040225a4010807900e600240298059124a25cc2728081010606541c486c70d9e32b43c58dc11bfe25420aec15702f205ec094828912da) (q (ReplayFast.packedGroup 6 0x1da1a9c41706a6106a1bac1090fe9032e0be817b01950d4e260844686a30a0c0db421f843e085c18e433f89220e2a199c52f0ba50c3e1498262861b08ac6c243098456287a182c2cd0d550c0e26084c707390bf61b1834c85f303ec02842e5859a0992171c1fd1c310b8625082471a260e7a16ec4c109ed0b6643c841a85af124467742d585960992169c46300660d72161c44509d6110a160c71b065d0afe1b281c311010aee1dc84f6857311e41cf42af8196124c06942a7845632ca0bbc1770709042e28a810a828701540a142a3804620d2150ce091aad092e395839a82a30fdc0a840a78496029a0e4c05903910a762a482a0851300b472141dd8a8e38e20edc1dd062e076a139c375129509c600f8da28493016471042478a96379a122c5091c25081e02e8dfa840b017470041038a1a040a0ecc05f0f3d06a628681a8836314746c541a780c237f20bac2bb11a505be18f833e82bf153c6c8415b8a1e35620acc01706d20cba0abc195000a07e20aac3211515054e1b18da882a313b427883f91b59053e1ec82310d69029e1fa80a70c2a055a09dc23119ee164c089c7050ce9044614a82628207008410e8194820328cc52083d1147103fe27f84f9075e0cf41fc839a8147146c2e940678202019c2a285ee80cf05e40bd815f00ce028c08b8115020203fc26988270b9605fc39e854502b6140c2bd807881ff05e40bd815f0222019c051811502fa045c3cb847502fe1d6c30181010aa205bc081830505f2206c08980ff105e17ec39785c107e20fd4410882b0aca17ba07fc1010222180c0af80670146045408b817902fa05ec3cb847502060c1417c881b05f6205c089813b0d220afc184817f0eb61cf42a8816f063603fc37182e3040a21ec2ba857b1056053c0aa8812822705e40bd873d096212bc41788210b9a056a081c17902f6057c0888067014604540be81170f2e0a9c23a817f0eb61cf430181010aa213cc0b784f50206044c43d82d5027612c425784ad105e2084412857310560e1428f8521103e0ccc0ad851906ed04ee398855102f205bc0bd84e90bf603fc417411382f605fc0bc875b02de044c27483f107ea20842bb882a822705e40bd813a820704440af8067014604540bc817d02f6045c3cb82a702fe1d6c301810102de044c43d8103027712c4257882f0afe2082081c15f02f605e403380a3022e05bc0888603022a05fc3ad817d0f2e0a9c089887b08ea1cf4080855106320c6c081882f01fe1b8c171856b0aea15ec415824b06a2053c347851f10260b4c40c818d0a06146c0ec411385aa091c3d941038222057c03380a3022a05e40be817b022e1e5c153847502fe1d6c30181010aa205bc16c85fb0f661cbc12582470b8220ac43d83f10aee208207fc17b02fe05e43ad83f107ea20842b9882a814705fc0bd806702be03fc089875f1ca2040405184b1095e12b46e4884f10a215a4021883302f6213c39f817f0ebe0114081852d1099040e0bf817b0ebe13cc27a8045099a2132051c17f02f6019c0af80ff02261d7c05188570e7e135c0888e5108ea180c080855109e60c640b784f50636010c1a888330a3e148442685450205028e0bd806702be03fc08984d70222394423a8603020215440b7813b02a220cc0a986e30b821b4c39781590146213a0acc17f02f61d7c27984f5075a0114193884d0a6e0e02051c13b0aa205ec2bb8573014617ec6e4415380ce057c07f811302f60544419817f0ebe0fcc426853702a505460af8067022605ec0bf875f0086394209dc17b096212bc6e48573109d03fe0bc80ff10de019c0af8e5102f204ea0a7c52304e503fe0bc8745020213d418d80ff1ca605442d440ff80ce05e40bd881d09661d140bf876d0222057c72884750c0604042a8816f01fe053c28f815106a222920a7c1790e8a0c6418d854503be078428d8d5e81ff05e43a2815f00ce044408084d31142053c2e585451abe03fa0a9c4f5063616a20a7c17909be1d142a8851f029e05d445281518a5618ca0a7c51f1ca20a9c23a870f0d16175a088c06702be13cc0bf817902fa044408981150eda1ebc453814f057211ba0a7c06702be04440898179022a21bc0af8067022204540be817902261ebc09dc17f00861db2088c06702be044409d8e5102fe05ec3af8043106504ee033815f02fe05e40bd817d022e1d6c15187968223057c033811109e60ae409d817f02f639443af8045109904ee033815f02fe05e40bd817d022e1d6c3cb8045103d04460bc817b10b2045c416406782fa05ec03387a302fe1d9c0218837008a21743a0810109e60c6427a831b0a8a14b4081c37f03be078428e8d5e80cf057c033811102f205fc3b88e4b0276054408181010aa2053c72682c30bee0114459872d05c60bec44482f91136010c43b8e310a3e14dc13982fc829f057c0338e4b022204ec0a8810305820a2423a817902f60bec44482f911360afc0bf877105ae04042a8816f09ea053c17e83f502a621ec2bf857b117212f40ac87150c221b542e080a707560f5403f838307d222ea0acc17f02f21dc41fa8747063605d4291887702ab069c2e686770475054e1fa820508161c340ba80430a3e38c443b414f82fe05ec0a7415182fe05e40af8067022204040bd86050c020bf4465814f8ae615d403c413b82fe05e40af80670222) (ReplayFast.packedGroup 6 0x17fc24d84c90831164e1ec8592837b06ec12781bc88f711ec2408416906f283c50a83d1141920d623b84c909ed20ce0b4816b005603da2c0c4f909fe1602417c2ef04c904a6287819481df095c12d819280b7098420d8419019204a4095805b01dd03a6074800e905b00741b18d50828f01641fa84f70576051a415c22b0341209e15484e704061362221c4fb00ae110c7234825851a09dc13148238c5e06ac028832f01f6208620e80d0903f0a5c01881ba903b0af4132481b8a2a140a40cc7e911d60a0c321826304d202fa40bc3f308311e76181879c902b09d4409c28d04c5200628685828f972a1c2308295022203d672280f48f7f2824565814d16391ee63d98bdd17ca108c53a47b38f66349c53d47b38852108460147af8796356a203c4070b511e8e26581488f3f01d41fe80911bad02fe07e8013017d1e7623b83848f2f0d9c6a840a787a2029a23cc699068211e420c479390721a623c8cc1b04622f22368c229045e300220fc41f0da11e3e28284ba85c7070c3e882e30341024e049812c8f17142461f462986ca367a302c0130c5114ae00d852a82ef18140bb410b8066042a25dc32309751e260098e0c888b00bc22242e18a960b82151c51f05451e1e192867689cf1534273465b80c6196a2b8c0630ae10b4e28c82d28f0b006c30c478382fa05ec06689408f0304f40924779811e122c15e8777829604b23b9c32119c91db600686768e831c6c0ac4237838a1d02103c02d040e08da3a8ccc30fa107e602e81f8846f017411b444b8a96263c22542b980be0f8c01782b8866b0c8c19a458f8b1e1d423b4c5451c491d9e1e884e28ea332e4656834b0ea2068232dc54b0cb515c62a585708ecb16b461f47638a3619da29fc53f04ba169a3afc28301c91d761eb84e28eb73374305475989220e323abc3fd0eab096c0564751837e353a2c7c5950b1d1d1e30b8cf68e8b05343e54375815e035407e83748e87005c30c474183a6061a1edc3db030d164627384d903fa088c2c8473f8b5a30ca39ec22b0da903960a680e50c250ae61ad82b900e118fe0a6863f0c25039668d80e48e5f08ac30c86790d0a1cba15cc1d907c60ae4714463180360da40e381590c62383239ac5ad15591cc6115872f83d61fbc0d0472d8a96112a395c54d17991c961eb86a88e4734446544721974e14246384717975a142463e471589220e94668470f9c562382386c42102b21f8c35b4701838a1a2a37fc4f908c6174a37ec231011d19160a683d70c891bb600b836911d91b8e21484ac8dbb0d8420e832e8db708bc6cb446d878211b22b4c6630ad11b5610081ea8da737946678cbc8da310a454446a9845e19ea353cc410a0a30fa34ec41d06611a6e522850514851a4637388e08cc70e94331468d845e07ba345c6171ae11a061f084f68ce70f5c63a466383561b343928da88cbb16b45b9465b894e0e7232cc5ad16b1195e2d68b3e8c8b08c4322463d84021922225c63d093e112a324c22f1a5919166ce827e8c7f195408e463d85760e7231cc45906b918a61b380fd038e014230ac1c7034118462d68a968c1b006c6e946078a462c52301c521175d18061d285fb803610a453845f987a634622fbc5ad16c117d62d68b6e8be70f4c66a45f18a1a30622efc5df0a1e142c5d945df98a614345cc455d8aba141c2858ca08bb30f4c33d45bf8b7e14342828bc08baf2c242828b048bab30342828c088b8331042868b948b7f2f142848ca08b7b2aac2828aa88b7732342828c908b570064144459b96de14145b945999932141464e4591838a1d5c6c245878842161a2c6cb910a1e305a2c3c41f151d15fe1d08b9e8af7007400d8a628aeb0f64117814d1b2d15ce0a68ac28ae3129c1cf455986ca156225fc015097d15ae1008cfc8ad3080433686850f7e339a2b3c3a11b9a0d2a2b2c3630d861adc1a58dcf02a5158e30c86850ff5157e1ec86ea8abb318c2828c5e8ab7071427d866d0cf2061c1718d84851309bc660423789f613e411b87890512381c31e45599ac237aa2aac5ad170d154e1a58def11c10f6e1ed855e8a731024249453592363602299c5ad15f114c663e8505190114be2d68bac8a5b004c1b28e028a570d9421082848a4716b458e45218b5a2eda274c3650695139e16681f889cb16b454f44e38922346226fc5ad159513762d68b9489b716b45e044d78b5a2e8a269c4510df5133e00c826f085202fc3228734899b09bc20541138b1e044c6c244bf99861f6225ec421003a072c07e836902b218c402844b980320d9c0e58e0c896711441a744b1845634b2257c5ad189d12b63ff8158895733c4359449785261a02142c32f050a11441a64495945e16b45154493941216b45024475942216b450b447380e601dc267814888df0c74279846488db0f1c27b446b86c211240d84467847a355a229c13d0199112e02c82bb09ee0f741cd444580060eaa221c2c505da07e21bec2db06fa01da205c20119811006159847b1a750fd60bd817f00e50eae17782ed07560c4c17782ed015a01ca1f9c477088d0fc614981b687b71bb433443d585020b346a943b98f420d2a1d8c295027d051e0a3807a875b0d9447643ab80f6100403942bb87620aea1d3cde300ed0e8e27c83a285d70bac0a443a388aa38b420b43859bf213da1bbc4ed09e2111a179c07505e6))) (q (q (ReplayFast.packedGroup 6 0xa540784577808a0d2a258c4f500d20f94405831b04760a240fe817f02f6008403a83a109620c6c11d84f507ca0c640bf831502fa269c4d681b3134a24ac2be82310df21f9c022877c896312c44e189cb0ca624e2258c4f507ca12c4247884f125d12c60bf817d137e266c49883d90462158c3f380390ef901a60bf8179063601a4017805311a101a61448d2100d207f44d6894f1272004c2b189a083cf0c840f340698962014c03441e78a8a14646af406983fa01a41448d2103cd12c60fe806905123484258831b047605fc0bc809503cd12c601781e7925624a4040c921002612c2034c31b04760c840fe84f500fe0fa428c87510aee019c04082bd059e079c14180690bd21a5a034c687051234840fe84f309de098c034818d096a11042b18727002e25bc4d98491136915de27784a90e3215dc09f47518a320c8422e8071083600242f386978512357c281850f11b9079e0fd8687034a19d465b81e7134e26a4248896c8d0f266c4ce849112d515de14181fb051207f40c684b503d619fc3428cad0d9a098467b80671336122c70541fb86320c5418d81fa896b13d403f83e9063608ec18c8315134e06cc1eb823103c10a2618a831b0442029c18f850b1af2151428185190a16151418f84f309ea150c1bf41fb845e08c40d941e182fe05f43f3877d0086233a053c4b503f60c6c18a822103fa05fc0bd82890aee01d400680530a8a140c343815d0aa213cc18c817f09ea0c6c0f083810a3215b41f38087124e24c449a892f1bea072c3ba80a711b502060bf81790d2e0202343c31b062a07ec0bf817b0aee01d400682210a8a0a242a1457d87a20f5c4974577800e15dc18d8315014a08822bbc01f096a13cc27a8381016e0da418c831b03c225344c684f3063205ec18a84ef02fa111c140857713a90a2625a81fb06360c5411084f3063205fc0bd84f509de05f4282828900ea007c0f08381088e0a0405b8369131a27544a6857784de10a43fa8049106114ae1b489aa85130c6c18a82210a0a12d40fe831902f605f400285770afa1a1c4d7852b019a0a2466f452b8a0a26ac20e852b0cda06ac0ac468783fa0c6c18a84b50442141400285770f9215f2334ccb7103a07b22bec98d132605ec0be857d019a1b8c49f457d883a12b22bbc017096b07f425a89a28a5713cc277818b0afa111a25ac9850f9210b600a898483f707c418d831504420f144c2801503f5082e18a831b077608820dac319063606d20fdc1f103fa0e8418a831b04420f144d989a30c361864367868510b1059e037816683e315dc29581610a9e0194191820b03fa0e84037800f03e200d4017803303f60194191800f006a005c2168cc30fa2069c4b5442d834e25a20fdc31b0632075c2458017085a249c4a9863f029a0af4476860f03f62a341118089008a011c104442d802e05fc0bc817d11da000433287d119ce24a44aa8047009205343a941f183fa05fc0bc81f1040a005c216866883e307c40fe8017085b10b400b8750885b0eb44c341f1834e07c44b88925096a37ac4be86b107b210b20f8c01700ca0c8c007848b0cd200c40f8815f057a0eb4497863f12b507c6018801703fa088c0f886870dbe3302343c987124e263c3d589528cd3005c1d689988afb09a4065457782c20c9c29ec4f509de08441e4452b82c20b3403342a58396071c4c0420f89ea14541f5408782fe05e404341e98a32140a0b0c2a502c201a4193821d00de07f41d084f309de07a4107852b088e1062295c327043a128446e420f9a420a920f4c32703d20cd400b852b041e26742b18932841f186c30786b7196e37dc18c8315063624843fd820e8a570c6418a831b1352337c2108a70866b13cc0bd84ef02fa10f406641e9864e23740ec84f302fe05e4277831b047619340e48067057a348400b843f031e0cd429e81e9045626643c1852b12a914f64e1894f0a56259219ac319062a0c6c4d289570a56337a0f4cd1103d1063e4ce89a90e46273a0b0c069064e0a9410e88dd00de0cd40ae82a500d20c9c10e88dd0a96058428e80350372063c0aa4161854a01a4193821d11ba152c0b08509074214f42b6c36906ca270229ec01711d90586152821d02c23892043c8730a7a1dec043876e8a7b05fc0bc8686854b0a941d08315063608841dd856d0afa15dc29e42a5864e07f41d084f509de0e0c1e4821d042215b42be806910a20554152885302fe05e427a802d07ca025a152c1551c4a1404005838309ea0c6c1f2880b047a06e40df8ce7062219b433482a50d9a32dc42cc38b03da215e24582bd00cd21564b28957091e248a428c4ef09ea0c9c1c180690792084410e83a1070605fc0bc84f5063608ec4288095013600bc1f2485183fa0c6418d885303ae2142429c983131e123c493485189ea0e0c1f4831b04760c6418a8851135a06cc49583d70462070c467485190a2123c4d087d119f61fea428c939125208ac40687d0909f194c49c8929109b08ac1e888b48ca70f4c24788b50452268229ec1fd131214f40aa832709e613d41bc89bf06ca0c440df81cb1c4e272229ec98906320c6c0eb899b0ca60d841b48365139214f44df443b887210ec27b484b80663852424c36f03bd211e2638440908709d4131484189960baa29ec5150a7920ee1498e35061d0fc628d83f09073146c14981bc8993) (ReplayFast.packedGroup 6 0x3542341c22f1a2d169e28a8d7e8237053408d459192da08ac4be447192da21d4492440b82fe05ec02c847085ff1074668416182fe05ec34140a7810e029c4b3415d82fe05ec034807909ea13bc18d8545047a0f240298160801b01a427a831b02ba0a9434483e4800f003400383f4854b05fc0bc8053054a025a0b0c02307e9029e043831902fe05ec18a80a709ce058402b87bd00ea0fd414081f10b2225620b0c0a7010e139c134817f02f605f40b0800900b2257403480790742169c066841d0b5a257c2bb89591a42254c00e835519a206fc245806705fe098420545a782fe05ec04380a709ce058402c806900f20e84029831509de24ec2fd8959078a17fc043896312ba248c4ab84f50636259437c83e90b4e08f41eb822f0e51139e18c83151b250586043817f02f605841fa84e712b11a3e15e8cfc8b2315dc347440b9c7625521eac17902f61642067c3d31aa1029e20580cf014e0e84043895902fe05ec1ea805900f224ec24181fd12a603043c2866c814f0e84043895902fe05ec4ae83a512c601e40d48211014d033e1ea80cf010e102c4ac893b00360cc435b80871276102c3a889588d1f16b44af40cf810e102c4ac817b02fa107421480cf12751a0e03a81f107e9120e0bf817b00421ef40b0440b810e120c49d840b04de19344a9440b810e120c49d864d12a60064043817b02fe008c66081fd07ea01e402b83c512ae102c4b1464d804605ec0bf86210a1e06643de80688073017401c45918946018c09344e78c4201a2241c02701950f5600f80ca84a705fc0bd862083f713cc277868283bf021c4b7892d0c7e2562099c13303a30b3436c413380720c6c11f84d881af0c6418d81de807300e419081d901ae14542a684f509de202433b8633079214240bf817b062a01d4172801f07a9035e01c81d9005e13cc27781a7059a019c28c84a908ba05c470e403982fe021c0bd80d700721ef44a940398d1e0c6c18c8087062a035c099896106ce05fc2a6869702f208140ef8955038e1dd40be87cd0072164206bc0d702671e0c0d640d78d1e035c1b3817f02f2081418c831b03be07440fd8133131a0054305817f02f232b43d281a10796094a0fdc17f02f61ef40fd40d78a9a1a5c0bf8179040a0c6418d848303be1e6c06b82cd09ce019c326878d0f5607ec2e68d9b0a051eae0bc817d0ff91e360bf817d0f1a201402188de8f37173c0d644838a9a1a5c3c180d7010e13cc2328325090615340bf8179040a1124473868f069a1ae436186651a16053c00b861a8f07144c2a6869702fe05e4102831909ea0c6c16680670c9a120c31981d70b4e1714168469789e613d41bf88e706f119366fe864c8d1f05fc0bc82051332069c16684d900ce088c326868f0cf206840e381c31382120c4c3468f8fb621f44a38d21130d19362778323064a12a2099c17f02f61ef2098c13302621a3a0adc3a102b5123627984f500461232043c087052a06b21c9c3cb1ba103661eb8758810f021c00480d8810f021c03480d9054b000c1fa420b80261cba043c08709ea082c06c80090066152c1f5839e83f70e4c152899e83a307444cc40f383f603ca1c9c1c3038e2632105c17f02f20c6c02f864d100e08ea043c17f02f20c6c4038697010e017c11d864c810f021c00180d8810f0c6c40382390d2e05f414a811101b2212c004832309e605fc0bd84f50c42375c1fa816106f2082c1c78393032224b404385030a26020234bc4ef0d2e0ec4254477d8d8e1b3c656877b8c3a1dbe43a8d231a291d4600d861a8d2f05e43e546538d2e3452328c01d031116a61d08cd0882713cc27a8343082505860bf817b07ea058403a441386f2104a2bbc17b02fa10dc6f9448f876a1942144c517101107461b3899e831b30bc046414f932e0b8c4c240dd86de1e6a06dc83d107d03660bc817d0ca501a606c8069051213d418d83e501b608f406e81d107e103762d48003063613d406c83e501b608f414481fd09e60dfc06e8087031a0204287833d074215dc247814e8aef15dc4df40dd851213d406c83e501b6087406e45a9863613d406c83e501b608f403481bb8a36350a0a7c9c3029e274a0c6c31b09ea03641f280db047a26940a789aa81bb13d418d85a909e60dfc1f28931126a24e449b892f06ce245206dc06902fe05e40168053012d036603480350a360a2414981bb031a0c3a06bc17902fa035c3fc87b101ba201206bc0d7120a036444c40d781b6035c45846f990aa2572040c0810ada26c21f3c3e7138d15de0a789c88963074428b81b687cf16b44e6414f89e613d41a1836707ce0dfc04340698512348403440818ada0d9c4db4069896201a40fe808081e708a44d64081801202040bc817d0aee03cc0a78449133626544d089990d3e07ec6b4457782fe05e427a83e5063608ec04d80810e4e1be43a88577045208bc4d0457782fe05f40f587e70efa19fc65c85768ea30c6c11d817b02fa270c3d68947108a1f9c05886488e4f1c9c4df857d13851c9e1e983d913951be618d823b09ea0f940bc817b02fa269c4d689a512ae250c1e981fb108a1f9c44280b101b21baa0a7c17902fa03c4079828308921be44d6814f13491be63fd8697995e21d2040c17f02f213d41f2831b0476026c0408928896b12d44d64081927202044954687927224ac15389288ca7)) (q (ReplayFast.packedGroup 6 0x20e003806f0aee001c0bd817f0c42004418d8381078a010c18a82210d263634004803900fe08e418c84f502fa03340fd81d707d212d4040822903c21c9c28c835a80df010c18c83150636005400986948073010c003801102f605fc3108381078a01bc02980391b1901be0218015124d010e003801102f605fc31087bd00d20fd402980430aee01bc009892080df0044003817b02fe18843de806907ea014c004869300de001c0bf817b0f7a188427a831b07d208f40dd8081814e0c640bc83150636266c4b581b313420f5c0a6822f110901be00380430aee05fc0bd87bd0022188403483f50d26014c004850f032a029c0bc84f5063605f40cd823907d203cc0378727110a1f9c422814d016224f2037c00706320c6c28c845d10920d72022c3d70711010e003817b02fe18843de850f002201a40ca869307ea014c32684ef0952019c1308d2109e6110434c804306c20af41c083a1008a01bc1a586bd0d920e241f3406f8022001c0bd817f0c4201a41fa805307020e844d289bf138624bc1178d0c808b001c0bd817f0c421ef4287801100d2065434983f500a6193427784a900ce098469084f308821a6402180a70e4e24bc4998931127211441a34043800e0c6418d84671091001e003804300c605e40bd81348087001c040804303e20e8427984f500de011449e85fb12fd0116021800709ea020402c84f303e201bc00b808303b20e8447683610c16191c3078a8d14e20fd400180a70dda02d44a689210a2a05341ad80b90796011404540b586c2029c07e80b9029a02d205cc361014e05fc0bc817d01c21d4c224804706ba06c4104851501ad02d620e800703b2020409b8935083214541c7835a8107001c040804303e213cc27a805900de0fd42418413128e020c4c340b381fa23ac32180ba812b14142a380858646150a041c04301020e8405380fd0826133c4e2406f803e051a003c04300de02041d085fb09de13d404080b30086005c0f8800707920e8437688ed129a0d943198515128d01be04184f501020154042817902f6049415e817f008607c43498003002e0e8403789a708261bb44768d17137e27241b08223012901be041806f091602041d0838b0086005c6764095812a169a042c1a70107020402180170742183c3648085083a27344bf808305ae122c20c89d0810b010c00b8085010102ce02180170102010c00f817d02f615fc0664085874229c2041c38b1399010e042804280df13cc0bc84f50285010e02183cb010201bc4d980b9054a24b41eb89ba80df010c1e5806f0916152c02c839e8087020c4d9805900de122c0bc817b0002183c3058665196e32b40598043024e25ba059c0810776016405384f3062a13bc0be80b307ea007c0108945130a03f44de84e7088e17fc13783750b6a1fda059c05900de122c03382bd02fe05e40bd81fd03da268c2a787bd040a053a021c0831366182c323860f196e2a34000866500de122c03382bd014e05fc0bd892d0cf60534111808b016607f40f689a30f7a0c2c4c28187037e029c3e987d1008626dc4cb80df041e0d42059c081077626e402c80a702f205f41fa801f004225144c280fd0f6a1e9c1c8820103ee268a041c08107420b7a037c083125a020403780b9054a0f2c4d98085074202ca037c083125a014c042806f136a07644d880b50a960e7c20d83cb0e0502d603784a11369020e042806f136a01fc05a83d5010502d60428081074233bc4d9408580262514690842c8107077c15e84a100cd01be04084f302f213d40378085010602e406080b5028625ba060c0a702fe05ec34983f512de014c37c40b98a7a01a205ac0a7010a020c0a6892d00a601bc4d98081074205fc0bc80110006025c1e580b399da0e1a042c4ef00de10240bc817b054612a2041c4090106007c2048334810705ec0bc882902fa1eec27984ef128a10fc05a88c280df020c03784f302f213d40a1892d00ce0af4053817f02f225bc0ef814d00761dc2041c06f0812029c04384f302fe13d40be81d9136211942288795101e0de4022891680df10240378011066a004c4a2406f80b205fc0bd806f0f7a00844d183f503fa020c49686491375020e0e482231a5901be040838f00b205fc0bc806f125a072404b82a5044600b40fe876080df21c405386190d0a02041dd8985071e102408c814d0c7e0af40418d9503fa01bc6608269019613cc0bc84ef02fa251421f80b301721eda041c985137205fc0bc83150636268c110820103d621fc042876a810305fc0bd80810f0a020c0fe8059081601d444889450022261430c866d018226f2041c17f01050a8e02a81348233029c309865502310206040801105460e060bf817b00f201d402b806885470204008817f02f6187a0b0c7230456182c15e8cd882670a4c6f440b780860222040c7850a9605fc0bd8315063601e402c840b03fa05842418247073604cc11080810546029c27984f5070202dc295856d0c92112c4a789d3097a273a151c07f0f1a1e12040c31b00b2120c0bf817b00f20c54110854b073605846cc82a30392076411d848d0102145c3c742a3854624d43c6c505041e12ea099c05902651e160bf817b00f201a402b813282370af468b4119829a046442b811a8f070af436c47758a2e18ca394c51b1add1be60a6892c8d2f0a4c6ab468986ca) (ReplayFast.packedGroup 6 0xdbc0d3415b86c2056a04bc169012d139e11788ad10d209fa270c5c50bc6099a104cb9d038e2de2102c209040a30ea268c031052206f205cc0230171133e1d780a6896b0d8c1c3447988f23502158c1c503a506f6151826280e70f7403941b3837a0ac40d944a98a0e07c2251c27b0fc1127e09e8ddc891f017c0a2448d8866029a241c0270a1e11e613e82ab8556098a238c0751c9201da237c293027d11b600c861a88cf12442fc41d986c60d2417e41a78a0e0d741ad81d90a0e069a070cd1b01c111960118006809b34dc026444b84ca098c15e82830ca5111e13e8110887f04cc20d41df80f2162406181de88770534699441380a623ba205c0a302520b260ea819484a3005c0098a94835f104c36c840b04a20b24167843b0012000c0d7860908e510ee36c8839081510d62d68b4c885b0f6435444239842107e2d68c288827100c094440b85920b34051823b08070a2c42143f58dae382a1f3c00307ab146422e841b0773105c1cece0f098238b4053435388ba0d4a0a3c059028d0e665998367167103761b785150a0e11741ae8357000603740a7841a87230c8440d438f80b20512155c199032e042e155810a870f006c7014219859a057e132815f04cd054645683d9043104e609c8d650776008c247850b02a2193c23e86a3014d057e154815f018236521c2c36707721f4a1c0cd6b00a10de61b2836916a5074e0e9818882f713ec21a817a86eb05b4093435186d2072c32886e70a510d262248d39065d0d1e0d5869c85ff105c24582fe866f071432843358d8206ac18ec34b1b9e0cb218dc003063505f6251817d083502ae05580748633117c18c4307886e0c1a043c0870835033620080cc82fb13ec251806302f90c6e09e879e8633106c019808685ab106c0bec17d0831048e091816b0f950186030813f02f20b5218ac25d0556028a10ac54b04290c2e20280ac85ef0024001807a85d310cc20c42e7872e0e6427d800506810b8612e853708050b7600f8cbe8577308c6128597184d0a9650886d1179d0a8e0de82b10366099a150c00303120cbc134882083bb356c28581dd0162123a142c42f014d094e0e586910fb1032e1db80ca84970f441158d0e831b0f64118818c84730fe4053421f878a0d0210dc5ad171d085624f839c841f007465e4209883e30542118a82840b161c60e420398ae12445a641fb96e6080459f41f3856613820f8c027086e001a02dc4a5027e016c38c41e18a3a383c053414f898210bc0a780a70162220a091c7cb08c201a4091841a83bf134417b814883b30fdc0ebc3730679072619286328173141c19e83bf017106ee2a582b8836b005c1b28284800f001c20b41a19a1206820d9c2e70145001e0038478834f001c3c9418f800e10ea0bfc007106905f6003879c82f7001c1c24179800e209a0b3c00705b90576003846c829f001c3404147800e1cb20a2c00705c1050e00382ba826f001c10f4129800e262a08cc0070435042e00382e881e7001c70d40d7800e0a82065c0070495030600382028177001c08540b9800e21aa05ac00711f102c600386e8814f001c27b40a3800e0c72045c159002e1ffa043c00709f2383c20b83a305b901ce1d78073000a0e6a039c36b075e0e6c19e8009197501a614a8266801b085412e8128800f001c0bd817f0c42003402a802300e6069c03440838c361b0c1a4404b8096037a040c50f1b7901fe22e8d3480df0f4c1c440398a2a18ca006c00706320c5401c8577001a117420d8083000e0c7c22e841b0a32019e28780438bce140a006c0390086001c2bb800d06320c5427a806f09f6153403483e501020a040148067032a17b40df826705060a4c6b6807e810300e402184f500de0f942a6800d02fe05e418d8263061e0a0c11d807f0c32026c33c868701e60692033c06f0bd2019a037c0390086001c2bb831f06320c54473808100ce106c166844900d201bc140850f0052389406b81948103001c01c8577063e0c6418a80810a06143c041c5eb1ab902062e68de880ff05fc0bc831b0476026c040892880df00e40378043001a029c0bf81790636098c18782e5050608ec30c809b0cf21a1c0728471010101be02184f507c9010e27a84a10a96197c20c845d00860e5c2e383ea8087001c19b85cb097500e6003817f02f6188401c8977014e00344b9897d008625c42288d4a808700e427784a900ce0b344b682bd001a345c11185910d2e25aa01cc00d010e13cc2778043007212a403382bd059a26a4037818e8073010c1c180388087010c1298006808713bc2548067059a0af4006808709e6010c4d389cb0e46266c037c29300de11946ab82231a2d010e03382cd00d2124402183cb001a3462021c067059a0a94021406f8526001c2798319014617a414485dc8087029c03382bd001a124431f808706320c5418d823d125624e439189290526355c237857d125e114448c4039800e05fc0bd8621138d003603f806f00ce0b3401c82930022010c003817b02fe18841c083c51b1a002401c831f010637c419b81b5001a057428140838086051203fc043000e00440bd817f0c420e041e28055034e3632037c00702f605fc31084ef095215dc037403980de020c008805707ea13bc003817b02fe18846fe85770952019c0f9803900fe0e0418f80871be2059c19b81e9006d))))) (q (q (q (ReplayFast.packedGroup 6 0x132650f85ad144912662d689f88663071c29342c98592028a0e7c1c30ca10616100880d030907360e681cf01450936198824d0d6609a4334446b801217b2061c3bf0046030a221c699108e0cf2162c2c505da07d20c2c2010309062e100880d0315078601a81e08747071427a8d7287271264142841682eb0a540ba432f888a1e843f942c78d8206ac163834c865316cc29442e389ee1b0a163c4491a721dfa148c009010d0a3e1e5859082eb212c0ba86fe8467071400e820789ee14ac0ecc6c303b106c62e782668257132417887e080db0014167865b094e01b4095418384f60b1a097c3d90e3e1a3208ec449091617ca079c1c31055035e250864a810f117404340b38c361b3c1c68a4f0dd5012e03285bb01661a6c025853107a616fc2ae801d1a32122c059869b009614c403285bb07a616fc2ae801d0dd61124208841b0b31012e059869b0b7e157400e804b006a17540e1820701e6012e27d84f90362175402586a700ae035c1198443051e1be2025c04b03621754059869b0b7e157400e84fd09f21be43aa82830bae04742de862b0ca6166a08ec1830b7e157400e804d0f86345a025c1b10baa02cc34d85bf0aba007427e82231aae13cc14181bf0eaa175c08e859b0c5616f407e88eb0002346c090804a823b06c42ea87550bae088c6ab828300ca16ec059869b0b7e157400e80e5029a184c3e484490caa0794043812f0239081e353822903ef186468b866d057a1b7c0c441838b7e13ec0fb86a700ae21f4336867903061d4a0fbc0b30d3616fc2ae801d0522060e03285bb0b7e157400e84f9006a299a097c4910b3103ce00485bf0aba007401a85d50c3219b40fb40b3816606c42ea802d00ca16ec2df855d003a13e41d68a670a6102ce05985310aba0d940d885d5005a13f4029800f003e16f410386a70b7e00743aa85d7009a00043e4812103061e22059c1b10baa00b427e8053001e007c2de82070d4e16fc2ae801d09f203cc2eb80010242013437c87c90506060c3f4846b0f1101361d0801d1982198405981fd065204bc02680a100f103ce0d880f283ef16fc0e1855d003a13ec3e8818903fa09a40fb822304c60a0c30b819c836316fc2ae81c3003a05f6000860b0cca32b43b0818881e71d542ea406583621a9c3ad86b70b7e157400e84fd00ca1754079859902fa14c41b283ad065e0e842108e110b7a0f2c38885d70062189a0bec1b10d4e081c34d84fd006a05f431385bc81e706c435382070d361d6c35b86c30b7e157400e82e30a6200d40be83a301e616f2171c365075a0cbc1d0841d1c220e4c20b40658b7e06c435380650aba007427d80010c16199465682e2863b08a418cc6190cf2046e0d282830236099a0d8c0590ace1a6c2df855d003a06c4148c5d503861c9a0d8c5670d3613f418e8531006a003c0be801f0b7905f601a875b0d6e16fc2ae801d02fa1664210832f06c2043414881b10506175c22487e882fb05f418c80870b36175c22480e0863b1d6c35b86c30b7e157400e84fb06ca0c722b3c75b0d6e1b0c2df855d09f613e415c805f0a620d942b38da889ef342c33784f68ec335ec0d1475b8b7e157400e861a8eab00c4148c29102191d4e17185d4836700b40d94745803a1cf6307861b0d920ace35b8d46821b13e40de40c585660314086431b863618aa396c0550f011c9e114875a8e470f5c1178d0e8e0713e430f46f9806a06f2379c2670bde099417882a901450c0e181847d014d1ba61b6845506b91b9e0e3882a8db316b45e340e1829a03f407088ea8daf16b459746a18b5a310a34ec26f0d0d1a5e46c808c8c730db431c43c387860cea1fdcded07f60d6a34ac5ad17b91a4e5ee85ad17c917c62f88b88895f12bc62344e78402139a348c3d709cd1a1e6da84448d030c34657873c8cc323ac32180be8ca71d14305464f8b5a31622e3c5ad18c914fe2d68c1c8a77071c6b8417b8a7e14ea069c0d30b8e282a069c791045208bc5f140cd819a034a079c4f900ca03cc0bd83dd0c9b126405346238a32187e01a85ff861e17b614982a2855700540e181d282cf11f40b341e1898238b40f0410b8556099204ec0250a1209f46a0809d04c6042c0cc4445839600540c440f581ea098a1d6c01707590c6e02a831a87eb0f5c1fa41e1806a07821c0c78b17290a7e287829e8543007c150400d8052003217dc00908890b861008dba853f35e41e2821d02060b84455426d880a1d520eac0a302520754040424386ce071c1c087f281eb00ac20b816b01e9013600d80fd009907b6191862283d70074100866d0d0a339c0c581ed03d60a7c121826d05f61a820d3c515034d178e18981488bbb0f641e98c8e8b8f28b41158a188b6b121c2e28832880f097c20345a7816a106a2c8c51908ba0d5a2c4c6cf0c3a1b1433282010f89161e2f580688aff0c3c149851b054515f60d6817982f20b922bdc32100d214642f485028aef0d941a6428f851e028a066c0cd082d15b600b854f86ca0d2630d86fb0d6e0d221fcc54b09420e5a1afc3d71962382a0c7c35f1b120fe40c7453d8de61fb4330453786ca0f446a842cb8af623d45bc415f8596057a295c6b70cde1ac465684f7834613d66bd86508167004c05944f3806a14740dc42a1827a1a4a07dccaf19f1014600b81210cca1abc02880fb054113be0098796834f) (q (ReplayFast.packedGroup 6 0x14ae5a48b5516e22cec00e852a8b0f2cc45a58b410a6b08ac1e886d5096a19fa1b9c24d06e514ae1e8822b0c1612d6365858e85f3295c6c08b58846f005411b828305f112c62cb83d10456044a241cb6b16e22cec2cd8b5488f308ac4158caf0da903ce5b880f3167507ee0fd8db6889f0c7c285844e8853185c415406f874a01ba201c283059a099413482b0849b08041d2801d04990e761d2801d0c36159a1cbc0090cc50e1e3b6817886e72cec5998b3d030b0e946a6855d0d8a11243578185082d09362c48d450499054e59d8b3916660e940e2852b02a50d36100884c85f3098c13382ab84d21a3a0c2c41d041d05d65878b2116922cc40e1822b04c609a40c2413384d20aaa021c5f7008503c607b81bf05f103062418d40817305d42bd404396b602e420b841d083603c45a780f5048a04cc5598283164a010c5ae86110e6e2d0c33c84370c5e181452c404396b602e4060841b064a14242898042866f09a433042bf804a11e2122cde9083503d62c3841a81832d6c05c841b02662c4c0608ab316b602e420b841d01e22d3c59281c316c203d45a1843714b209bc29a80be81eb070c0d982bf0d6209a4656874a8183105c088829501ea03020d9c3650efd030672280f6817302e414980b9089203c45a78b5b04c609a40d9840304fa2d8452c80c116ba09145a1850f0052001c20e87f30d72190405f839c848b03c45a7844906c61e6425a40c18962030412241b39626098c134844901e22d3c0d9832f16b906ce13382bd04c602e428b81bd036600244f8844901e22d3c2be8b5f025e2cd20edc41d053502e60ed80b916ba03c45a78b2508922d6c2308ab3069a2c4c19b8b430a1e07c41218a58866f03c45a7833716c220541b182fd023e1ae40df86af070e296413e812903250d362248b2501722d740ed80f1169e07141b3811e866f00a45a18369038e047a0edc0b916ba03c45a78b2508922d6c141826303b609f452c84611566090e00980fd0485076e5ad80b905062c94131844916ba03c45a781db16862c4c0e2826904ce17ac1d48a59003233120edc26905fa1ae433286af066e2c4c13e8b61096a296205ccb2503b62d0c5ad8507069a10a45898029000e0e5c1b980b88853141c0f88a5916c209bc155434d8506053e0a788e683b72c941a681da873b1184559434d8a2610a42848b61089203c45a7839d0b92027452c834d0d6214b21a6ccb9195a0d3440181a288530a0c1cecb6104c609f452c8429003603c45a7844906ca0a6a0edc449164a2c4c0ed80f10c522d3a0edcb1301e22d3c592828304c6073e13485770f42073a0b3c05d0af9053e2f4826681e32d6c2c5851916b6181c5a180f10052143c22e84170836053c1ab836b02cd03c62f68b251626076c5ad8607168617b422e8b6116ba071c20b841b0772107421b842f073a2acc52c8109000603f413780f10f8d181e5ad86070b17162c0f046078bda2d6c592858b0a32181a308c7410e6d181e5ae8417083610741ce802f13e2117c1188b5e8b1711745ad445f82b21c6c30a43b988be00cc1dc858a8bdb2d6c2f680dd168517b65ad85ed0a622c922f6cb5b0bda2c4c28483910bce192a2f6cb5b0a2a11743258417073a070c004802f13e22d7c6b886710cca073c2be826908962cd2078ca59038609a472280f1156602fc321866b1b022d82078cb6114b2070c5ad83251b02199c65685ed001e03c40b5805d166a20ac5af40f199e603c22f6c02b02450f0e1b483c28baf2c5c2838505161e2c6400b80d7162616fe1d282fe881f181c2df8b0b081e112421f440f8b7e2c2c2078b110fe61af465b85d58526099c15e857f005a27b40d68b1b0d1a2c322dfc40f16220d9c0e385bf08921fcc08f86c30506342c0d68b0d0dce2c6a2dfc40f1622197c5898b1b07a2166c1518b0d046215f402e89ec8b370f44255c22b0545103e298851908ba192c5858417073a122c004802f13da197c2be8b13161a1df47058b1a8657103c1a6840d082212ac195440f8d721af435786c90656103c1c542c183460d8c16041018202166c64583d318f5166e1ec83d718d1086e10d8b9485470d9c680861480630a4c28d8031054618ea086c10d0a0507e610681f8891b2e3c55d858b1715059e0b3841a87bb1b5467d87d886b70dac1ee807306b61232238c02308e101ee011807a891b13ec19e43df87be029a1adc003000a0e6c27f835a86130a94118830883bb008c02c81dc850b131c14244558986131c20a43c38b2e166a1d9c02f19d10e5e23b848c85cf11541d983c3072e13ec17343c388aa0f74246864d08310b9e22a83b3072e13fc173836b078622ba173c4550766123432682e6872f01cc32683968b7b008c0f645bb804207b21e1c00306790dfe05384ed0786141c1bf41d384de074a1e1c02308660f0a2d9c31304aa36ba276c4330fb90ce627684f10671166e30a84419afa0cc219cc44106d61a6419c800307ee22ba267c54b07c6363a0bdc51506de141c0bd43f9876610cc1fc823906790ed61f583f887670ecc267418f8a2a072209cc3b50a1635940c781388b3310cc24d84188acf1b3c35b838b081e32f22aecd4d19a632aa159c6cf05650bfe22e82ff0c95078628e841703c2106a298c51b0c9611740f084168a53342c3bd45278026276a27ac0170e36385a279c6111529) (ReplayFast.packedGroup 6 0x15340aa400b8086002c099805d05362d0458784d115622d2c22883d1002a1baa005c299058e0b04099805d0086002c00e829304c6099c13482bd0c3633140df83f10446345c59d83a50acd002e00e80430a8a0d0c26885ff001600b4282837909a6033c4f0400b8bfe002c71242c780ba0744160813300ba2c3414984d10bfe099c5578b1b005a0af4228812f13d90b06160801d00ba0b1c0e885ff006a2ccc6d88b54858f017416082930bfe098c005803504d218cc3438b5285832c4414dc61f00b904ee2108158826704cc5a2813b0533074402e413b80ba2c5414c8b6300862cdc09d82c116a104ee58a813b16ca15140aac70302a90a660218293053206b459b429996ce007414c853716a10a66190813b0c662d920d5c3d1016504ce02e8133052615fc0d6824504ce2d2c298802d1662112415e8b41025e27ba099c05d00860a640998531003a0a4c122826708920de42f58419083a1dfc14d81ab16a608e45ac41338086017414c81d10a620c943198132856732ac0c2ca4f071904ce02182930afe0b1c1228267026600b422482bd030a2cec09789f4853307ac19286331632175430e8017056508e60e5866d0dea0ca4222413b806a15a2099cb71049a2cf2043c20f00850176043805d0dad021e02e8b0b02662c9c043813b02f22c7a11bc0090af904ee22784bf1655021e02e8b0b02662c840bc804302762cac00e8043010e2c8c10783d11659083e1b1820786960a6435e841d0d9221e420c4087864a1514281804308ba0f9c32582ff010e09141d08009005e0a342f0813706f904ee1268b1e8267017459481330dae2c9a099c05d008607245958b0b064a00540998b210a0e12a433b8b2f14a2133458f413383921d1459540f38822338a02ec13b01e601740f585f5089e16b45b984bf02662cfa038c45d0dd20d747078071016a0ba411c413b81e6017402181eb041e08dc5b18b51089e04ec103433386ce08ca184c77d071908de02e844f01e60c245b8817916da2cf410082368613010c1848333038a1a040bc8b33073208ca199c333026706b4172828302650cce0218b3916a608042c5430982f2120a119c3d10aa5083e02e80f303d6083c5b3844f16ca008c00a8b630ee608cc18483dd166d081e5b284bf166d07ee527869e82eb004c30740f381e605d402e41d3805e069a0bac31f0a0e19dc22785230b5a07ea079c05d0a0e0c7c0218677089e081c19983730a0e07c402181750032053c14181d30c321f2433c820101e5074e00c8b3f0386074a0baca5714be05d45294373966e2d9c5b2853516a10cce06e8b3716ce2d94188c1c308f1081e2278507063e19dc58a8b0d16362c6406e822b1622081c1e8867f0d8e0e2467c83a10aae008c19e87f10e110b8e15e8cc885a70a5423182d3066615ea163cb55049a2cca0bac22b040e0f4433f86c7071a07bc24582bd08361cec133405d80ba10d40ba805d058e148a16cc01f0ee50b1e2d6801d16de182c0008cad0cca0e8a0bac05d0a46010c0ba839d0cb905d6282838702e9081e11583d1096905d62a285050722010c32b85ad16b20dcc5ba405d82ea01745a2820716290b061f78b668563071400e82c10b720ac2103c01d040e2cdc119c2e316c5081e5b183db16cd01760ba804303d60e5c02e8b4716822d2c0a981791661054e0e2822b07a20c340d0867908921b3416c405d808605d40f583970622081c0a983f50e8a00745aa8363058e033c2ad805d13e9054e1fa8233049a054a119c23316a90fd63a28b6a869b0a0c0d64207860a081a171c4030359081e021834d05c6071400e83db040e2d5a07ac46101e90f6e11581c5003a07da171c1c516662cf41b183d105c60d2a1a6cb6f09ee2d4a188c3250f0e140c2a2831116922d045a38b4b09622cc2188c01d07ea0e941a681c5081e080418883db06c6165c5ab440f96662cf41e88d62869b2ce45b6834d16a50fd65b58b7116aa0fbe1e8882c872f05d40f5820f88ba192c12282830bd604cc13240fb81f60c320f5c40f162d05e602b857c82eb010c0ba8b45162a25d44bc8b69041e2d441cb8b6503d62cdc09dc1ad050605e402e89f307a604ec5b343978a0a0e5c1c38b36872f2d9c1b9c5050a8a08ac1e884b50cfe1b1c0f78cf907120e3415e81fd0742122c455859f0de5083e4bc897500860c843198b6503d62cdc02181ad050605e41cb805d0cf227cc67b8b6683d70e940f581ab0d9a083c6d48de50716109421383ef09aa1b820bac51f008607242c7817506e613ec29585bf0bae04ac2be82cd00ba17bc4f7848b07ea2d2a2ebc745008516fe021874516622d0410080431696162e1158cf910da19fc1418cb9048a161e2248caa8a5714ac5a443f584620fd2295cb55009613de0e1836509ee0b1c35b866d036616e4328437383921e1c29583730b0d14ae0e487870a5505d6021858f02ea021c004802f0bae15f42df8b3113de0804114858b0da9175e04380090afa11741f381c90bad05d622e83e70392163c3c385d70b7e2cc45a58201045621b414181748b7f00742df45d796e22cec0e1882b0cf2106c36687730916382c4fa458f8392147c587858f0bae2c4458d8b190b930e942acc3d10ab1163e0e48b19074a1e1c5868b1b0456163c58883d11a9a12d4363458f874a005c17f4387870e06b22c5ccfb0fa1))) (q (q (ReplayFast.packedGroup 6 0xd4c20b84f107d2355208ec4370752047420b4177850637a20a4ccf71996382a0a1c5130391045e1e8811705c5046e36682e2822f1b343ac41078452346415c81171a2d03b651a8db11435025e08882ab00d101b628c844e80730c8401c4065871e03b40be8065012e01b458a40ed82fa01941b680ed162902c603680ec80cb019403680ed00cb046c29180590236152c03283b70046363c1e581070162050c18b8439060605c2058c11b00ca041c2a58d8f076e0164058802306860f2c1f583fd00ee07f41c285f4820f041c2678658820f01cc32c40658236019421a80590127152c00e835c80cb019408d854b033e1962032c01505e6046c083806513de024c5a5406585e6046c083849900b2152c30d86190aca16b433c868500ca2dbc042c54b0109024e2b183d90402024a083c14902ee041c18e831113e905de4fb854b064608a430586190b5a32b43428d8500ca140c5b6851516ad041e6b283cb0aa2052424c80938456158c15c861b0e4e182c380874703fe0c0438581c11a0a39040bb808c80db129c2b8805f064601b41678093020d013e02786b881db018c25380ed059e0bf60b6812c85e7046c0a442b9845218d2076c063094e0c8c036813f059e003c076812c829316b410c8b3e8237102404b40ad88920bf2039c3b7004601642a5807302360c4c05682f2823701640a4814681ff146425d4097812e05f42a5811b05722e6c6c780ff177a0f2c10c8809171e12ac5dc42b9821e05f41b6809702360e1c0a1854b0572008c1db8d8f062e0f2c21c833b06c20d2c36082e30db10ae60be84d684130d9419a411b812e0db402f80170a960d7204bc36d02fa025c08d8ba7099e2e6a08dc36d012e017c0be819b0646046c297802f099e2e8425b8219041201f42148b88823705f42a582b9172e03fc40440978236050c02f817d0a96043c10c837d177e2eac3b98e2907c600440e3809686fb067c5d483991715046e0be854b0a3e0ae45d382191716005c30c867906fa08ac08d43818a96067a1bec39106f316b438b42b98a2a0ae21b6c17d09260e041b6817d0a960e5c1bc8bb91736363c1e58219171e08a41514379843205f426e837d06f208a40be854b1742363c1e582a2872f0e041b6817d072e08645c7817d072e2ee42a5801706c6016419a82d4872f05f410c839709b90e060be84930a9602c40be838109ae2e6a1c0c381002e05f410c831d171d0e061cb82190a3e05f42a583230a8616b41c0436d82fa0db42494399802e071c214436d80b205f4087836d174e051c5de8219171e0e5c5cd85bd054e0bec0a44397802e0c721b6c17d06da0e5c00b852f028e004402c817d021e0e645d0814907561f821ccc01103da016408782a705f6052426b4397863a0db21c8c39117550e1e10c84dc86fb05f426d436d84320db21bcc22907b20b8c36086370c320d2c1b9c03d01190db60be84dc86bb1a241e5839b042b0e841d6414380b2152c10a81430735085602c83df028608521acc22905c60f6431b8d7686a336c451e432d8b3a0faa18bc059076e363c6cc8171012211c2186cdd70bc602b2181c091067601dc1b081fd069623c435c42ff86ca134a17cc61b0d6e06ca171c6850cf208ac1718ca885e312841d4417d802a070c0be42d58d0a19e43b7414989e213ac01183b706da0cec6eb84390291067e28c82b8812f0e84017877300d60ecc04b822308b60d641b08ddf065a0a0c0cf86b080cb08a436a8d8500c90b1e2d68a42856316b465141cf803e07b2058c023076e363c6cc850701620cf207fc02300b213e43528cff01fe0c0a089cdd9076903ee250841b083211dc2a582d5000a0fe2079c01503861a2a005c08700160c5c5b3400b810e0b1c0058043039e03ec2d680f30a362cba079c04300160b1c0e7808701f6044c0bc80f2838b0f440d0c6eb08223462079c5ad07a22dbc0e28b3f04560c340d080f30cf1044e021800b058e021c0e7852301f713fc27c8b1501f6146c59340fb96c603ec0bc8b3681f70fbc5a283d104561a0407d811316ca07f42ca83c50b09073e00581cf0b5a14645ac41cf810e002c28c8b5082a70bc4140408782f20bfc163800b09f2010c17c851b01ea021c0e782b102a62c8459681f107a20d44528415389f2054c5a58ab703e2297c00c860b0c5a12e2158c4f916622cf40f883d106a2294a0e7cb4716da07c41e8835114b9021e021800b0a360be417f801d06ba021c02183ef16ea0ac4141824504c611240e74087965a0f44043435d85fe007402182f9058e06ac5b64351803202ca17cc2ff058e002c27c851b0a322c8c5998b5316ae07141ed830d168219c40f8866505f10ca62d885b906a10bfe00582ff0a362c2a17fc043161a0b1c58b800b0a322c442cd8b1a858f144c00541eb882e07ac20c429986ca081a005c29900150b060df83f0847b10dc20b83a903d711242458cd68017010c00581eb0582017411e86570c3e113c163801505fe11443058cb919560c5e2d68b7485ff0ba455a42c785d22d5211ec00b089e07ac163823d16ca0ba600a8db0847b002c02e82930afe0c3c41d8267005a17ac1d48281062e11a411e83f0858f002c0f5805d166e0c3c038829304d22ccc122814f08920cbc59c41eb80ba07ac0054071806a01c20f5c293029e07aa160c03100b904ce1378660819f) (ReplayFast.packedGroup 6 0x1b240fb4117876e021408b831716fe166c5dc850707a20b8c08d86c107420d2c1b0833d0022058218bc031158611bc00582930afe099c01682bd0aea281208bc3b707a202141e18117062e002c15c849109c61b1c66b8cb9195a11441a583e315710c5e2aa84df08a21f3c18b43e782c22ae208bc3d10762002c2488cd708920f840348117057a1c8c4fd43e3808220aa1f0c02b052a01a407c82bd029634c21eac05503ed0f0e1db83d1010a00c4237800b057212443638cd7197211441a5836705262b1413385e905110ee61dc8710876f02141db8bae87730f64117803b0966347404643b7810a14821cfc01302c10e6600981aa85bf0b7c3838d5087270f643884359886e10aa042c34306b20e0c1a1815f0a0e021218dc5db0885018e031802706460edc09e831b0c42375c6c7840509f636221c8c3d91c810d66149857f04ce0024016854b069b17ac1cf8df907d50c1e21785a6846311241ad415f82be0e4429041ed87b235420afc1ed046206c40af42a388821cda056c22b08be1b9c20e8679082e1b04056415f974e2ebc5de806317720a8c5cd8363002e071c0af8b8f0dce0e1c33c830717750a8e03182a302be2e3a151c1c706ce08ac1c382a30f5e2eea118c1ed07222e945da8baf00860e4c501823102462b02118c23107b205341ac8739069a2e321c9cba517620e4c5cc839786c6005c1a44393864e2ed45d88367038e059c5c682e3070e1f6c2ef81f114d50e4603281ec86fb0d8c1a4436b87b208c415143078a8e0cd20f6cb7d03da123c183435b86ce1bea0f6c1ed05ce0c1e2aa8b7e85cf00240a241ed96f62e144fd83d917021e5c00881ec83ef382c1eb822f0ef21a320f0cb870a1a3032079c39702fa2ee206ec22b078501761be805c81af0ddc20c407f89ea1cda038c7370e8619e2033c02f0721017606b806701e60b9c02e80dd00fe01c407940dd81e60b9c0fb81e101e6017406e8307176229ac5da81ff8026071c34541e181e60b9c0f081f781e60b9c02e86230a3201b40ff801503ed0b9e1ad82e70726106a0f0c0f300ba01c45be40f381ae03ca0c3cdb1179903ce09181b100ba021c0798bb514062b045cc818716fa11741228283002e1d1a0c3cb990a3a005c0c340f380ba188c03f80f30a32021c1b5801d0c361adc0be8bf908ba0f540f08009079615f43548bcc81e731540798bda80a3072c1b4805086d72b040be8ad283ef01fc0be8bf9179a18f45fb407f941e05f4501405d80ba0c1c22e83d50c9601fc20b800906d5017602e81f700fa0e0c03341f78706019c298805d070606740a483d50066192c0fb848b010e00543eb843b06e90dae24d842f014e0dac1df859107fa11c21bac01717410d5e00b801314a90c2e00b801315050bce00b801314e901f600a807c83ef0f54004845d082e10c428c83b900ba00441c18321027a0dd40fb831b00ea10142c841f788ba105c218851902ba07da0a4c0150291067600a801713fd063e00a801313ad052600b8b78820f143c0f840df8cf21a14398405d87060174033c45d0a320c8420d80670a320c846b7818f07c102de2b187ef0e4d017602e817d016e281c0b089fd0afa00241ea40b780ba02dc06f80b7036205ac1c1805d010e05f4204834307ae041c1798abb091a340c24582830291037e0be80f5159102de1c1805d0362021c0be814d0c32183c3058679151a191c185845d048a0f54141800901be15f45c98229016e0672185c3d70df90a3e10b830a83ef11541e483ff07ee0d5a0e0c22f039607da0dcc25503710176298838308ba09141468417083a192c245851900ba01b40e084a308620e642f080a30b4e168453883a1042e0b6a02ec38300ba192c245845d082e0f8421785a71a320dac14743e18c96146419081c10bce17ac2818d410a2109361178e0483c3105c36e835680bb01741c180dd031f142428a82bf03810176311805c830f00d40f081bd08921d7a05dc2010cda1a140c387330da901760c780dd0176145402e8acf15ae2ae40ff824d159901760c780dd07c60e0c06e8515031e0f840d8805d07ce0934505863d17c50f9e605872514250f860ff83e087c72e0c39e8b7887c32f4c39e8bc887bf10bc1fc43dd84b616ca1edc5c30b6901ce2678072876b142c07d40718a3a01c21d9c0170a4d07e62a481f8875f146c23543ab8a3218e21adc3af06b50e8e28d881e82e7005c411413182e604c21cec0170a6d0e665f18db914150dd6053849d082a132c1ba439782fa2ef41d18a0507ae08c41ce83990a3e02e41cb8ac3171e0b5431b803b01190e8e1ce80110ee60e62179c2f303590e760be8bbd074628141eb839707390e8e0be8167073b05845c7439b82f22e3a1ccc17d174e2ef41e8817d072e166c5c7439782fa01940b381ad00c228141418295001608c42b9873887230f844574387905635f4470404d84de01342fd437d87ce1dca1b6c1fd0f910d7661580f515c10d4e1b280010df6103435781b2867704dc20980a2863b0c8466d431787a208ac35a411b82363532159c3d105c61b0436682b2834f008c0d343119b6231fa04bc201012d0c0e1d48a84836334d416781b085a714541694301801604fc179c2830e8d0ae61e8875885570d9400a861b0df61adc2248d390365081e1e882068523142c0f841ff8afa0a443c341c188ba)) (q (ReplayFast.packedGroup 6 0x89c3ba82890432081c6258c110c7a3132113c2270572081c25742278566081c14982631b6209a411342b98a36113a159c219040e108a0d0c3d30341076635b81d8852f05341e9822f049a35dc2458a8d08361af42c342959856321c6448c8507b2139a08dca8d02350a2e1af868284d70d9c64542538bba1c4457e41518a0a0cb42c24047840222b40a882530cfa011c6e3425387b208bc34b88ac846b0c341d38dd6846330541b281ed187108b6228835a818b0c7c062422b84da077a113c68718f1087e011850b043d086e63a8c730436139a112cc5518a621f411782010fd502f63078a8d1b720f5c24580bc843719cc518420f8eba2bda0fdc019035507de1e880150165058e0478baa824b058c09241e5815211ca0edc2690e32002a0ebc87d06ce08e20dec03d171506e60f28748831b023c5de417b8a36125a0bbc02d0c56007c09e8501037a060c14580a3046a06e4209415f86ce094a098c50d02321612047c179011d047e3d18418811f023c02e803d02622dec08f8b8a826300f4047805d171606c458883171402057c5d28031157e04c4392415f80ba29a46ed841d0319047e047805d007a04c40b0408f811e0b340d68265023e0aa4140411186260a02047c11103ee2dfc5c78a6d011e07ea088c4dd0222023c03e81608223083c0eb815f0c4604445bb415f811e083c0eb851902ee01f419081db16f2057c0458d1f170218cc5c141778c462df20a5c2d50d9a0112047c1f7041e075c036808f171e2dfc5d7817b01e5023e10d81f7041e023c5bb89fd02ee2e343ae8300811f07dc10d820f022208940b0818f07ae08ac16a83090c6e122c248808f0016052c167822c82f714641b78507067205840bd80110635089610781f704360cf4088c9fb16fa04443ae861b0c1e002c3678a8d196e0f5210dcdab03ad08460a6824c841f075c05880650702084410789fb16ee2dfc585824102be08bc05c8ab902da053416188868423075c0588072841f075c103c54b02a907ee5cd801b02c107de31181d683b700bc2bf40b985a602e20ebc03d039314bc5d3418d80620a4c55f833704c505de0098a6482bf298c2108b788263004c534411f82ce153418982c503a208fa08bc0fd0fca34f433040f9838e0cca02bc05701f104460098a6281f313b41e282110d560bac03d40f7877e075a062c0230c4900f60bc8002800b124466b40038006001401e80c481e300242bf40c586ea153c5d040418a520c2436181fa807b0014001803d17120e3c1ce8b8c807b0014001834300820e0c1e880c507da00f40d8808702d60acc07b822f01e209043d48ab881e3000c0028041018a00f407b83830362021c15980f101f2005c39240f983d610741e88017041e1b4c56280e3158d03de0ce81aa81e32af45bc89ff0f0615d2071c51703910316020800500060c9415981ab029200b40088cbe817f0d941034041808202fc00b80c5010a280a062c161062e2df205fc38f0009027e20d809f083102f63bb808e813f11240ed4041800a000c1c78b98807b03d4002c00500062e841b28375177a186c35b8da5178d001610d8003000a00f41ce83d117362af422887110966335c2ae807d0d7a122c24883a1196e2c3c13887df0de100f601e839d000900f600283d10706000c5cd83b100160ae427186c7197232b41a58041105602fa007c0550d0a1b3c68281f6800b000c007803d013e2ebc0028ac0813f027c00b836503da281418b806516fd027e05e801705fe027a05ec317002e0d9426983e6807b2e6401e806516f100f65cd83170079003e05e8003001e2e6400b836503da1bec3058a03089218b401580f102c22df2007c00f01c60d9400b80311aa20f640b089fa801f038c191805f0056003c008834306ca00c40af86fb0892044414a851301f203dc2e983db018903c614b80f10745038e03280bf80622de205ec0b10c05027e3eb89e3010b0d940f6403d93fe2af41ec83b8800b005c17f400381c600f45c98085176a063404380f51592045c1b98b850006004c53784370952105c5df8449038e0d9c0bb811e80072b2408b848b0c3617e468c83190d9e281c1e583cf079a088c112822707160e84001800514de10dc254841704622efa002cbc700021904305862d132203f43028bbf0a0e0d0420e8819017e02f4226826b0261000e002800302d2027a1b9cac9022e122c1b9801314de10dc20b8d67089217cc50343739592045c24585f9140e0c5e016857e831b06c407141178832106c1d4841d0892206453740e3807a2ef401e86d8807f05b409a403d810a045c5c683d1007a2e3c11e8a65002602ca01ec117010a2e341e8831716ee00f455d845109661af435f86c30d92346c68582b9161a04fc14181a301c600fc388403d822e02145c6831716ee0f441d8800b0572124427186c719ae32e4224834b07c200f4020818d13f90c5e1e88031157612cc35e86c9057211bc5864117822e021418b83b705660dcc11e839914c50dce11e808707a20f8c224841b09160e3436386cf197234141a5861b1ace063c117837287c732ac35e8a8d0d921aec6b3818f045e0d7c09743b7876e021c07a8ac10afe0a4c133802d057a15d450143b786860eda1e1c3d1071a1b1c656824b1a46329a1dbcb7d02be12a419ec39f14d50c5e0d8811685c7004c16f411b996e) (ReplayFast.packedGroup 6 0x4f402a8075051e09c2018c179007616b45ca803105a900ee03285210076023c36c403b82f200fc032800b092202e401d403f804e015409e86ad007d00ee2d68bc7172a1efc126403580ba00f401a8179171500d602e800503c600f45d582410f5a00f402e8bab000a2dec0328ba507ae0fb420480f50362011469487a9162100c63a18ba280130f4c020400580120014311800f807a2802004c0050c4600240e881bc801300241498623000a00f40b18267057a00c455f8bab045e1a34341867f00763414044808d029a0f5c5888063174900260048005001e28144ff805d0ada2802007c009000a003c01a8b9b00ba2e5a022cac300ba2afa01ac00f05260024002803500ba005c02281ad1715011614980050012003c01a8267057a01743418baa806b188c5d3400f800a00f2004c0050a7200f4004803d052615fc1338035002e0af45d58683035a06f2004c623172d0016002830f075e00240e88145001e0a4c13382bd061e09a40048045033a02ea022c0050526099c15e830f04d200242f580bb0752063a007c05d1446286c0fb8a1c80130124004800502460c3c149843f04d2099c22482bd001e04bc00a832f008a2c0c0718b06801f001409180490012003c204808503a2012c1ae801d017d012e5708add047a07ec5254049800a06c400a80050012012421f84490526099c15e812f001e002c0258db11c6605ec37d8c8f06c235e2025c01d0526099c15e863f0c36122c35b8419083a06ca024c04903620012024c00500ba012c1f6830f04d20a4c06a800902d6002c122814d089210040e8808718620f4c00a87b5010601246624087802a157a025c00f0009011605e82628013033c00e800500120e0c0d8808703a20364022804a81b3017430c8685061e146c149826904ce331415e81bf036e088c33d81ef07ae309a067c00500ba002406781d10096048c187851b15d22bdc134844f045e2bd400a818a819f0e0c0d8808700ba0534067851b0526099c15e80d9189a113c00a831081b30f5c36d40cf80ba0a4c0e882451822309c22480151b7203842458302809701740918ade801f03c40a24009800a0174187829303a20ebc1338145057a31b460f868d10fa1a12002c00f009628fc025800f000a002451b839d0096003c3118a30812700746d8404b8096003c002803103a20114571404b8096003c0048005003a024c1e9801d0d11024e644829308de0f6400586a9035a30aa025c00f0a360024002801d09a2188c6338af308de05e463a800b0e4a3082023c055028200fa007c005008a001400e800f008e00240e880ec801f003c02382930afe00d40d68a1a808f001400e80470342012a042c03103a22b92025c005008a001400e8009008e07440428c30808f003c0048005003a0744311821a801f01140024009801e00240028219008a287a007c009000a0074023800f003a0c9c10c8230808f0024002801d0a960864025829302aa099c0238c74809705546104045803a003e14980d88013003c002857f0012024a007c0050526099c15e826304d215fc01a851b0976074400e841f0ad616b466281cb0095001602280051456316c1498015029e06b460a4005819e011400781db145228b401889e508a2001423789ee83b7033c022800f002a00c4237800b08ce31541c98aea82f738cc2af8c54819f011400780cf145600540188aed016208645a28c5b085a3052067c045019e0674149821901b22862067c015001e011414980310432183c1318267196e09a415e8cc5037e0fc411181ef18360e4c56e4045802a011205ec26704d20af42b54045817a003c0e880cf0089053e1338047857a1a0a022c31f008a142c3b44045808a0d4450f404582f6011c237800b0c361b3c022842d1b62326a022cc39185607b40a7804506c2141c479417b8f82134431d82bd0a2e09a414a814f0ad61a0c64d414f987230dc0868c34819f033c007404795c62bfc0238b00821b0d9c0e58232817b07440078293019e02f406c80ed944628741e884e3056502f606780bd0526053a05ec0bd0062146c237844f0016119c6d88252817b00c41598467017a114457040d984c6099c13482bd0175033e1a182930a360c7c2a5810d00120d3413340bd8abe38cc13586fa801f00540078623144e0a4c28d844f035a03b205dcd17198a088c160400f840e05ec05e80bb188a313462383d709c60a2c30586190c36002c0078c108177145c01c80cf006a134405d8aef05260b8205dc035044a186430780bb18c21c9414d80550235033e0678c1503b6186c367815508de153400580d91835076e0678c12817b145c2688289089e153431182b9017a31d46338af318e608bc39281db031502f626880bd15e2083c15940bd844e0c4411786830e4a0af4005805501790ae6610821b983e309c3ae82b282f7081c10d817b095d0a2e622806109c6002a0bdc51d09a205ec62d8aed18a2033c60a872508de0a6a0bdc2b90c36182c3678d05006a0c84381846f05261da40bd800b1aae08041118c530516318215cc3210e061d8c29f422798da18f4635421b8c46089c1628c7118ce0ae410d42c5858a146c2688532858b11bc00585ad18de1c9464142b388de002a113c227184231d463382cd00c20f5c3e0800b15e619ec11182e5075e1362113c293035a107a103c54b0646)))) (q (q (ReplayFast.packedGroup 6 0x21464c8c950c022a82042c59b19362a943008c9e806f002401b8c2b190a321c63381c706ce0e1c6444037801200dc60a8c59188e166c62d4037801200dc61b8c35184203e461c4037801201c40428a9918ea004c01b4085863e00840048071010a325c55281c700261c9c0008a3f0242033c3028b00813f00840648249020635943b98756810305bc15a406f8ffe14b2025c013016d00de014850f0e5d0036014850f021609d413c8007085e10cc0518119001a22ac1de80a6801306c400480710042143c085827504f2001c27680a3025202041ee83bf050900261c7832500ba0024038819b102a03d46928129014603b401b804b0616027c133828300de14340818d6f037e097405585d1034622ac20b867907420d1a037c009015a0c940cd80f500ba01c4692881501da00dc025830b00de112420b841d0156153c5428adf0c62308a055cc111826034c5988add0bb2286204fcd25102a028c094802100e2027c28681030a8a097412d81df0b060f1c2f280f0813f002401080ad064a066c07a805d00e2349440a80ed006e012c051812900de112420b824508360ddc130849b03260f241ee406f80ba0c2c05a806f013e2a1459980e115bd027e02e80e306ca1b0c04f8d0b091617cc05540b598222a0c60b824315b902b6010809b8a12042c13c814480df017450d8a1d01362882031c0210a1e032a004c38f03623494031807103360514004801700de143408181a9043a15140df8ceb04ba22ac2c183a1078e0f0407880b50bca099c14181a308ae19e41a3841680df002400b812f1a4a051440a807101da002400b814b01d201bc08f812280df03d406c80ad0efa14a403781d915f502b64f580ad13cd03a60108d25028a2054094807101da028c080806304c203a4077844900f2105c6ec83770791052e02e824508921aec07140099a4a0514031805d00e200246248a91038e004c3938a27102a03b2004c1e300c634940a280710336205407680d302960a0c07481a5089219e420d8141091600241e18a2c829701741338245057a11240f7871d01c505160108509021609d420541418fb62a4a097c05d0c36058436786b718da351c63f412382c2186c0ec8aa6823f099413482670506045a080c4c5023d03c640b841a81db014c010812903ca028a074c05d01c61b0c29483b30c35038e1a787f30201030e010850f021609d413c81d480c700840d8850f021609e413a8007085e13b403880a3025202041ee83bf00c502a6010850f021609d413c8007085e014c0518129015211cc061806281b327a40048afc819f014c66340cb87be376a04dc3a51bd61ac43598cb90d9215dc527838a80ff005c14c402584fa098c27e8025027a015424f80e9050e0aba038c07100fe03c432f407f80e2086415f8025030209f4131828300fe03640658773019e026c39040cf857e09f413182830a1200942d6809b18f9032e01282bf0a1209f4065844b00fe098c141809b019d032e03f8025057e09f413182830136032a06cc07f004a0afc284807104fa098c14184fb0136032c22580cf00be02f433c8ca7194616b464b40cf858e28ea065c509186a16b43c5407f811a09f409185ad183a0a9c632407181da009415f850d0a1201c403f80cb04fa098c141805d002e026c634873d18f1032e01282bf0a1201c403f827d04c60a0c6a082bd0302026c0658c3518e2112c3b98a3a819716b41bc8c3f0ee6038a04dc737019619e203fc071011a01fc02e809b182101fe038808d057e09f413182831a820af4284807f004a1cdc09186750b5a32dc60e8c4f1a2a1dcc24a407f9892317c02e864e80e303b403f856d00e101fe15f8181011a01fc06780d9025e17c206cc0710686026e13e82630506350415e805b09460094046819b01ea20940b480a3025203bc06c81930cea093c65b81ef01a6014c04d807707ee0f92097c08d06ce071c1198c1a819f0afc284808d182e09f41538c5c80ff0234609827d054e3152038c2bf0a1a04bc0678071028209f4131828300fe31041538ca480ff0e9403f4141857e14242868c9919420e941b2832a80e3033c09782bf0a1201c464640cf819e16b409782bf0a1214340a080718c120a0c0384141992a0e941d640cf8b5a04bc15f85090a1a0094079827d094620940df80cf014504be046827d1a821c6415e81230b5a080c60e8c5704963192091c08d04fa30541538c5a819303242dd8d6501220922079cc2b190e32146448363070d03c613e85cf04c503b61668d4081c7005c68b8229058d036601281a3037e033e10981928197071c1b48172819335947118248817b005c10440bb802e1cba046c08d086e105c1d485cf1bd102360be80c1001e009c04687730391022602c808881572874618853b185902360be80c1007902262a580ca810f014c1df80aa810b143c1e880df0d821b341a5815b1a99020e064826d00f1019e08c82c880cb00bc28c83ab00ce029a02bc50b00ad018e02e837e809700843124049807a058a022c01f08a5010602e8370807f00f45d5403596fe00c618b8004801f00c401a8a0500ba003a01ac539006300d4018818d006a00f40188ba7000a2dfc1cd8065175e03cc01c8bbb007e2e6c1d2814b177900fe0328baf01e6009c5e18bbd0742052a018c031000a1552018c03d006214ba01dcd79078a) (q (ReplayFast.packedGroup 6 0x37c02140e58052143c1e882df00260afc54040dd8052143c03181f100862a041e882e281330d9402e834917e101be05c8ada80970b9c2de40438086012c5ed80dd17e601745f3806f17f5010e0258bdb01ba010c5f9404b81ba2fcc0d880dd17e604a40728b7d14f22fe40258bf71af20d841e2821f003201745f3805703da2f3404180530131039606e8bf300960a7c5fb404380ba2f9c5fd8121025e07f45fd801d0b5a2fcc0d8804302462f3439582cd02ce06b40fa80830506088c0728349068a19ea091c325003a080430d8bf703b2048a097c01d02f21f245e6412d8842374a037cb7d002e04b40378a78825b005c15f850906fa2fd2094c04b05222fda091c0a517e9048656985ad01ea2fca08fc191102604a2062cbfb0b5a06c45f94025804209f40128197093e066415b81288097012c06281f1002629e2062c50f002a2df2025c04b0a1e2df40628186809718640f8804b17ea03de283802301ee13b413980a680971c245fc805d17ce165c0d880c5179a36c41c88b7d0106205402540c5846e031207cc0f917e5044e0898be707ae2fba089c3d907a62fe207ec03d16f503e61d28bfe81e72f745f4836317f903c65ee82cb116e2fca077c27901dd020e03f8474806f00dc0d481031af20f1410e8083072901fe03f80051a4a03be0e681af07e103b602e8ddb0cbe0ddc08983f280ff02d407680b500fe276402e8a0d0732285203fc05d016a283403f8a0b05e2283c11e8a1480ff02d403f80ed871e283a03fc383016a0174506807f016a017441b40e98a1a0afa069c0d31795038e1b2860c8197032c5f440d781ae10640bf841a81c30c1c20b40df81622cba06ec5ad17f5036617a8cb50e25034e004817d1715033e11e81fb1501032e2d68bf08193002426e403f82fa00fc0648009001e16b416c808f178d0326004803f00ba063400482d9001d02ee0be8009039100fe0be80ab0012005c0b0803e816b00240be800e815700240be809b172e00240be81e30005026e0be8009011a012204cc7c903fa01ec0808841105d021607e881080e30f4c36186cf030a1a7a01bc50f0042040c10e83c51af215141154009833600dc286854500120b3410681f9053a055c127823e801300dc04f80370a1a00840d4827904ea019c03880b501320c2c0048205010a00dc0d4821d020614340cd8ceb04ba22ac1d08a710a7d026601b81a904ea09e4010850d00ce02640428037035209d413c821d020602d42868071033633ac12e80ed11560e8405580bb0135026601b81a904ea09e4010850d00ce00dc08180550352087405a850d033633ac12e88ab074204fc14182cf037e00dc03883b1034619e404c80171ad90266366814107120e2c1e5848b025a17340b680991add021605a8037001201c40648205185630e460a808500720e7461040c9816a00dc0d4827504f200842868067001201c412880c8815716b40558161019e3192064c16101962a9205dc35707661df419f40b5853e00de01b8219006e0c8c2a58561016a002403880c9040a034c0b28071006e02c405a80090646152c2b080c9040a034c18581810d4202ec07f819f00b2051c27584f101b229c401083a1046903662c681ff143102ee0108071006e152c1918561016a0324004820501a61a8410280d3083e081419180bb00be331c2d68c3f183a18c457340d3986a30dc60a8c39038e0da43878158817716b4264836b187d02d60048071019202d405d839f006e0c8c2a58561019202d42e385ad019f1c3465140b5806e0c8c2a58561001201c40678aa3016a2a82067c0370646152c2b0800900e209440b080cb992e327c3718c5a8193022401bc0370a9a0b3470f409b802e004c54940378042026c01b404b9a4a03b201bc009009600dc05bc73f185500de01b850f00e200240258205030202dc29f81650b5a1f542e040b7951230dc60a801b1a3d02161858c35095a3052025c0370a1e002403880b70a1e0024038804b010a02ee05d80aa810b3494038808500260a0c30c816104c60b542d682750191012e09f8283010a012c05dc01709e502de05b8c85190e322406e8c50816f094405b8161154902de3f181610d6e326c64f8ccd18b502d655280dd152900de01b8021021500de0388037016e139405b80b5004200dc00480710b5a2a3c5308aad15562aa437380df017619c433a86cd09e61b9465b833f0fda33e205bc013006e00842d680b718661cbc64940b7806e16b400980b5004202dc59f8c43188230fc3f182d70b2e1f5437b83a10662252460e40b78b5a004c010827504f201c405b861901be03260768a46816b008401b8071016a16b454f8055151e2ab4554859b0dce2a6c33a87730236277a05ac037027e0a0c00980851ada071c3b240ab82c21cd2042c013009735b40b081c7056100de0048071004200dc6158a9d0416322201bc04b006e002413a827900e202145448c35187207fc0768a1e810b008413a8279001201c405c80850e5e02dc0768a3e810b004c5518a5b15422a9452686450ee62772025c037001201c401087730dde02146158a9d009628da042c055004204fc14182cf04ea09e409480a3032a06fc12d81a300ee19e41d086cd0716122c17e4037801201c401b8085190a319c0e380f2810b02ac0428c731532180463b40ab951230ec3008c36810b) (ReplayFast.packedGroup 6 0xac0b88bd9009a014e07a8ad08057005401587c91b622b440fe8bed009a014c17b40278a0e2fac2878b7b00261a7453b80270d0e09a4068847b050e34ea023c013026619845bd82690052042a016c03500ba2dea002c02d0009011602d80250e3204fc15480b1059e1514037804509fa143428282810062054c17782ed00ce122c02a806905b60e840ae8047024a01f405a80430f7201cc009404787421c6409f82a905020c4c03780310586018405880470b9e171411d81f309120d841bd857905f601ac67483cb00ea00fc0be808f172501d601880130b5a03c2034c5050ade101c03c40458a8a011419081e8808b0b3c0348719027e0aa409b854500de01d40188061009205f43dc807b04760b0c2e68503008a1d340dc874e80f70aa4088407580ce122c0818d25001215140378719027e0aa4058846f018a0c5417980130f7204c41d0807399a21a52033c54500de1c6409f82a9059e17bc16185fd05021434010810300ce0c54098815d00d213842e781e703e60dec244406f859e129406b85ee80b704fc2e6844e8097002402740378106047401b80f5149100de041800f01aa00dc09581b11a5229440a6801301060f4c1c1805d07da29fc46081eb0b6e16bc2178893056a22fa01bc5070a2629fc3c38a73052e06c4528400f852200dc0078a7e806f0a440418037036203d45288a49052e015c53940378522020c1e9805d0166006401b8048801f020c1e9829f1af2003c1b080191aa100be0f88a7f0052042c0038269083a198200dc05b01f20c14190801b005e338401a801314f60134025401b979e29ec00d804301063004392804a80b72fa453d87510d6e14b4009404b81722b52022cbcb17922b340da8bce8077070c0c4402580b60184012806f0162010c01f80b6804b1c6413b827b014601d401d813d00aa007c0258105090a121c09a816d05b2104c10b825504b20b44039802500de0114030801301fa16b45e78bff17d230040af8bfc8097238c1c1803b0986029c0ae83bf012d011601d80c7027a007c2a0841701d6033201dc05b008a00ec030827b04ee0094263827100ea04dc110403b808a09ec13b8383027a007c01d807b0676012a03dc13d003e10e404380a6809709ec13b843d09e2028c1e4807480770184022827b004a04f402a801f009610f401d808500f601d41104085877e029a025c06f00e600940078383008a09ec13b8269027a015400f84f1087211fc23e8dd702920e841e4813701460a8412d825f05a2012c3438bde8097011420e804b19a101ce1c18025027a007c046805b00c201cc0c1808504d209dc051807507420264022841d098e10f427883c9026e104c00781c306a9026602d8383010a007c09e818304ee028c04c841301690266046818304ee028c03a8217012f04fc063813d003e0984378872d0986039c1e484f11ba901d609e8055003e01d412b8270810b015409e808d010a049c6d084c11c7a127a042c263093e0ab46d0848101ce34ea039c08d007e00940be8b8880df00940bb800480cb013c5e74053878a2f62027c5ad0025012e24588e28027303c0bc8bd700262e1c0278c09009612fc606404b80a6020c025804300ca35d45f84053809e30240098b87002a05e40e08bd6809f004c5c3801500ca2fc4190817917ae145402780830c9208043198c0c809f01945f8804b008614540dd404b80ca2fc4029804f00262e1c00a804b18061d74041802f0642069c5f282dd0f721c5401c8c0c80a701945f8804f00262e1c00a804b18061d74041802f1812014c0328bf10642012c601817917ae004c5c380b9096e2b6c54084bf097a30340368be480cb012c6018013170e019400e835280cb004c5c38be5002a013c0258c030ece010c2a588e7181201941168ada80cb012c0bc8bd700262e1c04b81391819012e02e8bf100262e1c0328be50096033c021406580262e1c00a805d01322fc202fc1ab0085013e597805500262e1c0bc8bd7009e2f9400e80df0086017c60181c50002183c5f886af02360c8404182d9150204ec3ea8c09014a303202fc0df0086004c5c3804f17ca007402e81ab17e1013e02f8bf100262e1c06f8043009e033c601404f87a22cbc0278adb00262e1c228871119ae0064167848b0de22a0202fc023063e2cbc02a8013170e05e45eb857901060054307863d023630340ee8042809f0ec4597401380ca2fc4027804300262f9400b836500de020c02f80731806134c0968adb088e2a02039c215048d01be0328bf100262f941b2801703d9019602780430a960c8c0098be5030205e45eb805d18060e040418241045e03fc0f3856103c230242cb814709e211642d188ff081a022a027c01317ca0194027855917e20c840178ce0809f004c5f2801700ca0e841d28c0d0042014c081821d00ee06fc050831d17e20f441b2804f09d101960098be500ca0e745f840658106004c5f2801700ba300c3ae8b2f03ce0b3c6068d410faa2a02009c01317e2079c0098bf100de037459780c100262fc4014850f00ca01cc021406581aa3034540805d180605e45eb849101ca00bc0e98c090b2e0eac28c806502120fec351808481cb084404140dd81822a040098bf100520c7c0bc8bd70af202c4041804300aa046c0ba401381ba300c0728b2f01822a0400987670112010a072c10f01ca))) (q (q (ReplayFast.packedGroup 6 0x4c2b08bfd0022003405e86f518020da42cb85250b62022a008c17900022ff40588b2717fe1dcc05c81470082300412082a502d62b54278814d0b2e168c44540078002003c0038034801f00fc005c179001e002c0648005009e003e000800b171e00240028bce80170604018817d0007013c00080030086002c600800f17fe05e45e781811aea014c6b280830796052400881cf004a00cc59386a915a90046000800f17fe000c02180950021002e000800b17ba00543d98016802b00040018043001e2ffc00680591aca0eec0098179179e002c5ee81810292151c0e7801f06da01dc048815101e62ff419a8238801700040018043001e014c5ff40038002003c5ff800317ba0c7c009800b001a02940eb8bfc80170004007806d17fd000e0008179179e0c9c00584a3002a00340c0804f000605241b6801b002616e4662882501460eb4000800f17fe0e8400c81cb17f9006e0018015002d0066282859f1155005e006818102920be2005c00107060604007804f17fe0114005800302921ee400d8a70802b013c00a80028023004460140158002003c5ff801300722ff4194808a8023000453d869d17f9003e174800102f20192006c001017600040068031019500360068009004d003600485ad000200145f440078062013a001c69300030e3c0018001000e00f4002800d002a010a006c001000e0132001c0f700050006002800f00ba000401f8bee800300fc009803f00ba00345f680030812001c0168201000201fc31e80930b5600ac2548a76800f02b4001c05d0006004400b803f003200a428780c1000e10740028a7701ea011c5684019802e00fc02e8003003200145f54019802e00fc006805d000600640028bec8033005c0018011000a12fc035401780ba000c0bc800501a50046002801100060184006805d007e2fb400c80170e7a019a00cc05d007e2fbc03f822f02f2090402e81b1071e03d40b58b2307da044c3d48ad08023000c02e81791822003415d8011000a2f2a008c17900ba308c1b4801700120cc41518b8b0dee0a0c337826304d200ea001c00500060064017801d0046019c1e88011020e02a2008c00d17c200440594003803200bc00e80490046000c041822f07b200dc02a8bdf002209fc30d870a80ab05e4120800d00ba00a42878063000e0fb421980d9021623f404085af11f500de0068be100c606c407a805116560a5c56b401980060034024802f007a006410081d718090066011802f006e010c1e8800d007a00641c28c048033008c017803700860f44001800d009200f40d8800b0256015405780190b1235341c6805b04de15aa02dc00d057a09946c1828106260bbc17685a5022a036a02ac01d0006008c017803d02be2f7c11e8a7c806f00740018023005e00dc1c18066806f00f4041822f071e020c006804300e2187436a8be108da00da024c013005f00fc0014023800600740118005007e2f8a013c0050025008e001800d007e00146038c0b004612fc01e402381ea2b64287802e800705e401380490006002402a8023020e00240bc800514e6018c028805787a213ba02ac1790092000c00e8179001200145e44049804e0074002817900aa012405a8bc9010605e402b8a7300320e3c02f405785e20474094405582fa2f52024c17d001a05e45e9810d00cd009e024803d02f205f4013404982f20024013c00517a1007600e839702f200145e88009055600f200ec397003a00fc0028c07071e1724021401d801a05e400e8009004e00146058bd3009201fc00b80bf00cd012667a822f0d7a1c142c94027803a00240068026803b00340bc801d187a00fc013c0051809007601e801d06f9008e0bc8bd5000b15fc18780ef0009003e0bc805d01a5003600680570a1603ec2cc844f03e21514022805d064a01a4080805b1c4a0154146804900860914013800f08ae008c053406b864e05e402e8409171602ac016402782fa015c02e802680d3173471b405b80ae142c0f8800d089e0a04051826504c6174402b844f083603842f283bd0b421602006c00d00af0c9402b872900ae205469280a3023215141928d5f01d2016c00b8009008a01a4035848b093601bc2f282670ba2105c20e80a3020616a41ee406f90020974081406b8b96106a034c04300ce03b202dc05700b60c94394405b8286015c0048bdf00ae00245f1805d17b2143404f804307a2002402e8bd90f2e0afc17940578062017402b805b02fa2f641c7804317c605240d5405b80ae00c40bc805a80af00c402e805701fa05e402e803f0379015e0228057071e002a02bc38f006205f40218325014a007402b81ab06fa301a02bc0f50062010c0bc805d1796015c568807f0e4a2fba00ac015055606ac5f14067891e010a030c17900ba304401f8bd880b72de401f8b8880af017420480010059015602e809a8047008c0434053876a04e2028c009008501360be803c80571a4c008c14905e602745ef82bf04fa004402e8bd9023e064c0df838f00860d9c1198be2804f032c5f7829f16f60f141ac8a7700320ed402180451646015c5e58001141a1c940294001802600040128a7700a60354099804d083a2f640138464800305e45e58015000229dc015826f1c6e0a0c08b8052800305e45e58015064a0b746d8800117da0a445ec805102862faa015ca770202) (ReplayFast.packedGroup 2 0x165c00a8d490d221b441eb853c802b001c0048011000a00a43b980828027001c0448011800a0044003800100121a4a008c0070096000400480110026079c074800d14f61ee407140138002002400980f90002002400a85fb14f500560008009013a1bb45fe40118002002404f8bff00b216ec010854b0646)) (q (ReplayFast.packedGroup 1 0x4406180070022143c15f8001000a001c0048a7b001600345fe801300a2015c600400b802201b4000800b000e0024008800517fe2ff400980511802) (ReplayFast.packedGroup 0 0x1e00140018001000e00140254001800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26286 : (runProg 6 (evenMask 217) (s26286,get4 s26286 0) p26286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h3 h4 h5 h9 h50 h57 h68 h70 h73 h89 h122 h123 h125 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u25 := (R u89 Z1254 89)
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
  have u59 := (R u123 Z2999 123)
  have u61 := (R u125 Z3105 125)
  have u63 := (R u127 Z3211 127)
  have u119 := (R u127 (R u125 (R u123 Z3248 123) 125) 127)
  have u111 := (R u127 (R u125 (R u123 Z3249 123) 125) 127)
  have u95 := (R u127 (R u125 (R u123 Z3250 123) 125) 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s26286 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z5007,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1102,Z7086,Z1102,Z1102⟩,⟨(R u112 Z2071 112),(R Z7614 u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z308,Z5217,Z308,Z308⟩,⟨(R Z1359 u122 122),(R Z7224 u122 122),(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R u112 Z2281 112),(R Z7788 u122 122),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3521⟩,⟨⟨(R u4 Z574 4),Z5603,(R u4 Z574 4),(R u4 Z574 4)⟩,⟨(R u32 Z1578 32),(R Z7379 u119 119),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u113 Z2513 113),Z3818⟩,⟨⟨Z883,Z6350,Z883,Z883⟩,⟨(R Z1870 u68 68),Z7495,(R Z1870 u68 68),(R Z1870 u68 68)⟩,Z2781,Z4850⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z5064,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1143,Z7113,Z1143,Z1143⟩,⟨Z2145,Z7653,Z2145,Z2145⟩,Z3333⟩,⟨⟨Z353,Z5262,Z353,Z353⟩,⟨(R u32 Z1425 32),Z7272,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u125 Z2338 125),(R Z7834 u122 122),(R u125 Z2338 125),(R u125 Z2338 125)⟩,Z3614⟩,⟨⟨Z654,Z6102,Z654,Z654⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7413,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2645,Z3863⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6434 u119 119),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1924,(R Z7527 u119 119),Z1924,Z1924⟩,Z2882,Z4913⟩⟩,⟨⟨⟨(R u4 Z157 4),Z5104,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R Z1200 u95 95) u119 119),(R Z7159 u119 119),(R (R Z1200 u95 95) u119 119),(R (R Z1200 u95 95) u119 119)⟩,⟨(R Z2185 u122 122),(R Z7679 u122 122),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3412⟩,⟨⟨Z497,Z5290,Z497,Z497⟩,⟨(R (R Z1488 u25 25) u61 61),Z7312,(R (R Z1488 u25 25) u61 61),(R (R Z1488 u25 25) u61 61)⟩,(R u112 Z2375 112),Z3649⟩,⟨⟨(R u70 Z705 70),Z6182,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1763,Z7444,Z1763,Z1763⟩,Z2679,Z4172⟩,⟨⟨Z991,Z6578,Z991,Z991⟩,⟨(R u70 Z1966 70),(R Z7554 u122 122),(R u70 Z1966 70),(R u70 Z1966 70)⟩,Z2965,Z4935⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5173,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u89 Z1281 89),(R Z7199 u122 122),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u123 Z2231 123),(R Z7759 u119 119),(R u123 Z2231 123),(R u123 Z2231 123)⟩,Z3460⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5377,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1533 32),Z7335,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2459 48),Z3758⟩,⟨⟨Z748,Z6270,Z748,Z748⟩,⟨Z1818,(R Z7465 u122 122),Z1818,Z1818⟩,(R Z2758 u53 53),Z4758⟩,⟨⟨(R Z1041 u68 68),Z7053,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z2010,Z7592,Z2010,Z2010⟩,(R u127 (R u125 Z3134 125) 127),Z4967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5018,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u70 Z1124 70),(R Z7092 u122 122),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2083,(R Z7620 u122 122),Z2083,Z2083⟩,Z3318⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z5230,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R (R Z1383 u25 25) u59 59),Z7231,(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,⟨Z2292,(R Z7799 u119 119),Z2292,Z2292⟩,Z3528⟩,⟨⟨(R Z613 u68 68),Z5720,(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R u32 Z1629 32),(R Z7389 u122 122),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u113 Z2552 113),Z3824⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z6370,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7502,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z2785,Z4860⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5068,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1160,Z7129,Z1160,Z1160⟩,⟨Z2156,(R Z7657 u122 122),Z2156,Z2156⟩,Z3341⟩,⟨⟨(R u70 Z382 70),Z5266,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u96 Z1440 96),(R Z7280 u122 122),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R Z2343 u111 111),Z3618⟩,⟨⟨(R Z667 u73 73),Z6118,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1723,Z7417,Z1723,Z1723⟩,(R (R Z2652 u50 50) u51 51),Z3874⟩,⟨⟨Z968,Z6466,Z968,Z968⟩,⟨(R Z1946 u6 6),Z7533,(R Z1946 u6 6),(R Z1946 u6 6)⟩,(R (R Z2891 u119 119) u128 128),Z4923⟩⟩,⟨⟨⟨(R u4 Z161 4),Z5127,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u32 Z1218 32),Z7175,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2189,Z7735,Z2189,Z2189⟩,Z3425⟩,⟨⟨Z504,Z5304,Z504,Z504⟩,⟨(R u125 (R u89 Z1499 89) 125),(R Z7316 u119 119),(R u125 (R u89 Z1499 89) 125),(R u125 (R u89 Z1499 89) 125)⟩,(R u112 Z2386 112),Z3665⟩,⟨⟨Z720,Z6202,Z720,Z720⟩,⟨(R (R Z1787 u3 3) u33 33),Z7448,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R u113 Z2714 113),Z4344⟩,⟨⟨(R u4 Z1001 4),Z6606,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1971,Z7568,Z1971,Z1971⟩,(R u123 Z3035 123),Z4940⟩⟩,⟨⟨⟨(R u70 Z283 70),Z5193,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1307,Z7206,Z1307,Z1307⟩,⟨(R u48 Z2243 48),Z7770,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3491⟩,⟨⟨Z546,Z5537,Z546,Z546⟩,⟨(R u96 Z1547 96),Z7353,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u48 Z2471 48),Z3762⟩,⟨⟨(R (R Z773 u95 95) u111 111),Z6294,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R u4 Z1834 4),(R Z7471 u122 122),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2768,Z4766⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z7063,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R Z2027 u111 111) u119 119),Z7598,(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,(R u127 (R u125 Z3146 125) 127),Z4972⟩⟩⟩,⟨⟨⟨⟨Z35,Z5047,Z35,Z35⟩,⟨(R u70 Z1131 70),Z7100,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u57 Z2095 57),Z7643,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3322⟩,⟨⟨Z333,Z5237,Z333,Z333⟩,⟨(R u89 Z1400 89),Z7248,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2313,(R Z7809 u122 122),Z2313,Z2313⟩,Z3534⟩,⟨⟨Z621,Z5744,Z621,Z621⟩,⟨(R u96 Z1648 96),Z7402,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R Z2574 u122 122),Z3829⟩,⟨⟨Z927,(R Z6387 u119 119),Z927,Z927⟩,⟨Z1900,Z7506,Z1900,Z1900⟩,(R (R Z2811 u53 53) u63 63),Z4871⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5075,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1167,Z7138,Z1167,Z1167⟩,⟨Z2166,(R Z7663 u119 119),Z2166,Z2166⟩,Z3359⟩,⟨⟨Z470,Z5271,Z470,Z470⟩,⟨(R u96 Z1450 96),Z7297,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2351 48),Z3633⟩,⟨⟨Z677,Z6138,Z677,Z677⟩,⟨(R (R Z1737 u33 33) u50 50),Z7424,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,Z2670,Z3879⟩,⟨⟨Z981,Z6534,Z981,Z981⟩,⟨(R u70 Z1954 70),Z7540,(R u70 Z1954 70),(R u70 Z1954 70)⟩,(R u57 Z2949 57),Z4927⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z5141,(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,⟨(R u96 Z1235 96),Z7189,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2204,Z7741,Z2204,Z2204⟩,Z3437⟩,⟨⟨(R Z509 u73 73),Z5342,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1519,Z7323,Z1519,Z1519⟩,(R u112 Z2390 112),Z3672⟩,⟨⟨Z737,Z6234,Z737,Z737⟩,⟨Z1796,Z7454,Z1796,Z1796⟩,Z2734,Z4536⟩,⟨⟨Z1019,(R Z6642 u122 122),Z1019,Z1019⟩,⟨Z1989,Z7572,Z1989,Z1989⟩,(R u123 Z3045 123),Z4944⟩⟩,⟨⟨⟨(R u70 Z293 70),Z5198,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R Z1328 u25 25),(R Z7212 u122 122),(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u48 Z2255 48),Z7776,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3498⟩,⟨⟨(R Z559 u73 73),Z5545,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u96 Z1558 96),Z7362,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2481 112),Z3794⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6314,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1852,(R Z7479 u119 119),Z1852,Z1852⟩,Z2773,Z4779⟩,⟨⟨Z1070,Z7074,Z1070,Z1070⟩,⟨(R u48 Z2045 48),(R Z7602 u122 122),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3158,Z4981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5060,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u70 Z1138 70),Z7108,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R (R Z2134 u73 73) u121 121),Z7647,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,Z3326⟩,⟨⟨Z349,Z5248,Z349,Z349⟩,⟨Z1413,Z7258,Z1413,Z1413⟩,⟨Z2326,(R Z7820 u122 122),Z2326,Z2326⟩,Z3589⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5823,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1653 96),Z7406,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u123 (R u113 Z2615 113) 123),Z3854⟩,⟨⟨(R Z934 u81 81),Z6414,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1919,Z7523,Z1919,Z1919⟩,Z2864,Z4905⟩⟩,⟨⟨⟨(R u4 Z152 4),Z5091,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1195 u95 95),Z7146,(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z2177,(R Z7669 u119 119),Z2177,Z2177⟩,Z3392⟩,⟨⟨Z478,Z5280,Z478,Z478⟩,⟨(R u96 Z1457 96),Z7307,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2361 48),Z3642⟩,⟨⟨(R Z695 u6 6),(R Z6154 u119 119),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1759,Z7428,Z1759,Z1759⟩,Z2674,Z4068⟩,⟨⟨(R Z985 u81 81),Z6550,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u70 Z1959 70),Z7546,(R u70 Z1959 70),(R u70 Z1959 70)⟩,(R u57 Z2956 57),Z4931⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z5145,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u96 Z1242 96),Z7194,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u123 Z2223 123),Z7748,(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3452⟩,⟨⟨Z519,Z5373,Z519,Z519⟩,⟨(R u32 Z1523 32),(R Z7328 u119 119),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2406 48),Z3716⟩,⟨⟨Z741,Z6254,Z741,Z741⟩,⟨Z1813,(R Z7458 u122 122),Z1813,Z1813⟩,Z2754,Z4746⟩,⟨⟨Z1037,Z7040,Z1037,Z1037⟩,⟨Z1996,Z7588,Z1996,Z1996⟩,Z3078,Z4948⟩⟩,⟨⟨⟨(R u70 Z297 70),Z5205,(R u70 Z297 70),(R u70 Z297 70)⟩,⟨(R u89 Z1338 89),Z7219,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2273 112),Z7782,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3505⟩,⟨⟨(R Z564 u73 73),Z5562,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u32 Z1573 32),(R Z7367 u122 122),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u113 Z2506 113),Z3810⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6323,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1866 u68 68),Z7491,(R Z1866 u68 68),(R Z1866 u68 68)⟩,Z2777,Z4808⟩,⟨⟨(R Z1093 u81 81),(R Z7079 u122 122),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u112 Z2061 112),(R Z7608 u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z3181 u61 61),Z4992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5014,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1116 u6 6),Z7087,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨(R u112 Z2073 112),(R Z7615 u122 122),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z309,Z5225,Z309,Z309⟩,⟨Z1360,Z7228,Z1360,Z1360⟩,⟨(R u112 Z2285 112),(R (R Z7791 u119 119) u122 122),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3522⟩,⟨⟨Z588,Z5658,Z588,Z588⟩,⟨(R u32 Z1580 32),(R Z7384 u119 119),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R (R u113 (R Z2521 u81 81) 113) u121 121),Z3820⟩,⟨⟨Z894,Z6354,Z894,Z894⟩,⟨Z1871,Z7496,Z1871,Z1871⟩,Z2782,Z4851⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z5065,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1148,(R Z7114 u119 119),Z1148,Z1148⟩,⟨Z2146,Z7654,Z2146,Z2146⟩,Z3335⟩,⟨⟨(R u4 Z359 4),Z5263,(R u4 Z359 4),(R u4 Z359 4)⟩,⟨(R u32 Z1426 32),Z7273,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2339,(R (R Z7837 u119 119) u122 122),Z2339,Z2339⟩,Z3615⟩,⟨⟨Z660,Z6106,Z660,Z660⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7414,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2646,Z3864⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6454,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1927,(R Z7528 u122 122),Z1927,Z1927⟩,(R (R Z2887 u119 119) u128 128),Z4916⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5105,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u32 Z1206 32),(R Z7160 u122 122),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2186 u122 122),(R (R Z7682 u119 119) u122 122),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3417⟩,⟨⟨Z498,Z5293,Z498,Z498⟩,⟨(R (R Z1489 u25 25) u61 61),Z7313,(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,(R u112 Z2376 112),Z3651⟩,⟨⟨(R u70 Z706 70),Z6186,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1765,Z7445,Z1765,Z1765⟩,Z2680,Z4192⟩,⟨⟨(R u4 Z992 4),(R Z6586 u119 119),(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R u70 Z1968 70),(R Z7557 u119 119),(R u70 Z1968 70),(R u70 Z1968 70)⟩,(R u127 (R u123 Z3031 123) 127),Z4937⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5183,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z7202,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u123 Z2235 123),(R Z7760 u122 122),(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3462⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5379,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1534 32),Z7336,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2461 48),Z3759⟩,⟨⟨Z761,Z6274,Z761,Z761⟩,⟨Z1821,Z7468,Z1821,Z1821⟩,(R (R Z2759 u50 50) u53 53),Z4759⟩,⟨⟨Z1042,Z7054,Z1042,Z1042⟩,⟨Z2016,(R Z7593 u119 119),Z2016,Z2016⟩,(R u127 (R u125 Z3135 125) 127),Z4969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5019,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u70 Z1127 70),Z7097,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2084,(R Z7623 u119 119),Z2084,Z2084⟩,Z3319⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z5231,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u89 Z1388 89),Z7233,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2295,(R Z7804 u119 119),Z2295,Z2295⟩,Z3530⟩,⟨⟨(R Z616 u68 68),Z5727,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u32 Z1635 32),Z7398,(R u32 Z1635 32),(R u32 Z1635 32)⟩,(R u113 Z2554 113),Z3825⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z6371,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7503,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z2786,Z4861⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5069,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1161,Z7130,Z1161,Z1161⟩,⟨Z2158,Z7660,Z2158,Z2158⟩,Z3351⟩,⟨⟨(R u70 Z383 70),Z5268,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u96 Z1444 96),(R Z7284 u122 122),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2348,Z3619⟩,⟨⟨(R Z669 u73 73),Z6122,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R (R Z1733 u33 33) u50 50),Z7418,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,Z2661,Z3875⟩,⟨⟨Z970,Z6470,Z970,Z970⟩,⟨(R Z1948 u6 6),(R Z7535 u119 119),(R Z1948 u6 6),(R Z1948 u6 6)⟩,(R Z2892 u128 128),Z4924⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z5133,(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨(R u32 Z1221 32),Z7176,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2193,Z7736,Z2193,Z2193⟩,Z3427⟩,⟨⟨(R Z506 u73 73),Z5305,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u89 Z1509 89),(R Z7317 u122 122),(R u89 Z1509 89),(R u89 Z1509 89)⟩,(R u112 Z2387 112),Z3666⟩,⟨⟨Z724,Z6206,Z724,Z724⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7449 u119 119),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u125 (R u113 Z2724 113) 125),Z4384⟩,⟨⟨(R u4 Z1005 4),(R Z6614 u119 119),(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1977,Z7569,Z1977,Z1977⟩,(R u127 (R u123 Z3042 123) 127),Z4941⟩⟩,⟨⟨⟨(R u70 Z286 70),Z5194,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1323,Z7207,Z1323,Z1323⟩,⟨(R u48 Z2248 48),Z7771,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3493⟩,⟨⟨Z547,Z5542,Z547,Z547⟩,⟨(R u96 Z1548 96),Z7354,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2477 112),Z3763⟩,⟨⟨(R (R Z774 u95 95) u111 111),Z6298,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨Z1845,Z7474,Z1845,Z1845⟩,Z2769,Z4769⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z7064 u119 119),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R Z2028 u111 111) u119 119),Z7599,(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,(R u127 (R u125 Z3147 125) 127),Z4973⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z5057,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u70 Z1133 70),Z7102,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2110,Z7644,Z2110,Z2110⟩,Z3323⟩,⟨⟨Z344,Z5239,Z344,Z344⟩,⟨(R u123 (R u89 Z1401 89) 123),Z7249,(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,⟨(R Z2316 u61 61),(R (R Z7812 u119 119) u122 122),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3564⟩,⟨⟨Z622,Z5745,Z622,Z622⟩,⟨(R u96 Z1649 96),Z7403,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u123 (R u113 Z2603 113) 123),Z3830⟩,⟨⟨(R Z930 u81 81),(R Z6390 u122 122),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1905,(R Z7508 u119 119),Z1905,Z1905⟩,(R (R (R Z2813 u51 51) u53 53) u63 63),Z4878⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5077,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1175,Z7139,Z1175,Z1175⟩,⟨Z2167,(R Z7664 u122 122),Z2167,Z2167⟩,Z3384⟩,⟨⟨Z471,Z5272,Z471,Z471⟩,⟨(R u96 Z1451 96),Z7299,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2352 48),Z3635⟩,⟨⟨Z678,Z6142,Z678,Z678⟩,⟨Z1749,Z7425,Z1749,Z1749⟩,Z2671,Z3881⟩,⟨⟨Z982,Z6538,Z982,Z982⟩,⟨Z1955,Z7541,Z1955,Z1955⟩,(R u57 Z2950 57),Z4928⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z5142,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u96 Z1236 96),Z7190,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2210 u59 59),Z7743,(R Z2210 u59 59),(R Z2210 u59 59)⟩,Z3443⟩,⟨⟨(R Z510 u73 73),Z5345,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u32 Z1520 32),Z7324,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2402 48),Z3675⟩,⟨⟨Z738,Z6238,Z738,Z738⟩,⟨Z1797,Z7455,Z1797,Z1797⟩,Z2748,Z4734⟩,⟨⟨Z1022,(R Z6658 u119 119),Z1022,Z1022⟩,⟨Z1990,Z7573,Z1990,Z1990⟩,(R u123 (R Z3049 u121 121) 123),Z4945⟩⟩,⟨⟨⟨(R u70 Z294 70),Z5199,(R u70 Z294 70),(R u70 Z294 70)⟩,⟨Z1333,Z7215,Z1333,Z1333⟩,⟨(R u48 Z2260 48),Z7777,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3500⟩,⟨⟨(R Z560 u73 73),Z5546,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u96 Z1559 96),Z7363,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2483 112),Z3795⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6318,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1856,(R Z7480 u122 122),Z1856,Z1856⟩,Z2774,Z4782⟩,⟨⟨Z1077,Z7075,Z1077,Z1077⟩,⟨(R u48 Z2048 48),Z7605,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3175,Z4983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5061,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1139,Z7109,Z1139,Z1139⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z7648 u119 119),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,Z3327⟩,⟨⟨Z350,Z5253,Z350,Z350⟩,⟨(R u32 Z1414 32),(R Z7262 u122 122),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u125 Z2327 125),(R Z7823 u119 119),(R u125 Z2327 125),(R u125 Z2327 125)⟩,Z3591⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5887,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1655 96),(R Z7407 u119 119),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u123 (R u113 Z2616 113) 123),Z3859⟩,⟨⟨Z936,Z6418,Z936,Z936⟩,⟨Z1920,Z7524,Z1920,Z1920⟩,Z2866,Z4907⟩⟩,⟨⟨⟨(R u4 Z153 4),Z5097,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R (R Z1196 u95 95) u119 119),Z7152,(R (R Z1196 u95 95) u119 119),(R (R Z1196 u95 95) u119 119)⟩,⟨Z2180,(R Z7670 u122 122),Z2180,Z2180⟩,Z3395⟩,⟨⟨(R Z480 u9 9),Z5287,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u96 Z1458 96),Z7308,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2362 48),Z3644⟩,⟨⟨(R Z697 u6 6),Z6170,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1760,Z7429,Z1760,Z1760⟩,Z2675,Z4084⟩,⟨⟨(R Z986 u81 81),(R Z6554 u119 119),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u70 Z1960 70),Z7547,(R u70 Z1960 70),(R u70 Z1960 70)⟩,Z2958,Z4932⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5146,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1244 96),Z7195,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2224,(R Z7750 u119 119),Z2224,Z2224⟩,Z3454⟩,⟨⟨Z522,Z5374,Z522,Z522⟩,⟨(R u32 Z1530 32),(R Z7329 u122 122),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u48 Z2410 48),Z3733⟩,⟨⟨Z742,Z6258,Z742,Z742⟩,⟨Z1814,Z7461,Z1814,Z1814⟩,(R (R Z2755 u50 50) u53 53),Z4751⟩,⟨⟨(R Z1038 u68 68),Z7043,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1997,Z7589,Z1997,Z1997⟩,(R u123 Z3086 123),Z4949⟩⟩,⟨⟨⟨(R u70 Z298 70),Z5211,(R u70 Z298 70),(R u70 Z298 70)⟩,⟨(R u89 Z1339 89),Z7220,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u112 Z2275 112),(R Z7783 u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3506⟩,⟨⟨Z565,Z5563,Z565,Z565⟩,⟨(R u32 Z1574 32),Z7371,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u113 Z2507 113),Z3813⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6330,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1867 u68 68),Z7492,(R Z1867 u68 68),(R Z1867 u68 68)⟩,Z2778,Z4816⟩,⟨⟨(R Z1094 u81 81),Z7082,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u112 Z2064 112),(R Z7609 u122 122),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z3182 u61 61),Z4994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5015,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1119 u6 6),Z7088,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R u112 Z2074 112),Z7618,(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z310,Z5227,Z310,Z310⟩,⟨Z1368,Z7229,Z1368,Z1368⟩,⟨(R u112 Z2286 112),Z7797,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3524⟩,⟨⟨Z595,Z5666,Z595,Z595⟩,⟨(R u32 Z1627 32),(R Z7385 u122 122),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u113 Z2549 113),Z3821⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z6362,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1873,(R Z7497 u119 119),Z1873,Z1873⟩,Z2783,Z4852⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5066,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1149,(R Z7115 u122 122),Z1149,Z1149⟩,⟨Z2150,Z7655,Z2150,Z2150⟩,Z3337⟩,⟨⟨(R u4 Z360 4),Z5264,(R u4 Z360 4),(R u4 Z360 4)⟩,⟨(R u32 Z1430 32),(R Z7274 u119 119),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u125 Z2340 125),(R (R Z7843 u119 119) u122 122),(R u125 Z2340 125),(R u125 Z2340 125)⟩,Z3616⟩,⟨⟨(R Z665 u73 73),Z6110,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7415,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z2649 u50 50) u51 51),Z3866⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6458,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1930,Z7531,Z1930,Z1930⟩,(R (R Z2888 u119 119) u128 128),Z4921⟩⟩,⟨⟨⟨(R u4 Z159 4),Z5107,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R u32 Z1209 32),(R Z7164 u122 122),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2187 u122 122),Z7733,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3420⟩,⟨⟨Z499,Z5298,Z499,Z499⟩,⟨(R u89 Z1497 89),Z7314,(R u89 Z1497 89),(R u89 Z1497 89)⟩,(R u112 Z2378 112),Z3661⟩,⟨⟨(R u70 Z714 70),Z6194,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1770,Z7446,Z1770,Z1770⟩,(R u125 (R u113 Z2712 113) 125),Z4212⟩,⟨⟨Z993,(R Z6590 u122 122),Z993,Z993⟩,⟨(R u70 Z1969 70),(R Z7558 u122 122),(R u70 Z1969 70),(R u70 Z1969 70)⟩,(R u127 (R u123 Z3032 123) 127),Z4938⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5184,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z7203,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2237 u111 111),(R (R Z7763 u119 119) u122 122),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3488⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5459,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1535 32),(R Z7339 u119 119),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2463 48),Z3760⟩,⟨⟨(R Z771 u95 95),(R Z6278 u119 119),(R Z771 u95 95),(R Z771 u95 95)⟩,⟨(R u4 Z1822 4),Z7469,(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2763,Z4760⟩,⟨⟨Z1044,Z7058,Z1044,Z1044⟩,⟨(R (R Z2024 u111 111) u119 119),(R Z7594 u122 122),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,(R u125 Z3141 125),Z4970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5033,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1128,Z7098,Z1128,Z1128⟩,⟨(R u57 Z2086 57),(R Z7624 u122 122),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3320⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5233,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u123 (R u89 Z1390 89) 123),(R Z7234 u119 119),(R u123 (R u89 Z1390 89) 123),(R u123 (R u89 Z1390 89) 123)⟩,⟨Z2308,(R Z7805 u122 122),Z2308,Z2308⟩,Z3531⟩,⟨⟨(R Z617 u68 68),Z5733,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u32 Z1636 32),Z7399,(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u113 Z2555 113),Z3827⟩,⟨⟨Z920,Z6378,Z920,Z920⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7504,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R (R (R Z2808 u51 51) u53 53) u63 63),Z4862⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5070,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1162,(R Z7133 u119 119),Z1162,Z1162⟩,⟨Z2162,Z7661,Z2162,Z2162⟩,Z3352⟩,⟨⟨(R Z404 u68 68),Z5269,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u96 Z1445 96),(R (R Z7287 u119 119) u122 122),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2349 48),Z3620⟩,⟨⟨(R Z670 u73 73),Z6130,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z7419 u119 119),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,Z2664,Z3877⟩,⟨⟨Z972,(R Z6478 u119 119),Z972,Z972⟩,⟨(R Z1950 u6 6),(R Z7536 u122 122),(R Z1950 u6 6),(R Z1950 u6 6)⟩,(R u57 (R u49 Z2901 49) 57),Z4925⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z5138,(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R u96 Z1229 96),Z7181,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2198,(R Z7737 u119 119),Z2198,Z2198⟩,Z3433⟩,⟨⟨(R Z507 u73 73),Z5308,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u125 (R u89 Z1510 89) 125),Z7320,(R u125 (R u89 Z1510 89) 125),(R u125 (R u89 Z1510 89) 125)⟩,(R u112 Z2388 112),Z3668⟩,⟨⟨Z735,Z6210,Z735,Z735⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7450 u122 122),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u125 (R u113 Z2725 113) 125),Z4396⟩,⟨⟨Z1016,(R Z6618 u122 122),Z1016,Z1016⟩,⟨Z1978,Z7570,Z1978,Z1978⟩,(R u127 (R u123 Z3043 123) 127),Z4942⟩⟩,⟨⟨⟨(R u70 Z291 70),Z5195,(R u70 Z291 70),(R u70 Z291 70)⟩,⟨Z1325,Z7208,Z1325,Z1325⟩,⟨(R u48 Z2249 48),(R Z7772 u119 119),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3495⟩,⟨⟨Z555,Z5543,Z555,Z555⟩,⟨(R u96 Z1556 96),Z7355,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2478 112),Z3764⟩,⟨⟨(R (R Z775 u95 95) u111 111),Z6302,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨Z1846,(R Z7475 u119 119),Z1846,Z1846⟩,Z2770,Z4773⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z7068,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R Z2029 u111 111) u119 119),Z7600,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,(R u125 Z3151 125),Z4974⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5058,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1134,(R Z7103 u119 119),Z1134,Z1134⟩,⟨(R Z2130 u121 121),Z7645,(R Z2130 u121 121),(R Z2130 u121 121)⟩,Z3324⟩,⟨⟨Z347,Z5242,Z347,Z347⟩,⟨(R u123 (R u89 Z1402 89) 123),Z7250,(R u123 (R u89 Z1402 89) 123),(R u123 (R u89 Z1402 89) 123)⟩,⟨(R Z2318 u61 61),Z7818,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3566⟩,⟨⟨Z628,Z5764,Z628,Z628⟩,⟨(R u96 Z1650 96),Z7404,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u113 Z2604 113),Z3831⟩,⟨⟨(R Z932 u81 81),Z6402,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1912,(R Z7509 u122 122),Z1912,Z1912⟩,Z2840,Z4889⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5078,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1180,Z7140,Z1180,Z1180⟩,⟨Z2169,Z7667,Z2169,Z2169⟩,Z3385⟩,⟨⟨Z472,Z5274,Z472,Z472⟩,⟨(R u96 Z1452 96),Z7302,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2359 48),Z3639⟩,⟨⟨(R Z692 u6 6),Z6146,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1750,Z7426,Z1750,Z1750⟩,Z2672,Z4056⟩,⟨⟨(R Z983 u81 81),Z6542,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1956,(R Z7542 u119 119),Z1956,Z1956⟩,(R u57 Z2952 57),Z4929⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z5143,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u96 Z1238 96),Z7192,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2217,(R Z7744 u119 119),Z2217,Z2217⟩,Z3446⟩,⟨⟨Z512,Z5363,Z512,Z512⟩,⟨(R u32 Z1521 32),Z7325,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u48 Z2403 48),Z3677⟩,⟨⟨Z739,Z6242,Z739,Z739⟩,⟨Z1798,Z7456,Z1798,Z1798⟩,Z2749,Z4740⟩,⟨⟨Z1028,(R Z6662 u122 122),Z1028,Z1028⟩,⟨Z1992,(R Z7574 u119 119),Z1992,Z1992⟩,(R Z3075 u59 59),Z4946⟩⟩,⟨⟨⟨(R u70 Z295 70),Z5201,(R u70 Z295 70),(R u70 Z295 70)⟩,⟨(R u89 Z1335 89),Z7217,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2261 48),(R Z7778 u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3501⟩,⟨⟨(R Z561 u73 73),Z5548,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1560 96),Z7365,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2485 112),Z3799⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6321,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1858,(R (R Z7483 u119 119) u122 122),Z1858,Z1858⟩,Z2775,Z4789⟩,⟨⟨(R Z1090 u81 81),Z7077,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u48 Z2050 48),Z7606,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3176,Z4984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5062,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u70 Z1140 70),Z7110,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2136,(R Z7649 u122 122),Z2136,Z2136⟩,Z3328⟩,⟨⟨Z351,Z5258,Z351,Z351⟩,⟨(R u32 Z1419 32),Z7265,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2328,(R Z7824 u122 122),Z2328,Z2328⟩,Z3596⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5895,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R u96 (R Z1658 u95 95) 96) u128 128),(R Z7408 u122 122),(R (R u96 (R Z1658 u95 95) 96) u128 128),(R (R u96 (R Z1658 u95 95) 96) u128 128)⟩,(R u113 Z2617 113),Z3860⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z6422,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1922,Z7525,Z1922,Z1922⟩,Z2878,Z4910⟩⟩,⟨⟨⟨(R u4 Z154 4),Z5098,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R Z1198 u95 95) u119 119),Z7153,(R (R Z1198 u95 95) u119 119),(R (R Z1198 u95 95) u119 119)⟩,⟨(R Z2183 u122 122),Z7673,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3397⟩,⟨⟨(R Z481 u9 9),Z5288,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨Z1466,Z7310,Z1466,Z1466⟩,(R u48 Z2363 48),Z3645⟩,⟨⟨(R u70 Z702 70),Z6174,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1761,(R Z7430 u119 119),Z1761,Z1761⟩,Z2677,Z4124⟩,⟨⟨(R Z988 u81 81),(R Z6558 u122 122),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1962,(R Z7548 u119 119),Z1962,Z1962⟩,Z2959,Z4933⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5152,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u96 Z1245 96),Z7196,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u123 Z2229 123),(R Z7755 u119 119),(R u123 Z2229 123),(R u123 Z2229 123)⟩,Z3455⟩,⟨⟨Z531,Z5375,Z531,Z531⟩,⟨(R u32 Z1531 32),Z7333,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u48 Z2456 48),Z3741⟩,⟨⟨Z746,Z6262,Z746,Z746⟩,⟨Z1815,Z7462,Z1815,Z1815⟩,(R (R Z2756 u50 50) u53 53),Z4753⟩,⟨⟨(R Z1039 u68 68),Z7046,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z2004,Z7590,Z2004,Z2004⟩,(R (R Z3104 u122 122) u128 128),Z4956⟩⟩,⟨⟨⟨(R u70 Z299 70),Z5212,(R u70 Z299 70),(R u70 Z299 70)⟩,⟨(R u89 Z1341 89),Z7221,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u112 Z2279 112),(R Z7784 u122 122),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3517⟩,⟨⟨(R u4 Z567 4),Z5564,(R u4 Z567 4),(R u4 Z567 4)⟩,⟨(R u32 Z1575 32),Z7372,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u113 Z2509 113),Z3816⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6334 u119 119),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1868 u68 68),Z7493,(R Z1868 u68 68),(R Z1868 u68 68)⟩,Z2779,Z4818⟩,⟨⟨Z1095,Z7083,Z1095,Z1095⟩,⟨(R u112 Z2065 112),Z7612,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u125 Z3193 125),Z5002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5016,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1121 u6 6),(R Z7091 u119 119),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R u112 Z2076 112),(R Z7619 u119 119),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3317⟩,⟨⟨Z320,Z5228,Z320,Z320⟩,⟨Z1377,Z7230,Z1377,Z1377⟩,⟨(R u112 Z2287 112),Z7798,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3525⟩,⟨⟨(R Z612 u68 68),Z5712,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u32 Z1628 32),(R Z7388 u119 119),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u113 Z2551 113),Z3823⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z6366,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z7498 u122 122),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,Z2784,Z4854⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5067,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1159,Z7128,Z1159,Z1159⟩,⟨Z2153,(R Z7656 u119 119),Z2153,Z2153⟩,Z3339⟩,⟨⟨(R Z377 u6 6),Z5265,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u32 Z1432 32),(R Z7279 u119 119),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u125 Z2341 125),Z3617⟩,⟨⟨(R Z666 u73 73),Z6114,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1712,Z7416,Z1712,Z1712⟩,(R (R Z2651 u50 50) u51 51),Z3868⟩,⟨⟨Z967,Z6462,Z967,Z967⟩,⟨Z1932,Z7532,Z1932,Z1932⟩,(R (R Z2890 u119 119) u128 128),Z4922⟩⟩,⟨⟨⟨(R u4 Z160 4),Z5116,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u32 Z1215 32),(R (R Z7167 u119 119) u122 122),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2188 u122 122),Z7734,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3424⟩,⟨⟨Z501,Z5303,Z501,Z501⟩,⟨(R u89 Z1498 89),Z7315,(R u89 Z1498 89),(R u89 Z1498 89)⟩,(R u112 Z2385 112),Z3663⟩,⟨⟨(R u70 Z715 70),Z6198,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R (R Z1786 u33 33) u51 51),Z7447,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R u113 Z2713 113),Z4236⟩,⟨⟨(R u4 Z999 4),Z6602,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R u70 Z1970 70),(R (R Z7561 u119 119) u122 122),(R u70 Z1970 70),(R u70 Z1970 70)⟩,(R u123 Z3034 123),Z4939⟩⟩,⟨⟨⟨(R u70 Z282 70),Z5185,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z7205,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2242,Z7769,Z2242,Z2242⟩,Z3489⟩,⟨⟨Z544,Z5511,Z544,Z544⟩,⟨(R u96 Z1546 96),(R Z7340 u122 122),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2466 48),Z3761⟩,⟨⟨(R Z772 u111 111),(R Z6282 u122 122),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u4 Z1828 4),(R Z7470 u119 119),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2764,Z4763⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z7062,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R Z2025 u111 111),Z7597,(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u127 (R u125 Z3145 125) 127),Z4971⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z5042,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R u70 Z1129 70),Z7099,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨(R u57 Z2089 57),(R (R Z7627 u119 119) u122 122),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3321⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5236,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u123 Z1395 123),(R Z7235 u122 122),(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2310,(R Z7808 u119 119),Z2310,Z2310⟩,Z3533⟩,⟨⟨Z618,Z5743,Z618,Z618⟩,⟨(R u32 Z1642 32),Z7401,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u113 Z2558 113),Z3828⟩,⟨⟨Z922,(R Z6386 u119 119),Z922,Z922⟩,⟨Z1899,Z7505,Z1899,Z1899⟩,(R (R Z2810 u51 51) u53 53),Z4863⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5071,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1164,(R Z7134 u122 122),Z1164,Z1164⟩,⟨Z2164,Z7662,Z2164,Z2164⟩,Z3357⟩,⟨⟨Z459,Z5270,Z459,Z459⟩,⟨(R u96 Z1446 96),Z7293,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2350 48),Z3632⟩,⟨⟨Z671,Z6134,Z671,Z671⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z7420 u122 122),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,Z2668,Z3878⟩,⟨⟨Z979,(R Z6482 u122 122),Z979,Z979⟩,⟨Z1951,Z7539,Z1951,Z1951⟩,(R u57 Z2947 57),Z4926⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z5139,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u96 Z1232 96),Z7188,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2202,(R Z7738 u122 122),Z2202,Z2202⟩,Z3434⟩,⟨⟨(R Z508 u73 73),Z5332,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u125 (R u89 Z1511 89) 125),Z7322,(R u125 (R u89 Z1511 89) 125),(R u125 (R u89 Z1511 89) 125)⟩,(R u112 Z2389 112),Z3670⟩,⟨⟨Z736,(R Z6218 u119 119),Z736,Z736⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7453,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u113 Z2726 113),Z4528⟩,⟨⟨Z1017,(R Z6638 u119 119),Z1017,Z1017⟩,⟨Z1988,Z7571,Z1988,Z1988⟩,(R u127 (R u123 Z3044 123) 127),Z4943⟩⟩,⟨⟨⟨(R u70 Z292 70),Z5197,(R u70 Z292 70),(R u70 Z292 70)⟩,⟨Z1327,(R Z7211 u119 119),Z1327,Z1327⟩,⟨(R u48 Z2254 48),(R Z7773 u122 122),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3496⟩,⟨⟨Z557,Z5544,Z557,Z557⟩,⟨(R u96 Z1557 96),Z7357,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2480 112),Z3793⟩,⟨⟨Z777,Z6310,Z777,Z777⟩,⟨Z1847,(R Z7476 u122 122),Z1847,Z1847⟩,Z2772,Z4774⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z7072,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u48 Z2035 48),(R Z7601 u119 119),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u125 (R Z3156 u121 121) 125),Z4976⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5059,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u70 Z1137 70),(R Z7104 u122 122),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R (R Z2133 u73 73) u121 121),Z7646,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,Z3325⟩,⟨⟨Z348,Z5247,Z348,Z348⟩,⟨(R u123 Z1406 123),(R Z7254 u122 122),(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R Z2319 u61 61),(R Z7819 u119 119),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3572⟩,⟨⟨Z634,Z5774,Z634,Z634⟩,⟨(R u96 Z1652 96),Z7405,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2605 113),Z3832⟩,⟨⟨(R Z933 u81 81),Z6410,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1918,Z7522,Z1918,Z1918⟩,Z2841,Z4904⟩⟩,⟨⟨⟨(R Z139 u68 68),Z5083,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1186,Z7145,Z1186,Z1186⟩,⟨Z2171,Z7668,Z2171,Z2171⟩,Z3388⟩,⟨⟨Z475,Z5275,Z475,Z475⟩,⟨(R u96 Z1456 96),(R Z7303 u119 119),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2360 48),Z3641⟩,⟨⟨(R Z693 u6 6),Z6150,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1755,Z7427,Z1755,Z1755⟩,Z2673,Z4060⟩,⟨⟨(R Z984 u81 81),Z6546,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u70 Z1957 70),(R Z7543 u122 122),(R u70 Z1957 70),(R u70 Z1957 70)⟩,(R u57 Z2953 57),Z4930⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z5144,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u96 Z1241 96),Z7193,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u123 Z2218 123),(R Z7745 u122 122),(R u123 Z2218 123),(R u123 Z2218 123)⟩,Z3451⟩,⟨⟨Z518,Z5368,Z518,Z518⟩,⟨(R u32 Z1522 32),Z7327,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u48 Z2405 48),Z3708⟩,⟨⟨Z740,Z6246,Z740,Z740⟩,⟨Z1812,(R Z7457 u119 119),Z1812,Z1812⟩,Z2750,Z4741⟩,⟨⟨(R Z1036 u68 68),Z7039,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1993,(R Z7575 u122 122),Z1993,Z1993⟩,(R Z3077 u59 59),Z4947⟩⟩,⟨⟨⟨(R u70 Z296 70),Z5203,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R u89 Z1336 89),Z7218,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u112 Z2269 112),(R Z7779 u122 122),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3503⟩,⟨⟨(R Z562 u73 73),Z5561,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u96 Z1561 96),(R Z7366 u119 119),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R (R u112 (R Z2487 u111 111) 112) u128 128),Z3800⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6322,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1865,Z7489,Z1865,Z1865⟩,Z2776,Z4802⟩,⟨⟨(R Z1091 u81 81),(R Z7078 u119 119),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u112 Z2058 112),Z7607,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z3180 u61 61),Z4989⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z5063,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1141 70),Z7111,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z2144,Z7652,Z2144,Z2144⟩,Z3331⟩,⟨⟨Z352,Z5260,Z352,Z352⟩,⟨(R u32 Z1424 32),(R Z7269 u122 122),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u125 Z2329 125),(R (R Z7827 u119 119) u122 122),(R u125 Z2329 125),(R u125 Z2329 125)⟩,Z3613⟩,⟨⟨Z653,(R Z5943 u122 122),Z653,Z653⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7411,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2628,Z3861⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z6426,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1923,Z7526,Z1923,Z1923⟩,Z2879,Z4911⟩⟩,⟨⟨⟨(R u4 Z155 4),Z5100,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R (R Z1199 u95 95) u119 119),(R Z7154 u119 119),(R (R Z1199 u95 95) u119 119),(R (R Z1199 u95 95) u119 119)⟩,⟨Z2184,(R Z7675 u122 122),Z2184,Z2184⟩,Z3399⟩,⟨⟨(R Z483 u9 9),Z5289,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1480,Z7311,Z1480,Z1480⟩,(R u48 Z2364 48),Z3647⟩,⟨⟨Z703,Z6178,Z703,Z703⟩,⟨Z1762,(R Z7431 u122 122),Z1762,Z1762⟩,Z2678,Z4148⟩,⟨⟨Z989,Z6570,Z989,Z989⟩,⟨(R u70 Z1963 70),(R Z7553 u119 119),(R u70 Z1963 70),(R u70 Z1963 70)⟩,Z2962,Z4934⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5160,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1247 96),(R Z7198 u119 119),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2230,(R Z7756 u122 122),Z2230,Z2230⟩,Z3456⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5376,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1532 32),Z7334,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2458 48),Z3756⟩,⟨⟨Z747,Z6266,Z747,Z747⟩,⟨Z1817,(R Z7464 u119 119),Z1817,Z1817⟩,(R (R Z2757 u50 50) u53 53),Z4757⟩,⟨⟨(R Z1040 u68 68),(R Z7050 u122 122),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z2007,Z7591,Z2007,Z2007⟩,(R u127 (R u125 Z3133 125) 127),Z4966⟩⟩,⟨⟨⟨Z300,Z5214,Z300,Z300⟩,⟨Z1350,(R Z7223 u119 119),Z1350,Z1350⟩,⟨(R u112 Z2280 112),(R Z7787 u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3519⟩,⟨⟨(R u4 Z573 4),Z5573,(R u4 Z573 4),(R u4 Z573 4)⟩,⟨(R u32 Z1577 32),Z7378,(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u113 Z2511 113),Z3817⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6338 u122 122),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1869 u68 68),Z7494,(R Z1869 u68 68),(R Z1869 u68 68)⟩,Z2780,Z4821⟩,⟨⟨Z1100,Z7085,Z1100,Z1100⟩,⟨(R u112 Z2067 112),Z7613,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z3210 u122 122) u128 128),Z5004⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26286 ok26286)
