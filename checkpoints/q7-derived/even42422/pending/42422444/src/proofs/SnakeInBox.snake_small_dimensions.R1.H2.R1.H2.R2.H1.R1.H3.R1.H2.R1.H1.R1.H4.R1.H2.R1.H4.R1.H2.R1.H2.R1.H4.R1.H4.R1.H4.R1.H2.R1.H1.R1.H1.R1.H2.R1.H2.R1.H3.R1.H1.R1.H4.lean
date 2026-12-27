import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s25278 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424633) (lf 90117) (lf 90117)) (node (lf 65424633258007) (lf 9298086841542593069086) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973401673) (lf 141300800765990) (lf 5973401673) (lf 5973401673)) (node (lf 140204444672215) (lf 111063828348996) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 936845490254913676) (lf 927843783054745658) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12684992669) (lf 8855364991469339918380) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 738667307118805004) (lf 14832738461) (lf 14832738461)) (lf 115457138711704186097745982)) (node (node (lf 104464343359642) (lf 7895918115857467949080) (lf 104464343359642) (lf 104464343359642)) (node (lf 125358017413317) (lf 9298239977124063477814) (lf 125358017413317) (lf 125358017413317)) (node (lf 1876133) (lf 11945787406) (lf 1876133) (lf 1876133)) (lf 3277083)) (node (node (lf 3288719399) (lf 7600896313666168111132) (lf 3288719399) (lf 3288719399)) (node (lf 5436448841) (lf 738678858970333196) (lf 5436448841) (lf 5436448841)) (node (lf 132507192058031) (lf 9224173762259030786074) (lf 132507192058031) (lf 132507192058031)) (lf 3195211))) (node (node (node (lf 109962438312080) (lf 3473789) (lf 109962438312080) (lf 109962438312080)) (node (lf 8120639529) (lf 9372062969021915398174) (lf 8120639529) (lf 8120639529)) (node (lf 16711885001) (lf 1125997774183022642) (lf 16711885001) (lf 16711885001)) (node (lf 2039929) (lf 127557442535506) (lf 2039929) (lf 2039929))) (node (node (lf 1253401) (lf 1144034160575987779) (lf 1253401) (lf 1253401)) (node (lf 17114325179) (lf 9150422825756193669166) (lf 17114325179) (lf 17114325179)) (node (lf 14967070879) (lf 7453223273088327909388) (lf 14967070879) (lf 14967070879)) (lf 1056889)) (node (node (lf 29140078338053) (lf 9298122867041077215256) (lf 29140078338053) (lf 29140078338053)) (node (lf 12175256454401242972170) (lf 9371864833728054919240) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 136904835915945) (lf 1098989367538040846) (lf 136904835915945) (lf 136904835915945)) (lf 3326245)) (node (node (lf 3288719377) (lf 8043744272225569259548) (lf 3288719377) (lf 3288719377)) (node (lf 50033618231379) (lf 2105358) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194345) (lf 945846087204519972) (lf 16175194345) (lf 16175194345)) (lf 3195219))) (node (node (node (lf 42333143965709) (lf 783709902542848024) (lf 42333143965709) (lf 42333143965709)) (node (lf 8254873651) (lf 8043618178033072422952) (lf 8254873651) (lf 8254873651)) (node (lf 138003542139035) (lf 17248878696) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727731871803) (lf 9224416983027188301898) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10404369013426501148682) (lf 7822131135164449013776) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 401441) (lf 9150548926545760272430) (lf 401441) (lf 401441)) (node (lf 1056849) (lf 111060070252556) (lf 1056849) (lf 1056849)) (lf 3326211)) (node (node (lf 1384489) (lf 8855148809891132719132) (lf 1384489) (lf 1384489)) (node (lf 13758980293) (lf 9371909873022863589454) (lf 13758980293) (lf 13758980293)) (node (lf 16040943819) (lf 945853783786012694) (lf 16040943819) (lf 16040943819)) (lf 3457325)) (node (node (lf 1466419) (lf 9297915704756752678942) (lf 1466419) (lf 1466419)) (node (lf 12544200349672429731908) (lf 738678859909857306) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 9224480056519836713138) (lf 11945787430) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3440993))) (node (node (node (lf 918828892453732493) (lf 1116979577060089886) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1548349) (lf 9298113868637915480104) (lf 1548349) (lf 1548349)) (node (lf 6241869901) (lf 1157555961688080488) (lf 6241869901) (lf 6241869901)) (lf 2072701)) (node (node (lf 10537361549) (lf 9371864802941729341456) (lf 10537361549) (lf 10537361549)) (node (lf 2105521) (lf 9150422830154240180278) (lf 2105521) (lf 2105521)) (node (lf 1712289) (lf 84664140349454) (lf 1712289) (lf 1712289)) (lf 3440913)) (node (node (lf 163831125229612) (lf 7600842270470639566876) (lf 163831125229612) (lf 163831125229612)) (node (lf 100949364644900102929465358) (lf 9372026973210245202010) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980222125) (lf 1126015363751493654) (lf 16980222125) (lf 16980222125)) (lf 3440961)) (node (node (lf 11363716799950966136868) (lf 9297978755151535980574) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 9003002018649834406084) (lf 1125988427864424474) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298276040563618382004) (lf 9224254840246463135794) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 3375473)))) (node (node (node (node (lf 4630618117) (lf 3539321) (lf 4630618117) (lf 4630618117)) (node (lf 104465954169010) (lf 8855392005370522796062) (lf 104465954169010) (lf 104465954169010)) (node (lf 8120901717) (lf 141303619682342) (lf 8120901717) (lf 8120901717)) (node (lf 136905775308983) (lf 134153572876356) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14295670941) (lf 1135009369000796218) (lf 14295670941) (lf 14295670941)) (node (lf 4228341815) (lf 9372026947921477763116) (lf 4228341815) (lf 4228341815)) (node (lf 6376087631) (lf 945832893064855564) (lf 6376087631) (lf 6376087631)) (lf 140204578889919)) (node (node (lf 122058542678175) (lf 7895981166252251250712) (lf 122058542678175) (lf 122058542678175)) (node (lf 12101532535098593321028) (lf 9372080996614564446262) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 16040927463) (lf 1107983372787269646) (lf 16040927463) (lf 16040927463)) (lf 3391773)) (node (node (lf 7449600047) (lf 9297996768450533867548) (lf 7449600047) (lf 7449600047)) (node (lf 5436416017) (lf 1157532865769537548) (lf 5436416017) (lf 5436416017)) (node (lf 140203773485263) (lf 115459056353306) (lf 140203773485263) (lf 140203773485263)) (lf 3342667))) (node (node (node (lf 5033271307) (lf 3383707) (lf 5033271307) (lf 5033271307)) (node (lf 12416639129) (lf 7600842277067709333544) (lf 12416639129) (lf 12416639129)) (node (lf 51133398278171) (lf 1157536168062566468) (lf 51133398278171) (lf 51133398278171)) (node (lf 113643749955258445950812216) (lf 137453047332946) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1261056277933719577) (lf 5829873768000938803216) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 17114325167) (lf 8855337970971087274030) (lf 17114325167) (lf 17114325167)) (node (lf 17114587343) (lf 9395552268) (lf 17114587343) (lf 17114587343)) (lf 2105593)) (node (node (lf 1315079681447600132) (lf 6198817663272125448220) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 119860593524939) (lf 9298239987019668127816) (lf 119860593524939) (lf 119860593524939)) (node (lf 132506789159081) (lf 801725399422943254) (lf 132506789159081) (lf 132506789159081)) (lf 3260711)) (node (node (lf 3288670225) (lf 8855419025868775440412) (lf 3288670225) (lf 3288670225)) (node (lf 1522266157846519874) (lf 134151224066062) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 16175145137) (lf 8560172045895129923620) (lf 16175145137) (lf 16175145137)) (lf 3342675))) (node (node (node (lf 42334217674757) (lf 837755297094647836) (lf 42334217674757) (lf 42334217674757)) (node (lf 103916399648923) (lf 8855337967672552390696) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003676356811) (lf 17248993398) (lf 138003676356811) (lf 138003676356811)) (lf 140204713140467)) (node (node (lf 120409073901723) (lf 7379454313390888255504) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564857) (lf 9150666020136072118318) (lf 1564857) (lf 1564857)) (node (lf 1827033) (lf 134149814779916) (lf 1827033) (lf 1827033)) (lf 3482023)) (node (node (lf 57728185999397) (lf 6715371533333206204444) (lf 57728185999397) (lf 57728185999397)) (node (lf 14027432133) (lf 9372081009808703979598) (lf 14027432133) (lf 14027432133)) (node (lf 16980467917) (lf 1126007667169984534) (lf 16980467917) (lf 16980467917)) (lf 3227955)) (node (node (lf 168229171789875) (lf 8043555122140730982430) (lf 168229171789875) (lf 168229171789875)) (node (lf 14564368595) (lf 801729254693158938) (lf 14564368595) (lf 14564368595)) (node (lf 66528305913909) (lf 14093533222) (lf 66528305913909) (lf 66528305913909)) (lf 3539297))) (node (node (node (lf 25840603750411) (lf 900815587818102830) (lf 25840603750411) (lf 25840603750411)) (node (lf 8389107771) (lf 9371909852132142661672) (lf 8389107771) (lf 8389107771)) (node (lf 8389369941) (lf 1157559260625666158) (lf 8389369941) (lf 8389369941)) (lf 14020102025499227619388)) (node (node (lf 1302559) (lf 9372026932528314974224) (lf 1302559) (lf 1302559)) (node (lf 614467) (lf 9371864823832450269238) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 115454224023566) (lf 1925349) (lf 1925349)) (lf 3211543)) (node (node (lf 1417261) (lf 9297942725255005323292) (lf 1417261) (lf 1417261)) (node (lf 131406606491851) (lf 9372081032898448162936) (lf 131406606491851) (lf 131406606491851)) (node (lf 1135039063197843628) (lf 7453223280784909303834) (lf 1135039063197843628) (lf 1135039063197843628)) (lf 3547567)) (node (node (lf 12148170917) (lf 7822257243650597011486) (lf 12148170917) (lf 12148170917)) (node (lf 12617996333166656897046) (lf 11007172644) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 2023543) (lf 130853829984306) (lf 2023543) (lf 2023543)) (lf 3482023)))) (node (node (node (node (lf 1646737) (lf 3244411) (lf 1646737) (lf 1646737)) (node (lf 135252682408119) (lf 9298122870339612098590) (lf 135252682408119) (lf 135252682408119)) (node (lf 8120901657) (lf 1157532868319674418) (lf 8120901657) (lf 8120901657)) (node (lf 140204310323383) (lf 9076843027138708570180) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14228553884) (lf 1080973869248479299) (lf 14228553884) (lf 14228553884)) (node (lf 4228309023) (lf 7822239238048180518958) (lf 4228309023) (lf 4228309023)) (node (lf 8523604055) (lf 84671790792716) (lf 8523604055) (lf 8523604055)) (lf 140204310388959)) (node (node (lf 270361) (lf 9371765728147973521432) (lf 270361) (lf 270361)) (node (lf 128107132035269) (lf 8043708259921224646714) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 13556596750) (lf 1908841) (lf 1908841)) (lf 3522845)) (node (node (lf 130854635831471) (lf 8043699236229295472668) (lf 130854635831471) (lf 130854635831471)) (node (lf 16174948559) (lf 1071945231396356108) (lf 16174948559) (lf 16174948559)) (node (lf 9372026984762366017710) (lf 135250265948186) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3490125))) (node (node (node (lf 221195) (lf 3506559) (lf 221195) (lf 221195)) (node (lf 16711622837) (lf 9150368779262130241576) (lf 16711622837) (lf 16711622837)) (node (lf 67626072694859) (lf 1098986072023400516) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905775554777) (lf 137454523727976) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 17044376608779) (lf 7895909104260166680592) (lf 17044376608779) (lf 17044376608779)) (node (lf 516153) (lf 8855364992568851546158) (lf 516153) (lf 516153)) (node (lf 778333) (lf 7453286323483111211020) (lf 778333) (lf 778333)) (lf 3195139)) (node (node (lf 125355869667493) (lf 6715326497336932417564) (lf 125355869667493) (lf 125355869667493)) (node (lf 1679437) (lf 9371873843126332932172) (lf 1679437) (lf 1679437)) (node (lf 8855486620552901755048) (lf 1098962979258581014) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3457321)) (node (node (lf 11879702673) (lf 9372026939125384740892) (lf 11879702673) (lf 11879702673)) (node (lf 1089990970954121427) (lf 141299189956630) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16443662547) (lf 130852890460196) (lf 16443662547) (lf 16443662547)) (lf 3490133))) (node (node (node (lf 95118293082253) (lf 819741998096760862) (lf 95118293082253) (lf 95118293082253)) (node (lf 138001528610971) (lf 7822347321140702724136) (lf 138001528610971) (lf 138001528610971)) (node (lf 120410684874907) (lf 1157552661139882058) (lf 120410684874907) (lf 120410684874907)) (lf 138005018534075)) (node (node (lf 119859250954395) (lf 6862963493724590800912) (lf 119859250954395) (lf 119859250954395)) (node (lf 1548473) (lf 9372080992216517935150) (lf 1548473) (lf 1548473)) (node (lf 1810649) (lf 9002920912068589207564) (lf 1810649) (lf 1810649)) (lf 3178765)) (node (node (lf 12416524453) (lf 7822176177757792567324) (lf 12416524453) (lf 12416524453)) (node (lf 13758931085) (lf 9298239993616737894484) (lf 13758931085) (lf 13758931085)) (node (lf 16175112397) (lf 16375513110) (lf 16175112397) (lf 16175112397)) (lf 3391797)) (node (node (lf 133603213615283) (lf 9297942726354516951070) (lf 133603213615283) (lf 133603213615283)) (node (lf 14295916741) (lf 10805788698) (lf 14295916741) (lf 14295916741)) (node (lf 1675407238955171892) (lf 16509747238) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3260771))) (node (node (node (lf 9961593105863934074890) (lf 1144013269854871604) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 8389107757) (lf 9372062974519473537064) (lf 8389107757) (lf 8389107757)) (node (lf 8389369885) (lf 1126035157578367094) (lf 8389369885) (lf 8389369885)) (lf 16980599029)) (node (node (lf 34636696870927) (lf 6715317487938654404632) (lf 34636696870927) (lf 34636696870927)) (node (lf 46734412128261) (lf 7896161326730020814902) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990891) (lf 945840589646282766) (lf 1990891) (lf 1990891)) (lf 3326231)) (node (node (lf 11879686309) (lf 7822239228152575868956) (lf 11879686309) (lf 11879686309)) (node (lf 1071978771065200842) (lf 141303619682337) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 69826572574799) (lf 9224110711864247484442) (lf 69826572574799) (lf 69826572574799)) (lf 3293509)) (node (node (lf 16443187381) (lf 9150422816960100646942) (lf 16443187381) (lf 16443187381)) (node (lf 1108007568621101266) (lf 1157559255659610148) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 69826975031351) (lf 8560199075189475590194) (lf 69826975031351) (lf 69826975031351)) (lf 3277173)))) (node (node (node (node (lf 11342651537) (lf 3375485) (lf 11342651537) (lf 11342651537)) (node (lf 3825655833) (lf 9298140884738121613342) (lf 3825655833) (lf 3825655833)) (node (lf 14564384921) (lf 1157552659529269298) (lf 14564384921) (lf 14564384921)) (node (lf 9372063017957968363702) (lf 130855440597066) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 47832447000599) (lf 1080977167783411779) (lf 47832447000599) (lf 47832447000599)) (node (lf 8523341855) (lf 9371765740242601426990) (lf 8523341855) (lf 8523341855)) (node (lf 8523603999) (lf 738667307253137420) (lf 8523603999) (lf 8523603999)) (lf 9445881518900173848766)) (node (node (lf 1319065) (lf 8043618169236979400728) (lf 1319065) (lf 1319065)) (node (lf 15638012101) (lf 9298140900131284402234) (lf 15638012101) (lf 15638012101)) (node (lf 66527500509225) (lf 16375513102) (lf 66527500509225) (lf 66527500509225)) (lf 3522847)) (node (node (lf 15973466287) (lf 9298086840443081441308) (lf 15973466287) (lf 15973466287)) (node (lf 14027432081) (lf 1125988426924900364) (lf 14027432081) (lf 14027432081)) (node (lf 1974385) (lf 9076843004048964386842) (lf 1974385) (lf 1974385)) (lf 3457359))) (node (node (node (lf 15944059559941) (lf 837748700024881168) (lf 15944059559941) (lf 15944059559941)) (node (lf 67624059232283) (lf 7822239234749645635624) (lf 67624059232283) (lf 67624059232283)) (node (lf 104575551798932480008470554) (lf 13557309514) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9445854496202495295672) (lf 135256305746036) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 50029859659787) (lf 6346391609265000529936) (lf 50029859659787) (lf 50029859659787)) (node (lf 499761) (lf 7896161322331974303790) (lf 499761) (lf 499761)) (node (lf 761945) (lf 7453367388276404027404) (lf 761945) (lf 761945)) (lf 3260675)) (node (node (lf 1324087980348211239) (lf 7600770212876601507868) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 12249052440094493458444) (lf 9371927886321861476428) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1958123) (lf 311318) (lf 1958123) (lf 1958123)) (lf 3244331)) (node (node (lf 16174686381) (lf 7600815249972386922526) (lf 16174686381) (lf 16174686381)) (node (lf 133055538446547) (lf 141303619682326) (lf 133055538446547) (lf 133055538446547)) (node (lf 16577880243) (lf 7748542328248197529636) (lf 16577880243) (lf 16577880243)) (lf 3539291))) (node (node (node (lf 94568470151309) (lf 927828389891956766) (lf 94568470151309) (lf 94568470151309)) (node (lf 9224227824150620029082) (lf 9371873823335123632168) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8191345281055680184474) (lf 1157562556744679498) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 9372081034555501002938)) (node (node (lf 51129237069837) (lf 7896026197850478526480) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515697) (lf 9372026952319524274228) (lf 1515697) (lf 1515697)) (node (lf 1777873) (lf 9076743917160580661260) (lf 1777873) (lf 1777873)) (lf 3293455)) (node (node (lf 3154485259) (lf 9371702679952213475356) (lf 3154485259) (lf 3154485259)) (node (lf 44535523139599) (lf 9298239994716249522262) (lf 44535523139599) (lf 44535523139599)) (node (lf 16174915757) (lf 1107996566926999574) (lf 16174915757) (lf 16174915757)) (lf 3391803)) (node (node (lf 133053390700723) (lf 7379517371482252951582) (lf 133053390700723) (lf 133053390700723)) (node (lf 16443449557) (lf 1157552657918656538) (lf 16443449557) (lf 16443449557)) (node (lf 139104664330421) (lf 1108016358136594470) (lf 139104664330421) (lf 139104664330421)) (lf 3244399))) (node (node (node (lf 10035389090458612408334) (lf 1116992771199623222) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12685107357) (lf 9371729710346070769708) (lf 12685107357) (lf 12685107357)) (node (lf 14832853149) (lf 9395355660) (lf 14832853149) (lf 14832853149)) (lf 2089087)) (node (node (lf 86441664369572614550798358) (lf 6862900447727854010392) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11953868503918561476612) (lf 9150548930943806783542) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15638241477) (lf 945846087204503566) (lf 15638241477) (lf 15638241477)) (lf 3473689)) (node (node (lf 11611185293) (lf 9297978754052024352796) (lf 11611185293) (lf 11611185293)) (node (lf 5436465229) (lf 141296639524876) (lf 5436465229) (lf 5436465229)) (node (lf 1648379043718479918) (lf 97866870046746) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3424585)) (node (node (lf 9002857885867424759972) (lf 8043681222930297585694) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135254830153943) (lf 311329) (lf 135254830153943) (lf 135254830153943)) (node (lf 140204444672243) (lf 8781596032871411892274) (lf 140204444672243) (lf 140204444672243)) (lf 3277175))))) (node (node (node (node (node (lf 548875) (lf 3449251) (lf 548875) (lf 548875)) (node (lf 65424633159703) (lf 9371873817837565493278) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901719) (lf 141301337702438) (lf 8120901719) (lf 8120901719)) (node (lf 140204444672183) (lf 115461874925636) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 12147990681) (lf 954865381221621818) (lf 12147990681) (lf 12147990681)) (node (lf 16980091053) (lf 9371873825534146887724) (lf 16980091053) (lf 16980091053)) (node (lf 16980353181) (lf 882782497342144524) (lf 16980353181) (lf 16980353181)) (lf 115457138711701987074490430)) (node (node (lf 122056529404058) (lf 8043492068447412797464) (lf 122056529404058) (lf 122056529404058)) (node (lf 125358554284229) (lf 9372026953419035902006) (lf 125358554284229) (lf 125358554284229)) (node (lf 16443547845) (lf 909824986230177806) (lf 16443547845) (lf 16443547845)) (lf 3293467)) (node (node (lf 61026184060967) (lf 8043618171436002656284) (lf 61026184060967) (lf 61026184060967)) (node (lf 7583965261) (lf 88520081588236) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735759) (lf 107762474844186) (lf 140203907735759) (lf 140203907735759)) (lf 3244363))) (node (node (node (lf 1006739467) (lf 3506557) (lf 1006739467) (lf 1006739467)) (node (lf 8120639513) (lf 9372080983420424912926) (lf 8120639513) (lf 8120639513)) (node (lf 14564270233) (lf 1157562555134066738) (lf 14564270233) (lf 14564270233)) (node (lf 66528440393833) (lf 130855977467986) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1261038684137005078) (lf 1144046255204073539) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 12819292319) (lf 9297996778346138517550) (lf 12819292319) (lf 12819292319)) (node (lf 14967038159) (lf 8560027917512914272268) (lf 14967038159) (lf 14967038159)) (lf 1056881)) (node (node (lf 1315079681447624741) (lf 9372026936926361485336) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 12175256455500754599946) (lf 8855365006862502707272) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 128108608430249) (lf 1126010965704917006) (lf 128108608430249) (lf 128108608430249)) (lf 3162407)) (node (node (lf 7583703087) (lf 8855401011470265925660) (lf 7583703087) (lf 7583703087)) (node (lf 12470404365078758056002) (lf 141302814277646) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 16175194321) (lf 97867541135396) (lf 16175194321) (lf 16175194321)) (lf 3227987))) (node (node (node (lf 42334217707533) (lf 927825091357073432) (lf 42334217707533) (lf 42334217707533)) (node (lf 67623924949019) (lf 9371783751342576058408) (lf 67623924949019) (lf 67623924949019)) (node (lf 122610245066955) (lf 15973228654) (lf 122610245066955) (lf 122610245066955)) (lf 69827243499579)) (node (node (lf 102815008792731) (lf 7895918111459421437968) (lf 102815008792731) (lf 102815008792731)) (node (lf 1056817) (lf 9298122879135705120814) (lf 1056817) (lf 1056817)) (node (lf 663585) (lf 115458116829196) (lf 663585) (lf 663585)) (lf 3350935)) (node (node (lf 31338833174565) (lf 9150296715071022415900) (lf 31338833174565) (lf 31338833174565)) (node (lf 112713566560397) (lf 9298239990318203011150) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846250187) (lf 13153894422) (lf 16846250187) (lf 16846250187)) (lf 3506477)) (node (node (lf 32439284441139) (lf 6862963501421172195358) (lf 32439284441139) (lf 32439284441139)) (node (lf 12544308438262711230546) (lf 1157515274522755098) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2007157) (lf 13153894438) (lf 2007157) (lf 2007157)) (lf 3473761))) (node (node (node (lf 25840603766799) (lf 1144001175226966046) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094124085) (lf 9371900844932887904296) (lf 4094124085) (lf 4094124085)) (node (lf 8389369947) (lf 1157559260223012968) (lf 8389369947) (lf 8389369947)) (lf 68727732084797)) (node (node (lf 121506572230797) (lf 9298086833846011674640) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105505) (lf 9371783759039157452854) (lf 2105505) (lf 2105505)) (node (lf 9445732885817342951584) (lf 97859890495502) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3457297)) (node (node (lf 163830319906826) (lf 7822203199355556839452) (lf 163830319906826) (lf 163830319906826)) (node (lf 12322920488879407095822) (lf 9372063002007264231514) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 1135039063198040268) (lf 6567779565245240213530) (lf 1135039063198040268) (lf 1135039063198040268)) (lf 3473729)) (node (node (lf 101716973740197) (lf 7379535385880762466334) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 1157562553523453978) (lf 1761367) (lf 1761367)) (node (lf 9150688575524852891828) (lf 111062620389426) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 3408241)))) (node (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (node (lf 1107989974287311026) (lf 9298113863140357341214) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 5973385241) (lf 141303753916454) (lf 5973385241) (lf 5973385241)) (node (lf 140204310421719) (lf 135253084520516) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12080873624) (lf 1144016568389754938) (lf 12080873624) (lf 12080873624)) (node (lf 4228341791) (lf 9372062976718496792620) (lf 4228341791) (lf 4228341791)) (node (lf 8523604059) (lf 1098955282677153804) (lf 8523604059) (lf 8523604059)) (lf 140204578824415)) (node (node (lf 1318945) (lf 7379517368183718068248) (lf 1318945) (lf 1318945)) (node (lf 1477229061658452036) (lf 8043681238323460374586) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 16577798375) (lf 13153894414) (lf 16577798375) (lf 16577798375)) (lf 3440925)) (node (node (lf 7449468943) (lf 9371783744745506291740) (lf 7449468943) (lf 7449468943)) (node (lf 7583965201) (lf 10805673996) (lf 7583965201) (lf 7583965201)) (node (lf 140203773452495) (lf 127553684439066) (lf 140203773452495) (lf 140203773452495)) (lf 3391821))) (node (node (node (lf 1812062219) (lf 3408255) (lf 1812062219) (lf 1812062219)) (node (lf 16711622839) (lf 7822203205952626606120) (lf 16711622839) (lf 16711622839)) (node (lf 67626206978075) (lf 1157540566109143108) (lf 67626206978075) (lf 67626206978075)) (node (lf 113643749955258445145505848) (lf 130857453863016) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1515673) (lf 6198808649475800924176) (lf 1515673) (lf 1515673)) (node (lf 17114325151) (lf 9150485876150976970798) (lf 17114325151) (lf 17114325151)) (node (lf 14966972575) (lf 909804095509151756) (lf 14966972575) (lf 14966972575)) (lf 2105585)) (node (node (lf 99517413531813) (lf 6346391615862070296604) (lf 99517413531813) (lf 99517413531813)) (node (lf 128656686547147) (lf 9372026963314640552008) (lf 128656686547147) (lf 128656686547147)) (node (lf 136904835670185) (lf 10334978070) (lf 136904835670185) (lf 136904835670185)) (lf 3309863)) (node (node (lf 7583703081) (lf 9150566931048665137180) (lf 7583703081) (lf 7583703081)) (node (lf 120410953392339) (lf 141303619682318) (lf 120410953392339) (lf 120410953392339)) (node (lf 9445818464106941382832) (lf 111061680865316) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3375445))) (node (node (node (lf 42334217805837) (lf 927827290380328988) (lf 42334217805837) (lf 42334217805837)) (node (lf 138001394393243) (lf 9298059825442386935848) (lf 138001394393243) (lf 138001394393243)) (node (lf 122610245001371) (lf 16778535034) (lf 122610245001371) (lf 122610245001371)) (lf 139105067163867)) (node (node (lf 102265185861787) (lf 7600815242275805528080) (lf 102265185861787) (lf 102265185861787)) (node (lf 1564849) (lf 9298239972726016966702) (lf 1564849) (lf 1564849)) (node (lf 1827025) (lf 135249326424076) (lf 1827025) (lf 1827025)) (lf 3514795)) (node (node (lf 10920940896786848227366) (lf 6862945485923151052828) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 114912724033677) (lf 8855401042256591503444) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980467885) (lf 13556596758) (lf 16980467885) (lf 16980467885)) (lf 3277107)) (node (node (lf 168229171806259) (lf 6862972508620426952734) (lf 168229171806259) (lf 168229171806259)) (node (lf 121510330785989) (lf 1157522971104264218) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727329169461) (lf 15570108454) (lf 68727329169461) (lf 68727329169461)) (lf 3162467))) (node (node (node (lf 43432789794827) (lf 927837185984978990) (lf 43432789794827) (lf 43432789794827)) (node (lf 4094074909) (lf 9150666016837537234984) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 1157560360137310318) (lf 6241820701) (lf 6241820701)) (lf 114852675792889672658288700)) (node (node (lf 17044242358287) (lf 9372062961325334003728) (lf 17044242358287) (lf 17044242358287)) (node (lf 680003) (lf 7822347328837284118582) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 738675003700232206) (lf 1990885) (lf 1990885)) (lf 3227927)) (node (node (lf 4094009381) (lf 8043591149838238384156) (lf 4094009381) (lf 4094009381)) (node (lf 1071978771065200842) (lf 88520082333708) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1135035764260307116) (lf 7748371185964799000602) (lf 1135035764260307116) (lf 1135035764260307116)) (lf 3178821)) (node (node (lf 134702322573477) (lf 7896044219945569435678) (lf 134702322573477) (lf 134702322573477)) (node (lf 12618104422856315822102) (lf 17248321572) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 69827109511255) (lf 134152364916786) (lf 69827109511255) (lf 69827109511255)) (lf 3506545)))) (node (node (node (node (lf 1384601) (lf 3277179) (lf 1384601) (lf 1384601)) (node (lf 135252682399922) (lf 9371909846634584522782) (lf 135252682399922) (lf 135252682399922)) (node (lf 14564384981) (lf 11946696754) (lf 14564384981) (lf 14564384981)) (node (lf 140204310192311) (lf 9224416979728653418564) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 116560313417880) (lf 1144024264971190339) (lf 116560313417880) (lf 116560313417880)) (node (lf 8523341879) (lf 7896026214343152943150) (lf 8523341879) (lf 8523341879)) (node (lf 6376054815) (lf 7748326142271943819276) (lf 6376054815) (lf 6376054815)) (lf 9445881521099734106334)) (node (node (lf 270353) (lf 7527109335172172431384) (lf 270353) (lf 270353)) (node (lf 14027399365) (lf 8043735281518988918842) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642313) (lf 14093533198) (lf 66528037642313) (lf 66528037642313)) (lf 3359007)) (node (node (lf 15973351599) (lf 9371864809538799108124) (lf 15973351599) (lf 15973351599)) (node (lf 14027448465) (lf 1157555955514064908) (lf 14027448465) (lf 14027448465)) (node (lf 9372026984762365821102) (lf 137449289236506) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3539277))) (node (node (node (lf 5033385995) (lf 3539327) (lf 5033385995) (lf 5033385995)) (node (lf 16711622825) (lf 9297942731852075089960) (lf 16711622825) (lf 16711622825)) (node (lf 50033349713947) (lf 1157559257807093828) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905641238745) (lf 134156391448686) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 32437673631771) (lf 8043483056850111528976) (lf 32437673631771) (lf 32437673631771)) (node (lf 516145) (lf 9150512897748741242926) (lf 516145) (lf 516145)) (node (lf 778329) (lf 7748434228663000907788) (lf 778329) (lf 778329)) (lf 3219847)) (node (node (lf 125356406538405) (lf 6862900449926877265948) (lf 125356406538405) (lf 125356406538405)) (node (lf 42336231399437) (lf 9371900864724097204300) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150634525732254580904) (lf 11006148630) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3522857)) (node (node (lf 16174686383) (lf 9372062967922403770396) (lf 16174686383) (lf 16174686383)) (node (lf 119861130461395) (lf 1318934) (lf 119861130461395) (lf 119861130461395)) (node (lf 16443662515) (lf 134151425392676) (lf 16443662515) (lf 16443662515)) (lf 3359063))) (node (node (node (lf 112710479126669) (lf 837756396606275614) (lf 112710479126669) (lf 112710479126669)) (node (lf 138001260109979) (lf 7896134297435675148328) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003407855771) (lf 1157555959674814538) (lf 138003407855771) (lf 138003407855771)) (lf 138004481663163)) (node (node (lf 119859250970779) (lf 7895981161854204739600) (lf 119859250970779) (lf 119859250970779)) (node (lf 1548465) (lf 9371765743541136310324) (lf 1548465) (lf 1548465)) (node (lf 1810641) (lf 9224281840953506480140) (lf 1810641) (lf 1810641)) (lf 3293453)) (node (node (lf 15637749925) (lf 7895963154052764991516) (lf 15637749925) (lf 15637749925)) (node (lf 14832738445) (lf 9372026969911710318676) (lf 14832738445) (lf 14832738445)) (node (lf 16175112365) (lf 16509747222) (lf 16175112365) (lf 16175112365)) (lf 3424565)) (node (node (lf 102266796671155) (lf 6862999530218191224862) (lf 102266796671155) (lf 102266796671155)) (node (lf 16443416787) (lf 17248239642) (lf 16443416787) (lf 16443416787)) (node (lf 139104933028053) (lf 16778215462) (lf 139104933028053) (lf 139104933028053)) (lf 3309923))) (node (node (node (lf 9961593105864873598986) (lf 837769590745808950) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8389107741) (lf 9372080988917983051816) (lf 8389107741) (lf 8389107741)) (node (lf 14832853205) (lf 1157562559697469558) (lf 14832853205) (lf 14832853205)) (lf 16980599005)) (node (node (lf 52228882915343) (lf 6862891440528599253016) (lf 52228882915343) (lf 52228882915343)) (node (lf 11953868503918762827842) (lf 9298113876334496874550) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 133056612319460) (lf 1107970178647539726) (lf 133056612319460) (lf 133056612319460)) (lf 3375385)) (node (node (lf 11879686285) (lf 7896026204447548293148) (lf 11879686285) (lf 11879686285)) (node (lf 130856783577295) (lf 134151224172660) (lf 130856783577295) (lf 130856783577295)) (node (lf 69826572574767) (lf 10335076378) (lf 69826572574767) (lf 69826572574767)) (lf 3342661)) (node (node (lf 12685058213) (lf 9297996769550045495326) (lf 12685058213) (lf 12685058213)) (node (lf 122060287959250) (lf 1157560355171254308) (lf 122060287959250) (lf 122060287959250)) (node (lf 1684415537923153974) (lf 9002920932959310135346) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 3309941)))) (node (node (node (node (lf 13490135185) (lf 3391869) (lf 13490135185) (lf 13490135185)) (node (lf 3825639449) (lf 9371927861033094037534) (lf 3825639449) (lf 3825639449)) (node (lf 14564368585) (lf 1157555958064201778) (lf 14564368585) (lf 14564368585)) (node (lf 9372063017957968232630) (lf 134153975529546) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 47832447049751) (lf 1117005965339246659) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819325111) (lf 7600896323561772761134) (lf 12819325111) (lf 12819325111)) (node (lf 14967070935) (lf 6567779557548658819084) (lf 14967070935) (lf 14967070935)) (lf 2105473)) (node (node (lf 1319057) (lf 9371864807339775852568) (lf 1319057) (lf 1319057)) (node (lf 1044953874766045380) (lf 9371927876426256826426) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 136905372803303) (lf 16509747214) (lf 136905372803303) (lf 136905372803303)) (lf 3178789)) (node (node (lf 1450033) (lf 7896161312436369653788) (lf 1450033) (lf 1450033)) (node (lf 16174948553) (lf 10804838414) (lf 16174948553) (lf 16174948553)) (node (lf 13577380161132323012656) (lf 9224470999834437779482) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3490127))) (node (node (node (lf 24740152582149) (lf 900799095143686160) (lf 24740152582149) (lf 24740152582149)) (node (lf 4228341787) (lf 7896026211044618059816) (lf 4228341787) (lf 4228341787)) (node (lf 121510733439179) (lf 17248632906) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056315) (lf 137455329034356) (lf 2056315) (lf 2056315))) (node (node (lf 50031738740763) (lf 6420178585559972954128) (lf 50031738740763) (lf 50031738740763)) (node (lf 1056829) (lf 9150539919346505515054) (lf 1056829) (lf 1056829)) (node (lf 761937) (lf 7748515293456293724172) (lf 761937) (lf 761937)) (lf 3285391)) (node (node (lf 161631296618535) (lf 7822131141761518780444) (lf 161631296618535) (lf 161631296618535)) (node (lf 12249052440094493409292) (lf 9372026965513663807564) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 2056427) (lf 111055640772630) (lf 2056427) (lf 2056427)) (lf 3260715)) (node (node (lf 11879653521) (lf 7822176178857304195102) (lf 11879653521) (lf 11879653521)) (node (lf 1744981) (lf 141303753916438) (lf 1744981) (lf 1744981)) (node (lf 16846315731) (lf 9224281854147646013476) (lf 16846315731) (lf 16846315731)) (lf 3318163))) (node (node (node (lf 112160656195725) (lf 954849988058832926) (lf 112160656195725) (lf 112160656195725)) (node (lf 1126004373065261210) (lf 7896161319033439420456) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9224371956933029675162) (lf 1157555960211685458) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9372081034554964132026)) (node (node (lf 10478164998020239958042) (lf 9297978747454954586128) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1515681) (lf 9372062981116543303732) (lf 1515681) (lf 1515681)) (node (lf 2105561) (lf 9076897039547911536652) (lf 2105561) (lf 2105561)) (lf 3326223)) (node (node (lf 3959791627) (lf 6862963500321660567580) (lf 3959791627) (lf 3959791627)) (node (lf 61028197556239) (lf 9372026971011221946454) (lf 61028197556239) (lf 61028197556239)) (node (lf 16980418765) (lf 1126010965704917014) (lf 16980418765) (lf 16980418765)) (lf 3350935)) (node (node (lf 1482805) (lf 7600878300367170224158) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 1157555956453589018) (lf 134705007206597) (lf 134705007206597)) (node (lf 134705544077493) (lf 107764085456946) (lf 134705544077493) (lf 134705544077493)) (lf 3260783))) (node (node (node (lf 10035389090458612408332) (lf 1135007169977540662) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12685058221) (lf 9371765739143089799212) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 909804095508955148) (lf 14832804045) (lf 14832804045)) (lf 69827243729007)) (node (node (lf 86441664369572614550798350) (lf 7379409281792660979736) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 117111747322053) (lf 9298122883533751631926) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 311310) (lf 15638241445) (lf 15638241445)) (lf 3490073)) (node (node (lf 12684992653) (lf 9371765730346996776988) (lf 12684992653) (lf 12684992653)) (node (lf 5436465225) (lf 141296639590412) (lf 5436465225) (lf 5436465225)) (node (lf 1648386740299874350) (lf 7748434236359582302234) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3490121)) (node (node (lf 1499191) (lf 9298059819944828796958) (lf 1499191) (lf 1499191)) (node (lf 135254830145746) (lf 1318950) (lf 135254830145746) (lf 135254830145746)) (node (lf 136905775538391) (lf 9002956961756329164850) (lf 136905775538391) (lf 136905775538391)) (lf 3309943))))) (node (node (node (node (node (lf 141841429250052) (lf 3473785) (lf 141841429250052) (lf 141841429250052)) (node (lf 93696104730989123407757334) (lf 7896161313535881281566) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973401625) (lf 141302814277670) (lf 5973401625) (lf 5973401625)) (node (lf 136905775440087) (lf 127556503011396) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 14295474329) (lf 963872580610580538) (lf 14295474329) (lf 14295474329)) (node (lf 16980091037) (lf 7896161321232462676012) (lf 16980091037) (lf 16980091037)) (node (lf 1826911) (lf 9395421196) (lf 1826911) (lf 1826911)) (lf 140204578889967)) (node (node (lf 999903581619609754) (lf 9297870665461944008728) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 125358554316997) (lf 9298276005921082507318) (lf 125358554316997) (lf 125358554316997)) (node (lf 16443547813) (lf 945853783786012686) (lf 16443547813) (lf 16443547813)) (lf 3326235)) (node (node (lf 3154436111) (lf 8855274910680699322396) (lf 3154436111) (lf 3154436111)) (node (lf 5436448785) (lf 801729253753634828) (lf 5436448785) (lf 5436448785)) (node (lf 140203907735727) (lf 9224254827052323602458) (lf 140203907735727) (lf 140203907735727)) (lf 3260747))) (node (node (node (lf 1812045835) (lf 3539325) (lf 1812045835) (lf 1812045835)) (node (lf 12416639157) (lf 6715398561528040243240) (lf 12416639157) (lf 12416639157)) (node (lf 16711884953) (lf 13154656324) (lf 16711884953) (lf 16711884953)) (node (lf 66528440393817) (lf 134154512400466) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10330573028833030774806) (lf 6715299469142098378768) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 17114325175) (lf 9371783754641110941742) (lf 17114325175) (lf 17114325175)) (node (lf 17114587351) (lf 9002749775282748817420) (lf 17114587351) (lf 17114587351)) (lf 2105599)) (node (node (lf 1315075283132653572) (lf 9372062965723380514840) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 120410416455883) (lf 9298086864632337252424) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803273) (lf 1044950569250865166) (lf 136905372803273) (lf 136905372803273)) (lf 3211559)) (node (node (lf 3288702993) (lf 9298122869240100470812) (lf 3288702993) (lf 3288702993)) (node (lf 1522263958689046594) (lf 130852689133582) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 16175194289) (lf 107763145932836) (lf 16175194289) (lf 16175194289)) (lf 3277139))) (node (node (node (lf 24740957888517) (lf 1143997876692082712) (lf 24740957888517) (lf 24740957888517)) (node (lf 8254873627) (lf 7600959370658021179432) (lf 8254873627) (lf 8254873627)) (node (lf 138003676356819) (lf 17248927854) (lf 138003676356819) (lf 138003676356819)) (lf 1702428837122097210)) (node (node (lf 120407194837147) (lf 8043492064049366286352) (lf 120407194837147) (lf 120407194837147)) (node (lf 96718788214909369626001440) (lf 9371909855430677545006) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 106390194915959185433296928) (lf 127552744914956) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3416479)) (node (node (lf 57727112241189) (lf 9297870667660967264284) (lf 57727112241189) (lf 57727112241189)) (node (lf 14832738507) (lf 9372026966613175435342) (lf 14832738507) (lf 14832738507)) (node (lf 16175161549) (lf 909834881834975254) (lf 16175161549) (lf 16175161549)) (lf 3162419)) (node (node (lf 1378133375436881971) (lf 7527046288075924013086) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 12544308438262509879364) (lf 88521021112346) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727597867093) (lf 945863679390810150) (lf 68727597867093) (lf 68727597867093)) (lf 3490145))) (node (node (node (lf 43432789811215) (lf 927836086473351212) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094124077) (lf 8855401018067335692328) (lf 4094124077) (lf 4094124077)) (node (lf 6241869853) (lf 1157560359734657128) (lf 6241869853) (lf 6241869853)) (lf 68727731888189)) (node (node (lf 14832345229) (lf 9298122862643030704144) (lf 14832345229) (lf 14832345229)) (node (lf 9445588753034933305504) (lf 9298059833138968330294) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2900034) (lf 107756703105038) (lf 2900034) (lf 2900034)) (lf 3490065)) (node (node (lf 163831125213194) (lf 7895990175650529263644) (lf 163831125213194) (lf 163831125213194)) (node (lf 12322920488879339945998) (lf 9372063014101892137072) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1135039063198040236) (lf 7231862351899992031258) (lf 1135039063198040236) (lf 1135039063198040236)) (lf 3506497)) (node (node (lf 12416622771) (lf 7527109338470707314718) (lf 12416622771) (lf 12416622771)) (node (lf 65426915254355) (lf 801730904430362660) (lf 65426915254355) (lf 65426915254355)) (node (lf 9298262528114529304756) (lf 115460666966066) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 3441009)))) (node (node (node (node (lf 1253521) (lf 3195259) (lf 1253521) (lf 1253521)) (node (lf 1107989974287311026) (lf 8043744273325080887326) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 8120901705) (lf 141304022384678) (lf 8120901705) (lf 8120901705)) (node (lf 135805995245751) (lf 137452107808836) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14228357272) (lf 927851479636181059) (lf 14228357272) (lf 14228357272)) (node (lf 8523341883) (lf 7600869301964008489006) (lf 8523341883) (lf 8523341883)) (node (lf 6376087583) (lf 1125976880844029964) (lf 6376087583) (lf 6376087583)) (lf 140204578824383)) (node (node (lf 270367) (lf 7600878297068635340824) (lf 270367) (lf 270367)) (node (lf 1477237858288402505) (lf 8043699252721969889338) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 16577847527) (lf 945863679390810126) (lf 16577847527) (lf 16577847527)) (lf 3473693)) (node (node (lf 61026049777679) (lf 7896107269240841109532) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027448525) (lf 17248124940) (lf 14027448525) (lf 14027448525)) (node (lf 140203773255855) (lf 130852219371546) (lf 140203773255855) (lf 140203773255855)) (lf 3440973))) (node (node (node (lf 122891) (lf 3441023) (lf 122891) (lf 122891)) (node (lf 12416622761) (lf 7895990182247599030312) (lf 12416622761) (lf 12416622761)) (node (lf 52232909840411) (lf 1157552660737228868) (lf 52232909840411) (lf 52232909840411)) (node (lf 113643749955257345633878072) (lf 134155988795496) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1777817) (lf 6420169578360718196752) (lf 1777817) (lf 1777817)) (node (lf 9371806279240076607646) (lf 9298059828740921819182) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 17114587295) (lf 945832893064986636) (lf 17114587295) (lf 17114587295)) (lf 3162371)) (node (node (lf 125906229502117) (lf 6420178592157042720796) (lf 125906229502117) (lf 125906229502117)) (node (lf 128657491853515) (lf 9372062992111659581512) (lf 128657491853515) (lf 128657491853515)) (node (lf 9150666052579048063176) (lf 945840589646282774) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3326247)) (node (node (lf 7583703057) (lf 9298140883638609985564) (lf 7583703057) (lf 7583703057)) (node (lf 133605361361107) (lf 141297579147286) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577896691) (lf 115459727441956) (lf 16577896691) (lf 16577896691)) (lf 3391829))) (node (node (node (lf 81000834017453136398098442) (lf 1144000075715338268) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 105015911276699) (lf 9371846801737359360040) (lf 105015911276699) (lf 105015911276699)) (node (lf 138003676356763) (lf 17249026170) (lf 138003676356763) (lf 138003676356763)) (lf 139105067032763)) (node (node (lf 119857371906203) (lf 7895963147455695224848) (lf 119857371906203) (lf 119857371906203)) (node (lf 1564833) (lf 9372026949020989390894) (lf 1564833) (lf 1564833)) (node (lf 2105567) (lf 137448349712396) (lf 2105567) (lf 2105567)) (lf 3547567)) (node (node (lf 10920940896786848227364) (lf 7379454319987958022172) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 14027432077) (lf 9298122900026426048596) (lf 14027432077) (lf 14027432077)) (node (lf 15772262573) (lf 14093533206) (lf 15772262573) (lf 15772262573)) (lf 3309875)) (node (node (lf 102816619602099) (lf 7600842271570151194654) (lf 102816619602099) (lf 102816619602099)) (node (lf 14832804051) (lf 882794047985975322) (lf 14832804051) (lf 14832804051)) (node (lf 1675407239156768820) (lf 15972810790) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3195235))) (node (node (node (lf 43433863667727) (lf 963865983540813870) (lf 43433863667727) (lf 43433863667727)) (node (lf 8389107765) (lf 9298239969427482083368) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 1157560360539963508) (lf 8389369933) (lf 8389369933)) (lf 14020102025499227422780)) (node (node (lf 34636696870935) (lf 9372080975723843518480) (lf 34636696870935) (lf 34636696870935)) (node (lf 1613893) (lf 9298086854736732602422) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 801725399422943246) (lf 1925351) (lf 1925351)) (lf 3277079)) (node (node (lf 3020201997) (lf 6863008536317934354460) (lf 3020201997) (lf 3020201997)) (node (lf 122059751022794) (lf 141300398063649) (lf 122059751022794) (lf 122059751022794)) (node (lf 1135039062795190444) (lf 8560027925209495666714) (lf 1135039062795190444) (lf 1135039062795190444)) (lf 3227973)) (node (node (lf 16443154611) (lf 8043618172535514284062) (lf 16443154611) (lf 16443154611)) (node (lf 135804250415315) (lf 1157552658589745188) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827109511223) (lf 137450899849266) (lf 69827109511223) (lf 69827109511223)) (lf 3539313)))) (node (node (node (node (lf 1646745) (lf 3309947) (lf 1646745) (lf 1646745)) (node (lf 3825655861) (lf 8855419026968287068190) (lf 3825655861) (lf 3825655861)) (node (lf 14564384969) (lf 17248436274) (lf 14564384969) (lf 14564384969)) (node (lf 135805189939383) (lf 115462277578826) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 30238650343447) (lf 1144026463994478659) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228243487) (lf 9150404811357684154414) (lf 4228243487) (lf 4228243487)) (node (lf 8523604047) (lf 8559982881516640485388) (lf 8523604047) (lf 8523604047)) (lf 9445881521099733975230)) (node (node (lf 1319071) (lf 7822257240352062128152) (lf 1319071) (lf 1319071)) (node (lf 128107668906181) (lf 8855419042361449857082) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642281) (lf 15570108430) (lf 66528037642281) (lf 66528037642281)) (lf 3440927)) (node (node (lf 130854635831471) (lf 7896134290838605381660) (lf 130854635831471) (lf 130854635831471)) (node (lf 14027432137) (lf 1098966829160628236) (lf 14027432137) (lf 14027432137)) (node (lf 9372026984762097385646) (lf 9002956948562189631514) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3359055))) (node (node (node (lf 614411) (lf 711647910458277904) (lf 614411) (lf 614411)) (node (lf 16711622809) (lf 9371729708147047514152) (lf 16711622809) (lf 16711622809)) (node (lf 67626072694811) (lf 1157560357318737988) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445854497302812229816) (lf 135255903092846) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 50029859676187) (lf 8855139796094808195088) (lf 50029859676187) (lf 50029859676187)) (node (lf 516129) (lf 9298086850338686091310) (lf 516129) (lf 516129)) (node (lf 778321) (lf 9002812825677532119052) (lf 778321) (lf 778321)) (lf 3227907)) (node (node (lf 125356406571173) (lf 7379409283991684235292) (lf 125356406571173) (lf 125356406571173)) (node (lf 51132458688525) (lf 8855401037858544992332) (lf 51132458688525) (lf 51132458688525)) (node (lf 9150666052579047833768) (lf 909817289648668694) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3162411)) (node (node (lf 11879686313) (lf 9372080982320913285148) (lf 11879686313) (lf 11879686313)) (node (lf 133055269994707) (lf 141300800765974) (lf 133055269994707) (lf 133055269994707)) (node (lf 16846348531) (lf 135250937036836) (lf 16846348531) (lf 16846348531)) (lf 3424599))) (node (node (node (lf 112711552868493) (lf 900806791725080606) (lf 112711552868493) (lf 112711552868493)) (node (lf 855787295844221082) (lf 8855364989270316662824) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 138003407790235) (lf 1157559258209747018) (lf 138003407790235) (lf 138003407790235)) (lf 9372081034555501134042)) (node (node (lf 1286173) (lf 7600842263873569800208) (lf 1286173) (lf 1286173)) (node (lf 1548449) (lf 8043618184630142189620) (lf 1548449) (lf 1548449)) (node (lf 2105565) (lf 8560235083095773691916) (lf 2105565) (lf 2105565)) (lf 3211535)) (node (node (lf 1044936280432255140) (lf 8043537106642709839900) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 8117504253868195217548) (lf 9372081013107238862932) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980517069) (lf 16778215446) (lf 16980517069) (lf 16980517069)) (lf 3424567)) (node (node (lf 133053122248883) (lf 8043591150937750011934) (lf 133053122248883) (lf 133053122248883)) (node (lf 134704738771141) (lf 1157536165243994138) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104933028021) (lf 1107996566926999590) (lf 139104933028021) (lf 139104933028021)) (lf 3342691))) (node (node (node (lf 1187857) (lf 954863182198366262) (lf 1187857) (lf 1187857)) (node (lf 12685107381) (lf 7600842279266732589100) (lf 12685107381) (lf 12685107381)) (node (lf 14832853197) (lf 76967290454028) (lf 14832853197) (lf 14832853197)) (lf 16980549853)) (node (node (lf 52231030431771) (lf 7895909108658213191704) (lf 52231030431771) (lf 52231030431771)) (node (lf 11953832472922519257092) (lf 9371900852629469298742) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1908965) (lf 1125984577425457166) (lf 1908965) (lf 1908965)) (lf 3408153)) (node (node (lf 103915460010125) (lf 8043600157037493141532) (lf 103915460010125) (lf 103915460010125)) (node (lf 130856783569098) (lf 137449759055994) (lf 130856783569098) (lf 130856783569098)) (node (lf 62129856700463) (lf 1044919782924927002) (lf 62129856700463) (lf 62129856700463)) (lf 3375433)) (node (node (lf 16443220149) (lf 9371783745845017919518) (lf 16443220149) (lf 16443220149)) (node (lf 1108007568621101266) (lf 1125990077601628196) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1684412239320891446) (lf 9224281861844227407922) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3211639)))) (node (node (node (node (lf 13490266257) (lf 3416479) (lf 13490266257) (lf 13490266257)) (node (lf 8120639541) (lf 9298239963929923944478) (lf 8120639541) (lf 8120639541)) (node (lf 16711885013) (lf 1157559256599134258) (lf 16711885013) (lf 16711885013)) (node (lf 9372063017957162926262) (lf 135253487173706) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1252047979033067543) (lf 1144030862041055299) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12819325103) (lf 8043618181331607306286) (lf 12819325103) (lf 12819325103)) (node (lf 14967070927) (lf 7231862344203410636812) (lf 14967070927) (lf 14967070927)) (lf 1056895)) (node (node (lf 1351717) (lf 7896134288639582126104) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 9372026955618059157562) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 16778215438) (lf 132506789404841) (lf 132506789404841)) (lf 3227941)) (node (node (lf 3288719405) (lf 8043735265026314502172) (lf 3288719405) (lf 3288719405)) (node (lf 16174948497) (lf 141299189956622) (lf 16174948497) (lf 16174948497)) (node (lf 111225898279995991730552880) (lf 882795691481808932) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3539279))) (node (node (node (lf 42332338626565) (lf 927820693310562320) (lf 42332338626565) (lf 42332338626565)) (node (lf 67624193450011) (lf 9297978760649094119464) (lf 67624193450011) (lf 67624193450011)) (node (lf 138003542139091) (lf 14094180434) (lf 138003542139091) (lf 138003542139091)) (node (lf 69827377979483) (lf 137455463252086) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 50031738707979) (lf 6862900443329807499280) (lf 50031738707979) (lf 50031738707979)) (node (lf 466993) (lf 9298113871936450363438) (lf 466993) (lf 466993)) (node (lf 729169) (lf 8560172032700990390284) (lf 729169) (lf 729169)) (lf 3293443)) (node (node (lf 161631833489447) (lf 7895918118056491204636) (lf 161631833489447) (lf 161631833489447)) (node (lf 14027432139) (lf 9372062994310682837068) (lf 14027432139) (lf 14027432139)) (node (lf 1925323) (lf 115454224154646) (lf 1925323) (lf 1925323)) (lf 3309867)) (node (node (lf 16174686377) (lf 7895963155152276619294) (lf 16174686377) (lf 16174686377)) (node (lf 64327135158341) (lf 137449758998550) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315699) (lf 9224317882944665042980) (lf 16846315699) (lf 16846315699)) (lf 3375457))) (node (node (node (lf 112161729937549) (lf 963857187447791646) (lf 112161729937549) (lf 112161729937549)) (node (lf 1126003273486450842) (lf 8855392010868080934952) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9224371956933029609626) (lf 1157560358258262098) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 9298289549712696230074)) (node (node (lf 85837127663781805736280076) (lf 9371765723749927010320) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105529) (lf 7896044233139708969014) (lf 2105529) (lf 2105529)) (node (lf 1777825) (lf 9224470992137856385036) (lf 1777825) (lf 1777825)) (lf 3375377)) (node (node (lf 3959808011) (lf 8043555121041219354652) (lf 3959808011) (lf 3959808011)) (node (lf 12322920488879407095882) (lf 9372062999808240975958) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 16980418733) (lf 1044950569250865174) (lf 16980418733) (lf 16980418733)) (lf 3375425)) (node (node (lf 64324987412517) (lf 7822239229252087496734) (lf 64324987412517) (lf 64324987412517)) (node (lf 14832804037) (lf 1157559254988521498) (lf 14832804037) (lf 14832804037)) (node (lf 9298276040563618513108) (lf 7453367409167124955186) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3285391))) (node (node (node (lf 11879456909) (lf 1144014369366499382) (lf 11879456909) (lf 11879456909)) (node (lf 12685058205) (lf 7527109346167288709164) (lf 12685058205) (lf 12685058205)) (node (lf 16980353237) (lf 945832893064790028) (lf 16980353237) (lf 16980353237)) (lf 69826975227999)) (node (node (lf 86441664369572614550765582) (lf 7600770210677578252312) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 125907840344261) (lf 9371909859828724056118) (lf 125907840344261) (lf 125907840344261)) (node (lf 2007269) (lf 135247849373710) (lf 2007269) (lf 2007269)) (lf 3522841)) (node (node (lf 846773498580074636) (lf 7379535384781250838556) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7583965263) (lf 725164211797442572) (lf 7583965263) (lf 7583965263)) (node (lf 140203907735783) (lf 8560090975604278968346) (lf 140203907735783) (lf 140203907735783)) (lf 3539273)) (node (node (lf 30239992635415) (lf 8043699237328807100446) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 1056806) (lf 1777753) (lf 1777753)) (node (lf 136905775538359) (lf 9224317890641246437426) (lf 136905775538359) (lf 136905775538359)) (lf 3342711))))) (node (node (node (node (node (lf 2483134469) (lf 3506553) (lf 2483134469) (lf 2483134469)) (node (lf 135802505322675) (lf 8043735266125826129950) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973385289) (lf 141303216980006) (lf 5973385289) (lf 5973385289)) (node (lf 136905775440055) (lf 130855037943876) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 14295670937) (lf 1116994970222878778) (lf 14295670937) (lf 14295670937)) (node (lf 1564735) (lf 9298122878036193493036) (lf 1564735) (lf 1564735)) (node (lf 6376087639) (lf 909804095509020684) (lf 6376087639) (lf 6376087639)) (lf 140204578889951)) (node (node (lf 999903581619609754) (lf 9371657641756916432920) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1646665) (lf 9372062982216054931510) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 1071954575231434766) (lf 15369543845) (lf 15369543845)) (lf 3375389)) (node (node (lf 7449468967) (lf 9150422815860589019164) (lf 7449468967) (lf 7449468967)) (node (lf 7583965257) (lf 882794047046451212) (lf 7583965257) (lf 7583965257)) (node (lf 132507191861423) (lf 111061009776666) (lf 132507191861423) (lf 132507191861423)) (lf 3293515))) (node (node (node (lf 106507) (lf 3359103) (lf 106507) (lf 106507)) (node (lf 12416639145) (lf 7379481348182792060968) (lf 12416639145) (lf 12416639145)) (node (lf 1794139) (lf 17248583748) (lf 1794139) (lf 1794139)) (node (lf 66528440393785) (lf 135254024044626) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10330573028833030774806) (lf 7895891089861657165840) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12819226783) (lf 7600959373956556062766) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 882782497342275596) (lf 14967038111) (lf 14967038111)) (lf 2105597)) (node (node (lf 1315079681179164676) (lf 9372080980121890029592) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1053962173398221003) (lf 9298122893429356281928) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 136905372803241) (lf 1126034055449444366) (lf 136905372803241) (lf 136905372803241)) (lf 3227943)) (node (node (lf 7583703085) (lf 9371909845535072895004) (lf 7583703085) (lf 7583703085)) (node (lf 1522266157712302146) (lf 141303216979982) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 16175145169) (lf 7453367401470543560740) (lf 16175145169) (lf 16175145169)) (lf 3293523))) (node (node (node (lf 42333143932933) (lf 711654507528044572) (lf 42333143932933) (lf 42333143932933)) (node (lf 94905178124558541550665754) (lf 7896107275837910876200) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245066907) (lf 17248977012) (lf 122610245066907) (lf 122610245066907)) (lf 1702429936633724986)) (node (node (lf 120409073885339) (lf 9297870661063897497616) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564861) (lf 9371927869829187059758) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 130851279847436) (lf 1827037) (lf 1827037)) (lf 3449251)) (node (node (lf 57727649128485) (lf 9371657643955939688476) (lf 57727649128485) (lf 57727649128485)) (node (lf 13758980237) (lf 9372062995410194464846) (lf 13758980237) (lf 13758980237)) (node (lf 16175161517) (lf 945863679390810134) (lf 16175161517) (lf 16175161517)) (lf 3195187)) (node (node (lf 168228903354419) (lf 7895981169550786134046) (lf 168228903354419) (lf 168228903354419)) (node (lf 119311307530437) (lf 141297579245594) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727597867061) (lf 13556596774) (lf 68727597867061) (lf 68727597867061)) (lf 3514795))) (node (node (node (lf 43433863553039) (lf 837765192699297838) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094124061) (lf 9298122875837170237480) (lf 4094124061) (lf 4094124061)) (node (lf 6241820749) (lf 1157562558757945448) (lf 6241820749) (lf 6241820749)) (lf 14020102025499227619420)) (node (node (lf 8117414157133615939724) (lf 9298239956233342550032) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 565315) (lf 9371846809433940754486) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 180238) (lf 1892581) (lf 1892581)) (lf 3522833)) (node (node (lf 163831125229578) (lf 8043564128240474112028) (lf 163831125229578) (lf 163831125229578)) (node (lf 131405666967755) (lf 9372081028500401651824) (lf 131405666967755) (lf 131405666967755)) (node (lf 1080992568731861164) (lf 90170288537626) (lf 1080992568731861164) (lf 1080992568731861164)) (lf 3522881)) (node (node (lf 12685058227) (lf 7600896314765679738910) (lf 12685058227) (lf 12685058227)) (node (lf 65426781003799) (lf 882795697723179044) (lf 65426781003799) (lf 65426781003799)) (node (lf 9298276040562678857908) (lf 127555295051826) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 3457393)))) (node (node (node (node (lf 1384593) (lf 3219847) (lf 1384593) (lf 1384593)) (node (lf 135252279746738) (lf 8855401012569777553438) (lf 135252279746738) (lf 135252279746738)) (node (lf 5973286937) (lf 882803394304573490) (lf 5973286937) (lf 5973286937)) (node (lf 140204310323415) (lf 9224281871739832057924) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14228553880) (lf 963880277192015939) (lf 14228553880) (lf 14228553880)) (node (lf 4228309039) (lf 7600878309163263246382) (lf 4228309039) (lf 4228309039)) (node (lf 6376054863) (lf 6051225687487578062860) (lf 6376054863) (lf 6376054863)) (lf 140204578693311)) (node (node (lf 270365) (lf 9297978751853001097240) (lf 270365) (lf 270365)) (node (lf 12101532535098593321028) (lf 9371864826031473524794) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 135255904026855) (lf 1126007667169984526) (lf 135255904026855) (lf 135255904026855)) (lf 3490077)) (node (node (lf 12752126127) (lf 9371846795140289593372) (lf 12752126127) (lf 12752126127)) (node (lf 14027448521) (lf 909815644810723340) (lf 14027448521) (lf 14027448521)) (node (lf 9372026984762366017742) (lf 134150754304026) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3457357))) (node (node (node (lf 5033287691) (lf 3473791) (lf 5033287691) (lf 5033287691)) (node (lf 12416622745) (lf 8855220874082240544808) (lf 12416622745) (lf 12416622745)) (node (lf 67626341195803) (lf 1157555959272161348) (lf 67626341195803) (lf 67626341195803)) (node (lf 136905775554793) (lf 135255500439656) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1269787) (lf 6862891436130552741904) (lf 1269787) (lf 1269787)) (node (lf 516157) (lf 9371864819434403758126) (lf 516157) (lf 516157)) (node (lf 9371950412022486253726) (lf 97865930522636) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3187075)) (node (node (lf 98967590600869) (lf 6641539521041959993372) (lf 98967590600869) (lf 98967590600869)) (node (lf 128657491869899) (lf 9372081006510169096264) (lf 128657491869899) (lf 128657491869899)) (node (lf 9150666052579048063144) (lf 1044919782924828694) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3424553)) (node (node (lf 11879702701) (lf 9371927859933582409756) (lf 11879702701) (lf 11879702701)) (node (lf 133605361377491) (lf 17247289366) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846332147) (lf 127554355527716) (lf 16846332147) (lf 16846332147)) (lf 3424597))) (node (node (node (lf 81000834017453136196747268) (lf 783713201077731358) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 138001528610995) (lf 9371864816135868874792) (lf 138001528610995) (lf 138001528610995)) (node (lf 138003407855819) (lf 1157540566511796298) (lf 138003407855819) (lf 138003407855819)) (lf 140204578660539)) (node (node (lf 981886983952629915) (lf 9297915697060171284496) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105535) (lf 9372062977818008420398) (lf 2105535) (lf 2105535)) (node (lf 1826977) (lf 8560199054298754662412) (lf 1826977) (lf 1826977)) (lf 3383707)) (node (node (lf 11879653541) (lf 7600815248872875294748) (lf 11879653541) (lf 11879653541)) (node (lf 14832738501) (lf 9371909876321398472788) (lf 14832738501) (lf 14832738501)) (node (lf 16980517093) (lf 15570108438) (lf 16980517093) (lf 16980517093)) (lf 3326259)) (node (node (lf 133602945179827) (lf 8043564129339985739806) (lf 133602945179827) (lf 133602945179827)) (node (lf 134704470319301) (lf 1157532866709061658) (lf 134704470319301) (lf 134704470319301)) (node (lf 1675405039931916340) (lf 16375513126) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3228003))) (node (node (node (lf 9961593097067841052682) (lf 1116988373153112110) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 4094009373) (lf 9372026945722454507560) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 1157562559563251828) (lf 6241755165) (lf 6241755165)) (lf 14020102025498824769596)) (node (node (lf 52228882915351) (lf 5829873772398985314328) (lf 52228882915351) (lf 52228882915351)) (node (lf 46734412161093) (lf 9371873831031705026614) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 10334978062) (lf 1990887) (lf 1990887)) (lf 3293463)) (node (node (lf 11068316686594672459788) (lf 7379517370382741323804) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 130855844045002) (lf 141302814277665) (lf 130855844045002) (lf 130855844045002)) (node (lf 1957999) (lf 9002749782979330211866) (lf 1957999) (lf 1957999)) (lf 3260741)) (node (node (lf 12416622757) (lf 8855274911780210950174) (lf 12416622757) (lf 12416622757)) (node (lf 135804653068499) (lf 1157555957124677668) (lf 135804653068499) (lf 135804653068499)) (node (lf 66528440148023) (lf 7748542335944778924082) (lf 66528440148023) (lf 66528440148023)) (lf 3178869)))) (node (node (node (node (lf 1646761) (lf 3342715) (lf 1646761) (lf 1646761)) (node (lf 3825655849) (lf 9150566932148176764958) (lf 3825655849) (lf 3825655849)) (node (lf 16711885015) (lf 1157540564901183538) (lf 16711885015) (lf 16711885015)) (node (lf 9372063017957968363734) (lf 127556905664586) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 47830836387863) (lf 963883575726948419) (lf 47830836387863) (lf 47830836387863)) (node (lf 8523341871) (lf 9297978763947629002798) (lf 8523341871) (lf 8523341871)) (node (lf 6375989279) (lf 9224065668171392303116) (lf 6375989279) (lf 6375989279)) (lf 9445881521099197104318)) (node (node (lf 1319069) (lf 7896044216647034552344) (lf 1319069) (lf 1319069)) (node (lf 14564270277) (lf 9150566947541339553850) (lf 14564270277) (lf 14564270277)) (node (lf 62129453998121) (lf 15972810766) (lf 62129453998121) (lf 62129453998121)) (lf 3490079)) (node (node (lf 130854635831471) (lf 8043708243428550230044) (lf 130854635831471) (lf 130854635831471)) (node (lf 16174948557) (lf 1157559254048997388) (lf 16174948557) (lf 16174948557)) (node (lf 9372022478413690945710) (lf 9003056027753991962650) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3440975))) (node (node (node (lf 1155085) (lf 783705504496336912) (lf 1155085) (lf 1155085)) (node (lf 1531963) (lf 7379517376979811090472) (lf 1531963) (lf 1531963)) (node (lf 67626072629275) (lf 1126007669787672644) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445854497302006923448) (lf 137454926381166) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 50031738724379) (lf 6198817656675055681552) (lf 50031738724379) (lf 50031738724379)) (node (lf 499769) (lf 9371873826633658515502) (lf 499769) (lf 499769)) (node (lf 778273) (lf 107761535320076) (lf 778273) (lf 778273)) (lf 3252619)) (node (node (lf 30239724216359) (lf 7526983236581629083676) (lf 30239724216359) (lf 30239724216359)) (node (lf 12249052440094493458500) (lf 9371909871923351961676) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 9150666052578913616040) (lf 945846087204503574) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3195179)) (node (node (lf 11879686289) (lf 6862945487022662680606) (lf 11879686289) (lf 11879686289)) (node (lf 133055538430163) (lf 141302814277654) (lf 133055538430163) (lf 133055538430163)) (node (lf 16577880275) (lf 137449960325156) (lf 16577880275) (lf 16577880275)) (lf 3539287))) (node (node (node (lf 112711552966797) (lf 918821190502998046) (lf 112711552966797) (lf 112711552966797)) (node (lf 1126004373065261234) (lf 9298086847040151207976) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9224371956933029675210) (lf 1157560357721391178) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 9372081034555501134010)) (node (node (lf 33537051025421) (lf 9297942718657935556624) (lf 33537051025421) (lf 33537051025421)) (node (lf 2105533) (lf 9371864822732938641460) (lf 2105533) (lf 2105533)) (node (lf 1810593) (lf 9002956940865608237068) (lf 1810593) (lf 1810593)) (lf 3244303)) (node (node (lf 3959808045) (lf 9297915703657241051164) (lf 3959808045) (lf 3959808045)) (node (lf 1695823) (lf 9371927891819419615318) (lf 1695823) (lf 1695823)) (node (lf 16980517037) (lf 945866977925742614) (lf 16980517037) (lf 16980517037)) (lf 3522871)) (node (node (lf 133053390684339) (lf 6863008537417445982238) (lf 133053390684339) (lf 133053390684339)) (node (lf 14564368581) (lf 1157540563290570778) (lf 14564368581) (lf 14564368581)) (node (lf 136905641074869) (lf 1108000964973576230) (lf 136905641074869) (lf 136905641074869)) (lf 3211631))) (node (node (node (lf 82209907429036952849072140) (lf 963870381587324982) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685107373) (lf 8855220876281263800364) (lf 12685107373) (lf 12685107373)) (node (lf 16980353243) (lf 801717702841450508) (lf 16980353243) (lf 16980353243)) (lf 9445872513900345000124)) (node (node (lf 34636696838159) (lf 8043483061248158040088) (lf 34636696838159) (lf 34636696838159)) (node (lf 11953868501719538221060) (lf 8855401025763917086774) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16443580645) (lf 11006148622) (lf 16443580645) (lf 16443580645)) (lf 3424537)) (node (node (lf 12684992677) (lf 8855256896282189807644) (lf 12684992677) (lf 12684992677)) (node (lf 1712209) (lf 88520081391628) (lf 1712209) (lf 1712209)) (node (lf 69826438094895) (lf 7231925402294775332890) (lf 69826438094895) (lf 69826438094895)) (lf 3408201)) (node (node (lf 16443154597) (lf 7896107270340352737310) (lf 16443154597) (lf 16443154597)) (node (lf 135254427492562) (lf 141299189956646) (lf 135254427492562) (lf 135254427492562)) (node (lf 1684415537855774774) (lf 8560235103986494619698) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 3252619)))) (node (node (node (node (lf 13490266265) (lf 3441021) (lf 13490266265) (lf 13490266265)) (node (lf 3825541145) (lf 9372026940224896368670) (lf 3825541145) (lf 3825541145)) (node (lf 14564368537) (lf 1157560356110778418) (lf 14564368537) (lf 14564368537)) (node (lf 9372058511608756486326) (lf 137452510462026) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1252047979033116695) (lf 1144031961552699459) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12819325087) (lf 8855274920576303972398) (lf 12819325087) (lf 12819325087)) (node (lf 17114587355) (lf 90169349013516) (lf 17114587355) (lf 17114587355)) (lf 1056893)) (node (node (lf 24741763391493) (lf 7896161310237346398232) (lf 24741763391493) (lf 24741763391493)) (node (lf 12175202411205714526218) (lf 9372062984415078187066) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 136904835915977) (lf 945866977925742606) (lf 136904835915977) (lf 136904835915977)) (lf 3309861)) (node (node (lf 3288719401) (lf 9371900838335818137628) (lf 3288719401) (lf 3288719401)) (node (lf 1728595) (lf 1318926) (lf 1728595) (lf 1728595)) (node (lf 13577380161131920359472) (lf 11006165028) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3162451))) (node (node (node (lf 24740957921293) (lf 711652308504789016) (lf 24740957921293) (lf 24740957921293)) (node (lf 3959840795) (lf 9371765736944066543656) (lf 3959840795) (lf 3959840795)) (node (lf 121510733373595) (lf 17248698450) (lf 121510733373595) (lf 121510733373595)) (node (lf 69827377979451) (lf 9002956974950468698186) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10404369013426366930954) (lf 7526983229984559317008) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1056825) (lf 9371900848231422787630) (lf 1056825) (lf 1056825)) (node (lf 1056857) (lf 9002893890470824935436) (lf 1056857) (lf 1056857)) (lf 3318163)) (node (node (lf 161631833538599) (lf 8043492070646436053020) (lf 161631833538599) (lf 161631833538599)) (node (lf 121509793849541) (lf 9372081008709192351820) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846282987) (lf 11945787414) (lf 16846282987) (lf 16846282987)) (lf 3326251)) (node (node (lf 16174686353) (lf 8043537107742221467678) (lf 16174686353) (lf 16174686353)) (node (lf 102762974726248130400632900) (lf 141304022384662) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16309182643) (lf 882803388063301670) (lf 16309182643) (lf 16309182643)) (lf 3408225))) (node (node (node (lf 112161730035853) (lf 1080950779504255006) (lf 112161730035853) (lf 112161730035853)) (node (lf 1126004372998078618) (lf 9150539916047970631720) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6241869909) (lf 1126015366369067090) (lf 6241869909) (lf 6241869909)) (lf 9372076526007534436538)) (node (node (lf 10478164998020239958028) (lf 8043618164838932889616) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1450145) (lf 8043618185729653817398) (lf 1450145) (lf 1450145)) (node (lf 2105553) (lf 9224479999337111142412) (lf 2105553) (lf 2105553)) (lf 3408145)) (node (node (lf 1342104577880981514) (lf 9297933718055750565916) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 12322848423588720623630) (lf 9372081014206750490710) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 15369609389) (lf 1108000964973576214) (lf 15369609389) (lf 15369609389)) (lf 3408193)) (node (node (lf 11363716799950966136882) (lf 8043600158137004769310) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16443416773) (lf 1157560354500165658) (lf 16443416773) (lf 16443416773)) (node (lf 9298276040563618513076) (lf 7748515314347014651954) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3342703))) (node (node (node (lf 14026940557) (lf 918836583665786938) (lf 14026940557) (lf 14026940557)) (node (lf 16980091061) (lf 8043618180232095678508) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 693631310174011404) (lf 16980353229) (lf 16980353229)) (lf 115457138711704186634616894)) (node (node (lf 122608365592731) (lf 7822131139562495524888) (lf 122608365592731) (lf 122608365592731)) (node (lf 116561924391109) (lf 9371927874227233570870) (lf 116561924391109) (lf 116561924391109)) (node (lf 1876165) (lf 882803388063301646) (lf 1876165) (lf 1876165)) (lf 3244315)) (node (node (lf 1433647) (lf 7527109337371195686940) (lf 1433647) (lf 1433647)) (node (lf 5436465169) (lf 1157509776025010188) (lf 5436465169) (lf 5436465169)) (node (lf 132507192058063) (lf 9002812833374113513498) (lf 132507192058063) (lf 132507192058063)) (lf 3162443)) (node (node (lf 65424633258023) (lf 7896134291938117009438) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401685) (lf 2105382) (lf 5973401685) (lf 5973401685)) (node (lf 140204444672231) (lf 9224471013028577312818) (lf 140204444672231) (lf 140204444672231)) (lf 3408249))))))
set_option maxRecDepth 524288 in
private def p25278 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d42778c0c10f461bfe3fb86fe9ddf13e41814eed8a7615aa775c3df03f13ba629586389dcf14ec2b34ee5836a09ec095817c9dc7200c3a94ee18b6a13ca76fc12b1dbb09ec0fc4edb89ea13ca080c11502013b6629d84f29daf1c0476ac7dd0e753b4e0f481d69da307a40454c51863e31440b24ecf8b7a13ca766c115053e04023d0c7a10e493b2e3c187a29d7309cc75c4ec98a1a13ca763c0731d8b1c9c761c7f70dad1a0e34e84910d053b060f481d49d7f1a14286861e9d7b14fc2794ebb8d3a1a0a75cc69f08e20b1406f875f1d6f20743844eb3858a1f9c3f487629d5f0f441db4ead8b6e0ee2754c7f710213a9628284f29d3316e427947b390521eca73bc7e11cab20a43ca4c5b98a239d2617c1f7026930ae758813a98371f342724c178e521bb63ee86ec8d6b1ad40024c15864631440b34c11805a300e0c2816697af394c731473f9d0e1c8a361c6c30e7d29ae361877282c3058429f86a70d4a29ac2de865517a62f5c1758e43089e30fa5ebc53f0d4e1a942de8657006208dc5eb8e6097df1cf435fc0050d7b1afc35e4bd7830a2e825e1c32318a2398a5c4c6c30e5929ae0b08a6b0b6a143474c46d5901e1b525bfce97027d29ae16781610a7e1a9c35282d714d630545bf844f187e312475c8bd296ff0b3c0b0853f0d4e1a9426a84cd05ae11642dd8ea48f43203c3d04a6b84aa196a3c1c7f70f05058635386a505ae0b3c29d81610cb619542de825490ef0be43b586af0d5b1ab400247d1801604a21d3c0070251058629d86a70d4a109c53587d110ee13ac32b8161074d297e17583bd1d550e9e62d82eb185e1aa435384db09aa0b8416e84fd0a0213d41f08c6917de055463083bd001605145308a5f074e171c3d4812715771b0c3904161846e05845eb8c2b00620b9c6018e6082c308dc26a84cd08b214040b08abb178505860c386ab0d4e05840b4816d0ad20d1c55d8b7e82c30bac729816095770bac72a48778fa22e2443b84d514d6109c29d86a90d4a136c17082dd059e064427985af0b6a16f41f08c1f0416305c60d8c1d1822061c1de8eb3157e17b455d47d1971221dc53584270a760b841678ea909fe064427985bd18360bac35486a505ba0b3c2da85bd183e082c27281870fa23acc35d87a51cee0ea2754cc170b7a13fc2794b8994d62e2461f4e658d561a9c7574b898a761a9c35284ef0cae399427384d5099a29ac22c86a91cd22e22753c2eb074d1cd6743873497130bac2738427171231a475583bd1d6d2e261758237171239545ee4b89884e2e223cfce6d0f3d2e2627382eb09ca1f3c3e886b70d761ce43d28b89077a0e9a732c53b0d4e1a942778ea698bb001473281288f4f1eec3d34b058fba1e9243bca6b0382133426d82dd059e3aa42d785b504162c145eb8c5d03fe0fc443b8eac960b2c145ee8c6d1d730bac756c23f1d352c1675681c1059e0b741058b0497131aac35385630aca0d041a38169179e2e24012818702c53ade35586a71d5e30ba582c427160a1aec3e88eb585d61392582c2eb0d521a9c3a587a5038e2c141d34eb385d61aa4352818709ca2a6454a87d10bd61aec3d283a89d631394392880f0f993abe1a085629d5b07fc6244eab874e1e9435d8e8a9d53070429d86a70d4a3a9e16b82cf1d4b095432b4ea385d60ea40e58ea18f4e1eec3a64e9f831a04fa43bc6a90d4a0bac43c887d10ee17ac62e4a6b8a761a9c35285bb089e29ac32b4e9d828a04f274dc1ff1cf7139473d81ca9d331aa435282dd059e082430c4b058b92172c5824e978e4a1acc3a381ca9d2b391c3a34e93838e3a463a386b30e4a04f2747c1fd17753a360ff81ca9d171f442724e898e8a3a1e405871a9d0b3a04741ce7b09c93a060ee81c88da3202c3684c2985d230a273fc6a90d4e0f4c2ee4e7d89ca072473dc7d11cbb1f743a54c538fee1ad2535c4270d561a9c53584e71cba314c2b14e7987a20c12629cc5305d20cc47388e7498d7142c6354e778bde2b3e2f88ace9ceb0ba401a83209ce71aa435381eb0bbd392e738832294d708dc2798a6b1ce5314639e87878f761e1a614ce7106412fce39b86b30e4a04ea535c2cf05c2064435486a509fa13fc28084f514d618640fd81871c963142535ca6b030e314439c86b70f9e39d46148bf3028a3192614c6a9185221bc2724e7597e205146314c51830e39140b3803517a930a63118e7505d23142535c2dd05c205545358e77185230d461982e91ce939de16e82e102aa29ac35586a705ce39dc5ef8bf318da31940c38e45001628bc51987350a261714357876b05ed39de53586a51cea2f740c38e45146a1cdc2f686b30e4a04e273ac6231caa2f62535c6ab0d521a945388a6b0ae628c2739c4f3084e1aac3538c53006a0ba427f850109ea30bc5f78c610016051427287cb0f9e1abc35b871b0f0604941908169066215a2738ce5b0f0539be0ec81fb027d39b6405876a9cd70ba42724e6983da177a733c127000a399638d880b0d59398e01881669cc3139472881669cbf1fdc39c4bdb97b6314c2198c5a9cbb390c11b8e5517a5396e35b8e598f9e1392546c6a90d4e2a3455985c71569395e0c38c449cab3914729c4e51ca31ce4727c7f70f9d39360c38e451c9704fc724c7371c8f203c3924e458062061c0b34e4385d230ea601cc5b030e300a1d1c2eb0745) (q (ReplayFast.packedGroup 6 0x170c2e285c715ea2b4c1f0808701120bb41a082fb122225ec573811108e209cc3b886c50e12206c06d866d015e116457f8435086e313a3b8c6a50d562c0c1c3877706111dae57486a50d522c1c3558b030d4e2c2434d876b12f611c4139873f0cde0af41108223103628fc48886c50fc6167c1c3801f15cd1dae57486a50d522c1c34d876b0c5a1ffc40386c50d96206c37d87711222200608880a88f2306b41c5859e8ee31a9c3528b090d3602140418af515a611a4136c26d0cdd1dae111821d1222020c569473f84e611c4316866f0e631ffc357c81d1035060e35286a9160e060c51f8221073e1a9c5748b090d361cfc357876b0d4a1aac58181ab0d522c1c1108ae90d36053439787310d8e1b243f286f90b3e130c1c3838b01522b9c46e801b12211dae34d86a70d4a2c243548b0715d20e7c0c18a3f04421cfc35786ab160606ac25e859f0fca1b1c397814c8e7f171420484690c5a0f0c3c887fe8d5f060c35586a702de158c198856502d22ba435286a9160e2c2443e8af50d5e0f4c1e88c63185a171c005872105f11abe3528af5023a1aa45838a3f04420cc43538b0910fa1aac297850b0a6e13bc18382fb0d5e076c2e385df0ed51abe3528af50d522c1c3538b0910fa2b4c39f8c3516da39fc0438089186624444bd8625015211c413986f509ca1b143e587090d5e037c38d83a68e7f0bcc00587218ee62aec0944183830616c473f46b38e7e04f22cac7bb0ee1060e35286a9160e005c573840d0d560504353816f0ac60cc42b2816915d22c2443e82dd03062b4c76f812b0b7e13cc0ec82370d66171457a83d1010e0224488897b0b2a2fb4616812300161c8453582f88b2b1a9c3528b0904e611c43548b07044604440b786ab0aca04ac05486f50d8a1c2406f80370b291ace631850b181231b43e78c6f027a1c9439486b30d7620343fc86470bee109c1f183b883071a943548b0715ce10343558b03070e1a9c5748b090d360b8416785c7043a318c316852d0a1220046048c690d8e1f942cf818303222a625f8c2fb06352ba635286a9160e1aac5818515147e144c00b8ae695c7200c40f46fd8d9a1bf23a9c12b02a9078629e84ed09d21aac35486a709be14bc296812b1e0615b20b7c4e90d4a1aa458386a716121a6c5f8811d02de2b4c09a85c704da08742a681e115d21d4c23686c7103e19ba0b7cbf11e5205bc29d853d09da13a435286a9160e1aac58186a71612137c16b82cf03d2095c5718eb70b8a2bd47968f030ada04ac51f852f0a2a3caa796c6a5059e0b5c12b8ae30d522c1c3558b0315ce14b42898f2b983209046334f2989e213a435486a703ee177a5f8c53b09e213a435286a9160e1a9c584869b05ae0b3c7958ad30bbe171c136821d18de2fc42a68ae908da19bc40f86c70ea6077c0e0824104ae2b8a5f8c6a50d522c1c3538b091e523cac56985c709d213c42ef86ab160621f42b68bf106620d4463185130ed53ca629e84f109d21aac35486a709be135417082d702fa15b41aa8f2907be1772794cf2d1e513cae29e853909e213a435486a71e6217747968f2b18d13cc629d853d0d4e1a9458484d5099a0b5c1678087011224444bd8f3104b611745718aff016e19045f14f2d8a7613c435286a9160e1a9c58482dd05ae0b3c2e285c715ea2b4c043808903f20764488897b04b6044411184111e593cc635286a9160e104411181110d4e2c244bd8f2d88e209cc0578a7b81b61d0638486c50dea02a20b7c53b09d200dc35286a9160e1aac58186a716120b5c167811d02f229ec09a81a704e205bc0f4874104ae1b24571870d1d6e171457a8087011224444bd811108e2037a75bcc6f048230725f8c595006e144435286a9160e1a9c584887d0d561a6c53d85650ada09c427684f106620d44297852d060e3cb43b585dd0bbe021c044891112f60444111841108e218b406f8eb70ffd1dae6198bf100160bd4272876b1e5f202c3e54f2d8d4a1aa458386a7161217142e38af515a6022400e80588b2b1a943548b070d4e2c2435584df09aa0b8416b817d0aca15b427684f10a7a14b41aa82fb0bba2bd42e28f288b27165427685929e571a943558b0309be133417082cf0ade06541b88a990aea2bba794cb970d4a0b8416b8bf102fa05b453d47cf8b761f3a793c5bd04a60762792c2e9005e0c7a791c5051ce716cc7394f218d561a9c29c85628f4b00143d287dd0d713c7e286858e9e3b094c0654f1b9cbe1e8a735ceb1027d1f3e35386a50caa114c0b0473983fa2dfa35bc7390d6e1f3c7354f1982d2394278bc6a50952138a78ac5270c713c4e23284871ded257e789826904ca257a789c95b04e2262277bcef701bd3c4616784cd020d3c3e27c83049e1b131433f88270f793c2e28381329e1313ec0994f078b7a0752780c5af09e53bfe1c7849d1e023bfc27183251e0b106c1824f0385f611ec1aa4f0188e611d4182475f8ebe0b12728c4e51ca2058a77fc38f06d93bce27f83028c3b3bcc162461b8c3613bc30e4efd8b72075a77dc6cd0f913be636388009def1314384881d0f7d289651f829714491f1622f84870f893bd608b848100ae039a3e2c3ff074213141e087bf0f2320743d647438d961f14262433b84e211b40b7833b0e861f1c3c84ef38eba209e41488268dd3203c3744dbd9b7a10cc6dd4751903a) (ReplayFast.packedGroup 6 0x1c4626682e3059e042221cc4df09aa0d5418e86a90d4a29ac5108a71168e0c945b180b5091a2f3c06d83bd0e2210e436687b894e31a9435486ab16ca003400a801311d62cb4538853500ca145c5d14a6b899a0b8c167810490531aa435287c5136609cc3d6846907761a9c34d84d5099a0b5c167866f10461b2c38780db015e311c27e85e70bba16bc2d8825908b62c7c05b8b628f8b1aa435285db01062b6c2e58c468f5b1aa4352810f022226cc49285db01062dc42e58ada81870eec35486a509fe0c0c53580c30222044c492801b11d5030e35486a514d60eec27f83030186102c00a89248e271f841d0c8290e25030e5358a4d06820bb4234869b01860e843d68ad709891eb652682ed068229ac06183bb09fe0c0c3d686a90d4a137c26687c516c62b8c5108497155d2b8e062801501191f1635486a509be13342448aae8f5b11a435486a50d36135426687ad16c6116422e839f0c760f043368ae30f5d1eb635486a5099a0b8c167848d020a28821d0c4690d521a9434d84db09aa13343df86c50f5a206c1e0866d073e18ec22b8b6307420fcc5ae40c38d521a94234869b09b6133416b827304d209c44d98b1f15163bd406380c316c628842468ad7098a1f143df8b5d0d8a1eb41e0839f07e52b5e35286a90d562d9426f84cd06fa2abe1b68b4694d70eec27f8a4d06a21aac35486a705c20b5c2e28c470bc217740fb84f102fa1592526c3bb15322abc00f801d0d4a137c26d82e105ba2b5c28084f5063629ac2e28c3318c60bbc28a815514992b5e00f86a70d5600742b184ed188e171456b8a6b94d6309a56bc6ab0d522b4e29780170a592abe00f801d07761aac35486a509be136c17082cf16ca171454c8c3305de2cac18d84f51e4230246348191030e2b3254cc4ff060929ae35486a509be136c17682ef06362cb2527c0a90ee2037a51fc7470feb203c3fa49939d42071a48dc7a50749238635c800491bb14142ef480d848207222f3c6a90d4e179a3e5c51914dd05362828132803f007c35586a709fa158c278814c8eef145452645db8d521a9c04280830bc1100e2f78b5a829b1aa435385df0112177200fc6ab0d521a9c352801f16ce2da40a68a730a2a310427b814d0d4e1aac35487ca829b0e0c35386a5003e26d43558b67003a1aa426f84cd05c20b741678155001e005c27b852d029a23b42848041032e0dcc5c98ad10aea2d221c1c1f70a0a022c0098132803f0e0c046809103ee003402d801e87071ddc1e981f70bb607b404386270d561aa435382e105ba20341c181550e8214b21c1c2dd059e08240b786a90d4a136c26683f30c3621f41718109003a1aac353869b09be135417082d70042020401b85631e4214ec29e819706e6095c22b80cb08060e0c46e85ef165a24944d98b63081e04441398f1291bb1a945628b4116ae15d45ed487d983e3a3c60544038d561aa4352869b16ca2d6c50f89b116562d84201810d04e60e04789480d8d561aa435384df09b6005c18d87cb8a5e1d062768562829b003c02d801709ee1aac35486a70ed614b4044814c8c4f0f7c313472f85ba0b5c775466386320c022f3c5b31cd114de0fe816e83c31b34373418985c20b3c0c8414d89de177a096c505185d03763e584e4803b1aa43528b3d0d562cec35382e105ae0b3c2b4801d01ba04b427e856309da14ec0be8ee50a5e3c8c52782570a2a3cac587412d803a1a9c355856905c20b5c29b817d0d4a1aa459e86a7167e171459980dd003a1aac2b48b3b0d360b84167811d025604b452785631e4208840d585150a7607845b78c6118ce198c0a6872f0d8e1d841628189032a2aba29bc0dd003a1a9c35585690d4a1aa459e8b3b003e04ac0968a4f0ac61454276852f18c5037600e86a70d4a1aa459e8b3f15ae1ddc2e3801f0a023c8463486a505c20b3c0c88c09030e2aba00fc6a70d5614dc2b4401d8d561a943548b3d167600dc3a085e701ba2b5c10e877718c62dc428985151642293c00e801f11c2246c0d6838b082218923bbc6ab0d521a9c27e85df09e2158a06ec0370d4e1aac3a086a50d521ddc27e856309e214ec29e85dd01ba02244c94777806e1aac3a085e70d4a1aa459e8b3b18c6144c28a8b21002e293a3a0c6a90d4a2cf43538b3f0b8e171456b8b330112021c4c9891b021e11c413980df0822088c3a047718e12207437a45e78d4e1aac2b480370d4a2cec34d84df099a0b84167851109ea158c790853b0a7a03744c9805111c2044c0d6838b0b3e1fac36586e500ee06541b88aaf00ce2cc206ec6a50d4e2cfc34d84d5099a0b5c167810f08e209cc33788230d961c3c06e80af04b6117458780b7167115b636487e68ad315b427485688a6f0b8416b817c8a6b14dc27385348bc3179c27585e08e671b34399476b8d561aa435384f70bba13bc29646278a060c12312c07b03071b8436386f7015105be35286a9160e1a9c584869b05ba0b5c1678ae902de139c275850109ea13f430c8b6f18ca318c31385c50b8e189457a8ad3011207e4043897b03b22444238827301521bd436287091036036c33680af0c76096a0b7c16f0d4a1aa458386ab0d4e136c26a84cd0ac6060c3b58403081210342088afd15ea2b9c48882fb07c2021c2ef85ad07e91dae0c186ab0d4e05bc2b18ae90d4a1aa45838b090d36136c26a84cd0ed6))) (q (ReplayFast.packedGroup 6 0x1aac35284cd05c60b3c0828a1f01622d8405a860d12461a9435486ab16ca088c20886a716ce09cc238810f14f5183635286ab059e13341718105143e02d4353835f96ce09cc238810f0d361832058c6a70d4a1aac5b3827308e2043c34d80b106be248c306c7570bc3036c2afc70f0d96208c337435f81621a9435582cf099a00641718105143e1a9c5b386a916ca136c26a8097012a2d6c0b7835f0abe2d4c1d5845b07ea150c30686568abf088c208827308e2043c35486a70d360b7416783bb0b8a2f7406d85e103da1c242af820c86bf006435286ab059e13341718105143e025404b86a916ca104405884270d4e2d9c1398471021e08dc1af85e716a617145ee80db0bc207b43858bcb0d8e3a8c314c7af0785179e35286ab059e133400c82e3020a287c3538b670d522d9434d84db09aa10441118097012a2d6c0b783ab07ea116c2f486150c1a18ec27985e70b86171c1f08ad90a0e073439745e784e611c433587310c51157e36285e90ffe18a21afc2d7059e150c12d40b18d4a1aac16784cd00320b8c0828a1f01d60144058835f003a20a4474804116f10d7e18e86ab0d4a0c941af8b448163006407580d501621d5c1c18baa81631aac35288a3003202c426f82e105c6014404088e901d62de401c80050d721aec3a580b301aa248c045809503b607a40e28b9c86bf1a9435582cf099a00641718105143e02cc58e80ef01d6157c40c86cf0f2a1a94355805109be0b8c170808111d20dfc1af455f8d4a1aac16784cd05c6041450f80190d4e1a943558b6704e611c43548b650d360b7416b81a70cde2b642e181f9039a1d5c0b780951245006635286ab00a20b8416b855f003205f454440198d4e1a943558b6708e2043c00c86c50e1209b402884df05c60b8401f808111d1157e35586a50d4e2d9c3548b6504e60064362881b08e21a6c336863b034e2b64384810f05ae0b3c0f4825701b6091458e44038a0e0c0a10ec27308e2007e08780de80331a94355810f0d522d9437a80191246104411180a480331a94355821d15b21ffc3548b650eae021c5dc8b5303da102400c8221002629ba00cc2dd0eae2ee400f805116f60b3c35286a90d562d9434d862d0c5200642f488e9041a00fc0b78a89080616c42af8e7e843b1bd435286ab0d522d943e28923043a103400a8b2a8033006400d80fa843b1a9435486ab16ca08743538b670b8e1a6c3ff86290bd2179a3e5cb5b0bde05ba2f3c6a70d4a1aac5b386a916ca171c0ed82dd059e2ee42f083d3080613f40b785e704111f1610e810f082202923d6c111149d100e35286a90d562d9426d84cd17760fd42014761858a029c3b086f790061bda07bc7610589030e0c78acc80a31a9435486ab16ca03dc4918223082200dc3538b6705ae030c15c827304e226c454480e11dea014400e88e9070a1892061c6a50d521aac5b280f71246088c20880370d4e2d9c06184bb08e211b44d8801d00ae014c54488e9034a189608886248ed71bdc40186e086532d4c0448ad881871a9435580f71246136c26682e3059e042450f83290f5a025c5ad83f90bd21a9435486ab16ca03dc49182230822044401b86a716ce1a6c061876b16a51ec627e8e7e8f5b1a9435486ab16ca03dc49182230822044401b86a716ce1a6c26a84cd176a02943d686f50b861b14384881b04da19ac4d8863b01c211745d6843716c11dde36587b086530d1c194476b81521b2437a85c70eed0ca635286ab099a0b3c1718109143e03dc491801f0f5a025c5ad87c50ed60ca23e2c4df099a1dac1b9854106591eb635286a90d562d9407b89230446104408880370d4e2d9c5dc80a50b8a171c37a8b530eef2b6436280890e1209b44d8476b8d4a1aac26682cf05c6042450f86a716ce1aa45b284db07e60eac2288b530b8a2f745d580eb17711d5e35386a50d562d9c3548b650b8a171c5a9808715b11c4636687568df7062c60340f7806e1aac35286a716ce1aa45b28013002a1c440068a6f0a6a03ec50f88e904422dbc5db8ba3035203dc0758eb917b203844d846c9844618a405488070a6f1f1c37d44399cae2ffa136c27301bd069e2e3826c818b1b2c08886fb0151030e06285c501860eec35586a9034e13d421c85370a162b4a29bcc0917720b74167821118da080c0b744398d561aa435385dd0ed613bc00b852e834f137c26d82dd059e0c6c21c80fb18c62edc60284fd0bce069c60c443985c20b74167801302aa023c0fb81e91772302460e81a7841214da07dc6ab0d4a03ec28987ca81f71aac3528777165503160618a4d08d20eec35586a90d4a2d943d68439124a102c04687c5018a00dc1a3805700a6038454588eb034e1aa4352869b09be13341718f1106da28845a3849700ca131403b86e30f8503163e286a90d4a1a6c26f84d505c60b8416b835501ce14f405786c901020cbc5a388eb018a031c5108b1f092e019414584c501f626ce1d087bc8d931a9435486ab16ca1a6c26f84cd05c60b3c1928b63105223ac0d683730ade166c3f386c90f8613142468109144120a626f82e305c202023e2c6a50d521aac5b284df05c60b841c58ad711d60d1c04047b98dee200c3e044398f5a1aa435280c3149a11a43e289b304e610e441446e38d921b8a21cc6a50d521c4451089b309be13345388b4706da0c941a380cd0871) (q (ReplayFast.packedGroup 6 0x13b435386a5089e19523fcc7dd0ff1204e3ee88128e5b1aac3548a291566145455843f187e21cb4527479598821466354851887e31cb45d084db099a0b8416e82cf07e2082c3ca81970df629da3cac72d059e0b7410584db099a0fc45d084ef09da1a9c35282e1031e20143e58a2f0cae31345ff81850f2a29ac1208c1e94631aac3548a3a945f13bc27686a70d4a0b5c167825704aa115432a472d89b613341f98ba10e5a143437d86a90d4a186c0fd8a7a944f1a9c3528ab7156a2a6c31f8c4c82c30b5c167816104b51f565538c448e5b1cb462445198a3228bc5188513144d1cb626d84cd07e22e8417082cf031e2aac37d879503f631145ff8e9f0e5a1d6c3ea8eb5187d1bee0c286fa95570b74167821109de07540f484ed100a139c35586a70aca2aa627684e70d561a9c17082d702fa0d1c2b14aa786b630ea551c2e7184d2a56094871b89ca3cbc38d47f78fee1f62549c80b0e360492408c6471cb62042527c6a90d4a136c2668a4e8a331aac3548518951704fc35ec0050d7a1caa544cc2303fa2efa53ec4e5000a1af43e94a4f8c1a0fcc30d487d949e2ebc43e820117ed29ee5ff8c3f05d639aa517c5150a2e2aaa28ccac9145e14645544a778f2a312253ac4ef08a20ee2538c4ef03b129ae27684e70d561a9c3528aa5154618f454e83250ac5293e43e81ff04062ec2526ceb1027928ee57b8a3b0a2a2be2521c03505d21a9c3528ab7156a18fc31e8c14944307f473d49b38cf615ea3cac6a90d4a1e52451c6ab0d522acc5588513154d1e563ca88a30bda17ac54948a38d4a1aa43ca816f0bde2b123ebcbef02cd1f3640787d689ab1f54272422189aa133422e82d7059e096c35387cd136631645ea82450312228c11049b3989a00d417489271cc11f3672187cd18b22f541228bd68f9b390c62680350a1a39841228bc717be13943e6880f0e4a04fc1018bac935f0cc473a498b89ce0c02493c24517a5249601a86b702c9248e01a8c5084431a941108ac70c822a92476ca770ae229d2468ca7d12b6010446848eb85ce394a474c4df099a20141b848a3953a18f4551482998b6059200cc5770aea006240dc2e91ce1201e0f48090900b137c26687ff86da1f2a36bc0eb00e6001462986d68fcf0ba45e147cb8d561a9417082cf031e164a054c10f043e02a23e2c6a30356145c2cf47b9836e02023d8c49f0d311e5654a8acf15811d5e1ca847509c51676351859c8e63068c2cd45d98bb211f433b472f8d4e08c42ea863483c70b940f1817c8e3316e41dc470f84e619b2384c4f5095a0aac34c86970dcf16d42858ed88cc713e433146e589fe0c02367c41509460e3c27146cd8a72165a365c4c5136603f2052c405012e029206fc113008211bc06f46c5821e09bc01f80de8d7716c41e983b68d73088c208869b898a1ee405241838226088c208818300f118a61a1805a881b1b9c3b4877c84431a9c35286a916d200641108b2f0a26310435386a5099a0b3c00c86a916d208845978513070e1a6c26f82e10d7223b40d6840d0b3a15bc1b981970c51103635386a50d522da420680190a260e1c3f587c70ef60c32314c6a70d4a2d2400c8ad10aea1b2a110c6c50d7615bc00c86a50d4e0044476838b035a044c3548b690d360b8c26d84cd059e005c00a810914e6249c5118515044210442ce87e70fd2201437c862b014e17a431446cb8d4e1a945a486ab15a2164c0338ba68d8b1a9c3528b490d8a00641be86a50d4e004447681ad02261aa45b4869b05c613341678017021229cc511851500ca167403c86c98fd61b1e3e386e48d8b1a9c352801905c20b3c2b78575032e2b4235dc4df099a0dca35cc6ab0d52004400785348ca306b41c580768c53025c1fc8b5e8bcf0f7c181455f8b5a13dc28584f284db11c42af826c8bc311c413985e08bb71f1c38745c78b5a13ca204c50309e502c605889af131602ec4a340b1816227d405a8b1a86530ca4122823f18450d7e366871886532f8c1208bca820b13f42b240fb9d66167a061c0190d521a9458f8515148502c605b80b3143501461228164803b07dc0be40198d4a1aa43558b65003226c400e80510bb6248c088869b08221b242f484db099a0b74167821107f21f2a028c01d00a20b8c35286ab09be133417082cf01022eac08488e9143e018c061401d8d4a1aac00c89b10d4e2d9c3548b650b8a171c19440198d4e1a943558b6704e611c43548b6501f62d4c00c801d12461044058401d80321a9c35286ab06bd006600c80510d561a9426f84d5099a0b8c16780af020a287c05980b5163a2d8422e84590ca619442f389230eae1ec41e88b97186631541aa8333003903ee00c86a70d4a1aac5b3827308e21aa45b2869b09aa133417182cf0b8a102407d80af020a287c05a8b6108ba116431d839f0cd6207c363862881f71a9435486ab16ca1a9c5b385c504e611c4087869b0bc102c6087822314f5006635286a90d562d9400c8b5308121a9c5b385c5016202bc1398471021e035434d80db011a1c2400980150d8a29bc07d87ff044218b200cc0b10d561a9435c8b6108a202bc00c86a716ce09cc238810f0d36136c26a86bb07c2170c2f046bb8d561a9426d84cd05c60b3c08483f3143e2d6c04b89230eae0f7c62346b9884e133416782e30162035408480cc8c1b0b7416782088163) (ReplayFast.packedGroup 6 0x28c60ee81c6945f06140b14a298f4e1e1c2198e751d4e0cc41dd87ca944f050409847c78f8e13924c9c6bf0e9a071a491c24b1245249e28381349247094417248e98c9213ca451c23702c921f60e385cf0ec61d1240ec2a30211203e0ed81c88bc70eec0ed85e2901707b43e448058d6a1ab472f8e8702ca04a43dfc2370f7d200e0d180f68fe3264c1d247ef838e3a2409447e9845e0b923f3c007024910262d784088fbb08fc3ea47d998361fd42fa47d5839205943e9c1db02d204d23e7c0e100bd1f2e28383048f9316f412981d68f8f1e9c1d247c58b5e3a923e1c1ed03ad1f062de81d68f7f076c0eb47bd8f0e0c8a3ddc0e101211ee62cd87b58ada1d720f1c27b03c51ec60878ef68d73044435c426d821e09b239fc69f0e7d1c2635287088bc3043c2f047af821e3ae2054c40b01511cc635187308f370ba449140a582220292387c69f0e1d069e35081a68d531aa478a4799844e08223cac6a91dd10bce17382f285f30b9c17c462d8d4218b2315c6a10c55036e08780da8cff1a7433f46818d3a1a0217bc2e705ed0bd617382f48cd31a7c334407b822601ea03bc11300ed167e351859e8147044405140a78222029a335c69f0cd519be34f866e8ccf1a7c333466d8d3e19b218fc2e9063d0c86174832086470ba4191459b8d46166a3bdc7c70f351d6e3e3877a8e2f1f1c38b40058eb600123a7c75b0e9d1c163ad87048de31d6c37847038f761c0a377c7bb0ddd1b4e3dd86d28f231fa43cc478f8fd21e3a3c5c8030f691de640187ae8ed3200c3bc475590061d523b3c81d0f151d6640e87588ecb1f743f847018fba1c023b1c80b0fdd13963e984e4898b1f24262475d8f8613123a5c7c109891cb63df84c48e4b1ef426242c58eca0b12360c7630589001636080048d631ac400243a585d60e921d4c2eb075103e608680f880f3044c03c40fd821a03f21c3c3870f891c8e35287b08bb31a9c2ec46fb82361ee2328c1130ca11b6e35187908db308b476f408182360202073c11701cd042608a81088b571aac2d546d78a7a399231cc6a90c711a6635286988c6f1aa431b46358d5218d2081c1150205041e08a81068d2f1a9434b46958d4a1a52349c6a50d2519de353867685030a0477a460d83960b740b244db858a131477d876687e30384068437595261c8a1b7c75d05890ca616287690ecd0b8e0e5816705bb3b543a542cf81d2034a110c4e51c9e1f620ccc37509960dba0c9c193059606620b7c02b0dad058607589cc8247077409140c38eb61b6a035c7bb0db1005e00b80c302820fc45d084ed09be133417082d7059e063c3ca825702c218341b986fb02de1f545ff8a4f00d604ea0b7c6a70d4a2a6c55b8ab5151e18fc5448c0c82c3005c3ca82d7059e095c1f884db099a14343e5880507f2058453a832882c30b3c16e820b0d52136c266887d07f205bc56e85eb15c1005e11083f1174213b426f84cd06e6005c3ea8bff1452293c0b08a7103f60b8a00bcba104421bec26684df06e60b3c170819707e2030c276872d149e1f3c00b87248f9f13bc27686a70d4a094c32b472d8d4e13b427386ab0aca13bc16b82cf1742088437d87cf04b6075c26684df06e6030c39685110e4a04ac55447cf87e22e8427784ed0d4e1a9432b86550f9e28a43f3472d84420b3c17081970186139c16e81551ce604ac5468c63002f005c4514221818613bc17082dd059e1424286815504223b02061c0c304421cb43cac3f109de13b435386a505ae0b3c32b865508a60952396cba10e5a1bec26684df06e60b84167818f07e213b435386a505ba0b5c12b8795149e1f5455b8ab51536310431f850b18e6082c51d479585ae0b3c12b8ba10e5a1bec26684df06e60b840c786ab0d521a941948a9b153e2a845528c4105c615c42f68a7a8443030c1f884ef09da1a9c35284df099a1e541b98221149e1c9422986548e4b133426f8ba106e60b84167818f0df61f54620850b0e4a315c5218c728e4b133426f837305ba0b3c2f48211147508865d087950df6133426f837305c20b3c0c784ef05ae0884514825b03b207ec51382e397421bec5ff813f00d71c944078737189a0b5c167825b05c63c4449386fb05c20b3c0c789cb00d6059a110cba10f2a1bec1f884ef09da1a9c35287d50442195c32a87cf0fcf08dc2138bc7180200b43f3422197421e5437d82208f2b030c396c509188114660fd823703b1030e17082cf1742063c06187950f961bec28c851107e213b426f84cd06e61cb43ea8a4f154d1f2e17082cf1742063c35586a50a1a164c4028c0b183e28bc514818518e60904535479587e20b841678ba1031e13b426f84cd0f2a1f2c1b986fb14ee1cb23e5c3f109b613342868ab110091e5628882e1059e2e840c787cb0df61e523e5c50d100a28a455740c38bd21f2c28883f109b6133428788051452030c5588328818714442f4850f100a1f2c51780c30bd20b3c16e820b0d52136c266887d07f22b842f58a308f9717a428888e90f96143a474c8e914520fc42f484db099a2abc558c3f914e92abe16784ef05ba0b5c12d821103b12aae31185f48f2b1e54553c4cd09be2e841b982e31e22136c18d8aa70e5a27345ec80eb176d2a9e5d084ed09ce39943ea4a7b8a1231aa53bc7d5149f11441974a3b951e1aa43528ab70bda2aca514c3f109de)))) (q (q (ReplayFast.packedGroup 6 0x30e206dc0db01f20e84383477185b60b7c0aa42af855e0ac43b8801e98db16cc0ea4c6b95f2072a634c1790269319e0f48f089187230c04a88a6959f13d4567476b835a0e2c2ce43fb84461044053876b00f10fde1fd84c907ed3196256810898c70b9c1748e00984f16fc6138ecd03b1309e2df82a3184e041c25083b898c310d4753498b8686262a62dc17702e2097a62cc27f0bb1315e338865698ab0eec0464c5381c2032a628c34702f20172627cd01189b37a41ad8de28f3f0ef43cf4c49893e193c34a4c35893630d2558c4311561311e2188ea683df07bc0a8c15102651c163828788988b0e6c2d54b5789522d5a620c6790cbd30fe1f783b89877113c5624c35882a1d5a3fcc35b06451f6e3fc87da986708ac5a386390bfa2a6a617c47506a930b61138c22984f0a8c25381088b2f12ac2568596984706d413b825e983f045c08c8ed08f3f1e7c17c4c1d805a00123cfc79f1d4d306612b80ca982b16fc1da4c0d84fe15542ec87ca88ff11fc33b4c0b8722161c0d985aa981313b4273856b0aca0e5c2d54c0789fe0f441828303076a0edc18b849b0ead30162098c0189460b925ffc50d0d0a185a5fbc43706452fb61748e4a887307f421c4beb84562b9c31c85fd0c0e2cba5f1c60915cd2f7e20b863697bb14fc2848aa88f2b08cc3ca4215851208543af4b5b86822d6a3b8c771014d2f6e227832c97b316d47644bd786a20c025eac47508f60eda5e9c5a10acd2cbe29d8eda802f005c59747e9802e1fa2071c01701c52b3600b8acc9247005c4914757802e1d5a367c0170d9d078e00b81e289c7005c77f42e5802e138a12fc01705c9097612e82c704bd2f3e2f883a8975b2eb450c4989816a26223f9c0230d7d0886110857a8b2b0be42ca87f297971d3c0e44bc78b7e0ee25e1c49905323c325dfc2990d0123d649e809511e923c6498809711e12eee4c889fd01662c324e4c4530199270e49589c9016e270a5dcc06500c60c7a5dbc6e30e192ed61228166976307f40e34baf8d8605925d6cb19016626b25b1c02b16c52eae0168e60974f07ec30c4ba3886e30a2206c40d06192e86005871b8e36049a5cec4331d4d2e5e019832285eb002c17a4b93877a0bda5c6ce8b1cba071a414c03510512dee016807096f311441964aa7954e01ca5b8c9eb13ae026447c49f58c7a27d25b7c34306552db61e983b496c3062c18f4b1b848239ea3ecc2010fb12a8e2f4867e8fff00d461447bd8ec6037226fc00b05f113360a2813a831300d43de4017802e137c26687ff0311199633281c8863f00d418f4a9b89fa13ca36bc14116351aae29c84f2863f2a6c18f46a785c2166a00bc6d70a7a005c0bf86ab0d4e2a8c28085630aca0d1c0b48b6117192a8e36b801702fe1aac3538aa30ad20d1c5c68b6d17d52a8e36b801702d22a8c0bf84d50d86058c0168ba096db05b45b04b6381d601ca0c4c189002d2a0e0c6813a95030f840494a798a0213ca3dec7bd02cd290e357872c8f7b1ef439e48ed88620ea22f9c5f30ff23a2a398c3bd0d4b0be42ca82e709c919967508ea68ae7068c39887e10fd61fb441383290e86199434044398d7a04f21b5c1871ca10b862b6882e85af1bdc40040c5818a0b1200cc0350645005e00c8c3b003200d472186ab0d4e1a9400b8c4d0a760b84729816702c608dc0b4865709d6159200bc4df002e133400c836b05ae0b84521835b17410b8616b818b17410b5e00b8c448033005c5b184390a022da462282d705c205f435586a5171a2fac0b6801911da29e200cc0190d561a94540857315052da629e8347065510e636b853d002e1aac35385650ac60d1c0b4843896c32a8c5b04b65804e058a3f3c16d09aa2aec3f34b63899a137c00b837288732a8c5c6843916c3009c72846d789fe1b5a00bc0170d561a9429c859096bb14e42c74b5b8a7a0caa5abc58d0d312d1e1158636968b039c13e808e968316f476942a7854e041a59fc5bb08a60eda59ec131026605a40ed8ae294f708fc53d4b3b8d5e1d7a1d2c3e707492ce61dd8427076d2c760c28b1c9667080c09e480f901e04d2598c4531589289e0b48a26965f09ec0d782e4965b0d8c73b859c9657109c73a4b2197de058a2e8c3bd0ba12c7e0ff81c68b9b188c2e64b1d963a05041748c2a963b00d41748f1902612c6e0ed81328e531fe43944a9f87ce2a7a30ec61d0d012c3e3c18320914705a44514b0781aa013a514c03514521cf43a687dc95372a6c3c44aff847e0b8a57ec3191ddd2b6e56d82f895f339744704af78cba195c152872295d3117c17c4ae7845618d238ec71d1cbe0592571c16504270b740e4420f84260b241074ae1847e3a324d7c427135d2b7605d807295b70eec1db4ad9879a0eda56bc3d11ddd2b4e1198634959f14242794acd887a11142714ac99b8a06146864ac7879e0ed2562c5bb07711fa607083f1019a0234048824b04a204543f44ac1806a0ba453e481b90360c7a55bc6d3009d2ace12983f095630c8c557cecb1d4d102629f840881c7033408b80e309c52aa62d784f709e52a9e035873c954b08045184aa187763a9a54fc203013d0bce18382f295371b0c0b1465b8446136a32cc65b09e21962547c18b02c52a360c28a89840604fa53dc1ff05c529de38b82c494eb16f451d4a71830a04fa535c33107760c1251dc4f909e5) (q (ReplayFast.packedGroup 6 0x88c10d896d13ae2b5430180b109320abc2ea85d715be2c4c238840b0cde09b4411803f00821d0c53f8bbb0716156458a42af8232246411189d7043225b410f8a41057a137416d82d509ae1aa45f58b150cee11bc56f401f8232246426e82d509ae170c1578b190cee007c10c822312da2fac4eb401f8236237c00f8a7f034a035c08c89191dfe042c31284bf0972104436289d70bb63b4c16246258236237c00f8a7f007e069408c89190ca212ec31246518236237c08c8919003e29fc01f80d70f590abe08d88df003e29fc01f81a50232246408a89ed1dfe11c432889d70822088c3d780ed055d19462e1811b11be007c53f81a508de2c5434f80d70232246477f84dd05b6042c31c8ed30d5214945208b0b043e3aac162401f8b86035c08d88df0232246408a89ed1dfe137416d826b15be1a7c2388371057a06a40d68a41162a1aa42ac89d7161a10441c28041003e1ec438580ef0b371bdc053437184d62b7c238811b11be04544f684cf09c211bc58a8559161a0e14020859b0dc61e3c03b833900c6019418e8a9d1622161c1b8459b8236237c1358adf08de2c542ac8b0d01ae1c3406f446f88e21a7c06b811b11be046448c811513da3bfc26e82db0216045c76f838b13ae18e476985110db61fac3f6856d0d8e0ca47958219148225b43ca8603161602c420784990eb909ae06b811b11be155c2b08b15161a0104237826b0e1a007a135c11b11be0e2c0d684cf09c21b8c3c7856d0ca20ce42cd835b063a15bc1b88b1081af3bfc15b82b904de035c135827314fe2b5458c8557162a046c46f838b0232246426e807b0c4a1b1c20584110fd62c4c4eb859f0a223a92798c66f070a290a07dc1ad071603ea797c117023622cc4c18eff034a06b44ae855713513c8e26782cd0d2e1a542d68ec8975b15544f947b587161ed436d4767870a010439687670671024e77f8a150afe170c08a811702322eb40588093022a045c4998299091a046c45784dd05b604644c489f308c6199c40c8821104e15b433f85e90c6e144436d8f23130928562bf85c31dfe137416d811b022a045c08c80b7017622a45d680b10c86122c146875f128a09a433488191042209c2b6867f0bd218dc28886db1e4625023afc119022e024a3a8c115022e3bfc2bf8bad016224fc14589030b86042c11c8eb5048617544b5821b0ebe1d440ef49a9822a045c4d480b314293cb678f8f289e57087c03d80d706513ca626e82db0c6e046c08c8f238a4e3c8629280209e3f138416f85ad0c5e16ac764c5391d912eb626782cd0d2e1a542ff8b178a722a6a4ebceff13ae2c5a56fceff022a045c5d64a17851a19fa4ebc115022e285a4b6ceff022a045c56f89d7016a25b2474c3e10119156e29d855b11d13c6627a853b0b422b3c2c886490ac528ee2848a3a8b2314e42d085090b213c5629c8ace9e2706b42cd47b9835a0e2c3dc465b8822196a788c67b0bed3c3629e834706591f0e2d987c28bb3075c2ec83b69e130f3c781c5b1076d3bfe08a8117019e2f425dbcbb700f53bee5f78b649def054c0984ef589ee18bc2964b6186b62d8250dc1ff171927d64fa86410c7e286a4fac9f513d90b5e16b874a9dd7045c08a811911de1014208893d0c02250a774c6fd10012efe24c8bbe81eb03d41c581ad09b60b1406c86c70a6e194407580a681eb06b407a4edf835a104411182731dbe03d607a80ef0ec13b7e1398471071606b4208822309b603b435c4ed3822a27b408b8299052202c43018ade9d5714dc638c40f100126fe26e8115043e086c4df89d50bae1e52573c4dd05b6045441988250cfe17a431a85c30ba63b4a300c4dd099e0b6c16686010c6e3aac31a467d8c0602c2335c115022e02cc30180b1023623141c5826709ba0b6c085872f0c6e2b9c75b8a190cb214442e18c710cd62084411856d0e8619f43b5460389ba133c16d82cd0c0618dc7558ae69dab0b7c16681909da719ac50c40938baa174c04947198b72076430987189da3175c4ce4ec1822a045c05d80b70c82251275cc11b022a22f40d689ee935b045408b89f1016a261a4c4c115022e26224d5c11b022a22f41c5837f13de160c4f348f3822a045c08c88f3016a23e211ec11b0216045c08c8983135a26ac45988f7135208e411e869f044606b41c583290fda166a50bc9ab0166285a75bc0b308e22862481c115022e046448180b311ed29de04a821914ee03f275ac115022e190c31f8bac93e7045408b863d131326244f94a7b830e29ea124c24903ad04960b68124945f00b45174eb3831615e223cc47901cd3aae34a8bdd0d313a9611885d70c710f6e20f83e087ab0f541ed82e49d470d041964ea18062001239ac73502512a6e2d68a9a9d1f0a0c744c1af02f939fe2da8e738a76197a553caa702cd39c6196838d065d39ae19e8b788aff14ec2d786710cb90e462bf83910b5530360bc850118d20d442b38c0d0ad530b63a487a303923a9c0ed8c0587760242527ca4f08a213c41dc4bd5853604d4616814c958b0e342dd8bd50b762b1460283b69ccb15041974207849e081c0ec4e5b96b612741964e5785d63aaa729c6851e3d39460168b9e8f3f00043cf4e4f822e045416a82cd1831392e5c58023173d390e08d811700b1343608d811700b531ce31785de98df16dc30f4b8f806a009c5c74707806a) (ReplayFast.packedGroup 6 0x11b41c282b90586045449f810b0dea1bdc357874b0cda125c062899681b303ac079869a81af045408b801f127e046447b811b1166260c77f80f101b203ac031806512ce265c15780f5056e098c4b580d713ae10440538117003e036408a893f023622cc031896700ca265c15789831dfe02c411c80f305161bcc413819681eb045408b8eff003e03c406c893f023622cc031896700ca265c15780b10d3a08e407980eb13060a2c08c88f709ba0b6c085823d13ae03d41b780f7104e1bdc33f80a70bd2102c31a85d31339065e16f82cd0d0215bc0cb4239822e007c08a893f01b23bfc07580f113060a2c08c88f702160b5426b863b047219dc27e8f2301621a743a889d7047b1044111876081b303c406c8117003e260c77f8115127e0a2c08c88f7023622cc08582d509ae099c31d82390cee13f479180b10d3a1d4411e426781e2036408b801f1306045449f828b023622cc26e82db021601e4363826704d6275c31a80f50e5e15fc4b58b7504c60b12135c1170236007c45980d9022a24fc08c88f705b60b341fd8095042225d2133c1170236007c45980d900f21b7441386c71306045449f828b023223dc77f85e904ce275c1fd8095012e03bc4ba89a10cfe184c058426781e2045c00f8983022a24fc145810b01ea099c162826504c625744b5854b0aba035c2fc819484cf045c00f89831dfe0454351869d16ea26a4058853b0c92153c0cac5ff09e503d608c8117003e23dc10c821b12ea25ac30180d681e3036408b801f13063bfc08a893f0516046c45980f1096203d413380b1032a01e436e826b104e2a8a135c0f5022e007c4c18adf04d21a7c08a893f0516046447b84dd05b6042c36f86c70d5e0b1433482230b8618d44eb4195822a045c00f893f023622cc16f82cd00c6259c0ca801f022e045449f811b116601944cb806312ce3bfc13380b101ea03644c1856f0b0e2efc35389a884cf045c08a801f127e046c459826b132e099c0318967055f163476a4267803e045c56f80f1022a12c44c182690d3e036449f828b023223dc08d88b30216099a135c117003e2b7c07881150962260c134869f01b224fc145811911ee046c459810b00ca099e53b89750c0608f64eb82230d821b8c03c40f5822e007c4c182451dfd03c608b801f13062b7c134869f01b2045449f828b023223dc08d88b31dfe042c078863f016203144cb8065092e29dc32d89750c06275a062c63b099e0b3408a81171dfe2b7c00f89830c7e02c434a86970a1a15bc26e82db018a162454d823d0c7217e456740f1822e007c4c182690d3e036408a893f0516046447b8eff09ba0b6c085866d1032208c412882706520864111821b12ea275c4b586030162126433f87430bd2102c768863481b3045c00f8983022a24fc145811911ee046c4598eff09ba042c16f84c109760e141c5837f177626a44cb85590a8a155456f895f018a19b44128329043e0864111895512ea275c29383911865031677f84cf022a045c166863b0c7e02ce05885830d2d007e77f801f01b202cc11d80c48167046c08a8eff003e02cc46281170d461a7c4d48a190aaa155c4fe806100822daa06cc11b022a3bfc00f80b3118a133c08b82cd034a06840d689c3139e26a42a3855701b2161434b869901bf16d432e40d98236045477f801f016623140d689a9022e06944e1855913fa155c75b8adf04ce27d438788230bb6037a062c1151dfe007c05982671206042c08b82d509ae031425984b9080a102c208840f141a281c4eb89f90c0226fc058832915ce18ec75a85d30ced031608a8eff003e02cc4818117018a0864111821b13be275c4ea86030162035c56f8eb71d6a1c3c4118819104e03642488a0d0c123ca433589a881b3046c08a8eff003e02cc462810b0e860e2c33f89a90bd23ca206bc4dd05aa135c39785d51cfe19da062ceff003e099c481810b0189007e77f82db02360454085811709c20b7c166811913da246446f80d7003e0abc15f89d70d42104407884fd0afe3c8c0588299093203d458a846f0a2216ac29c80d91622302c1c88a9d153613cc0d080630b6629dc105896c81b3042c77f811513da046c46f811912320afc4eb86a108220abc06b811701e213f42bf8f2301620a6407a8b150932007c1bf806501b2069453f855715be11c43a188230cdd036636084db0dc6036403b40f18232246415f89d708221a8415780d70236237c08a89ed1dfe042c1358b15035a0e2c07a80f101da0fea135c11513da3bfc267811709c20b7c166826b05320a540588a9d0b0a16ac34b86990a160dc62da8b2e84d7046448c82bf13ae104435082af003e035c08d88df0216045c27082df08de14442d5826b06520dc44128a7f007e2e54030855515be12fe238866e84d7046448c82bf13ae1044350801f01ae046c46f811513da3bfc0858117034a068453f8a9d04d615642c28adf161a02c4238866f070a1264521446f8d421cfc3168b191012155c19481a514fd0afe157801f01ae046c46f81191dfe137416d810b1da60afc5b986390a2203ec58a86a91e410afe77f8ed3055e007c06b811b11be046448c811513da042c08b84fd0afe3c8c058869d057e2c540d680f5065212e42058825162619bc2e98b18857f13f479642af803e035c08d88df0232246408a89ed1dfe042c08b82bf0432))) (q (q (ReplayFast.packedGroup 6 0x28c05a81170166252c08d88af012623cc11186a1022a0e141bf838912fe26044be85590a52256c05481a501620a6407880ee81673bfc00f80b501ee046c08b88af091a024c479822308221a84267811502160b3407a838506fe25fc4c08555131203b431d863d016503b605a8117023622bc08588f3091a03dc07a838512fe15544c4855912be06a4077866d01da166c40f40f7822e118c23089890aaa25fa07ac1a901b3036426281e100f103be08d8117115e042c25d838512fe15642aa895f13120ca4412866c8147024c77f801f11e6088c208811b022a045c45e893308ca028c07a8385071627944f780d78ab2270c137803f0f59028e08a80a3136e046c45e8093003e3bfc26782cd01ae0e141c589ab13ca27bc34c86970a8a155406f40d791e6045408d88bd022e24cc232822308221a84267810b05aa135c1668ee9104a1fb4262842f09121c3c4f389890cee192406289ef0152160c597850b0d31031628a86da8147045408d88bd1dfe045c27082df01463ae40d281a11386272c2ac89e5070a03d406b85850b55028e00f8115022e24cc232811b117a024c77f88f304461044350810b014602c424580c513c603bc07880f5070a0e2c1bf89e513de279c2ac85551816270c4c489cb04de19b414b8b3a81eb3bfc00f8115022e02c4078848b1266119404988f308221a8426e84cf05b6042c16a84d7059a04643a188230e1e262433b853b1cfe197c2de85bb0d7208341fa8b7081e30b5426b863b0cee27ca077c115023622f408585110a5203ba062c38905ad028e00f8115022e24cc232811b117a024c77f88f304461044350810b0146031428880d701df1ed44f740d7899e0b342d0851d0d320dc434b40c5822a046c45e810b09c20b7c06289ef0b5626ac16b40c5821602f61c582d68147045477f801f11e6024c26782cd096a122424389e713d6028c05489ef017a1a6434b860b0c1e14ec53c8770817b045408d88bd044610442b78f131dd21fb2054c4e105be160c2d540a3822a121c4f584b5099e0b3428880a30b3e27bc2d0851d0d321a5c3058b2e8147144408a848913ce10bc08b893308ca23cc1118411099e0b5426b82cd0fd61f8c3f28eab0d5e3be44f1870f0c56148c4c485e90cee156c5ab8f190d31024e00f8eff09ba0b6c08d81150216045c08c8093016a119405b88bd11f227c405480bd0f2a18e435489e30a22028c4f7840f0d461b6c3f58eab0e860864245867d12d902f6054801f1dfe024c05a8115016e27c4232811709c20b7c2e184fd0afe3c8c3af80b11312122c4f982730cde206441380bd05663ae434085270ade16aa05ec5c301263bfc00f80b7016a04544f8875f131209cc232866f104215b440c8827022e13f42bf8f23016227cc24580a9023622f426e82db017a0ac433f85e90c6e144429380a30b3e27ba05ec5c301263bfc00f80b7016a04544f8875f131209cc232866f104a208c08b84fd0afe3c8c05880a90d3a13f408a811911f2137416d810b05be0b34755832913c60a5c29589cb0c6e16b476481908153007c77f8093016a045405b89f1023223e408d88bd08ca0b6c0858117059a26dc10f81a9017a170c27e857f1e461d7c05889890d3a09cc337881f104a1bdc771832901520a4c4f4896d0bae274c0ef81c1041102f677f801f012602dc08c8115016a046c45e81a913e2137416d81170c6a18e428580a3017a01ec01f8041138627942b0854d1db626242fc85fd0bf616d44fa8b71177902f608a811b117a0b6c26e86390146144408c88f90352087c37086c70dee1fac2cf89ef0a4a31c44f140a387160e244f7852513c5024e00f8eff09ba0b6c08d811701de024c31c80bd018a23cc45780a301ae0e2c1c489850a4a25f206bc11b022e22bc4a581a901ae01e2051c11b022e22bc4a5821f022a24cc16d84dd0c7214440758065130203c44c286db0fd614dc05140f1899e13842d0837281af046c08b88af129606a410f82db09ba18e428886e10d8e1bdc3f5859f130a1494638897c818b0b6c26e801f012618e428880d70bd23bfc08d8115022e046405d80f1125203147908940818b045408c81171dfe007c05d88ef023622a436d87e10fd6209c0628eeb0162190c50b40c58a6e087c40040bd9dfe007c07782db09ba024c31c8511018a1e5405e811b022a042c08b88f3115e2124499898512fa02e424686a3035a0e2c36d840f0fd61b1c3ad874300f60c3c230845f001221da05ec2db09ba007c04986390a223bfc08d81150216045c08c80bd017622a442388ef128224d435181ad07161b6c20787eb0ada1b1c3ad807b061e0024002877301e21d742308ae881e3007c77f8115022e122c24380b10c0224f2077c115022e26b405d894281af007c26e82db012618d2062c01f09ba0b6c08b80c5130e024c35440c5803e3bfc26e82db022a045c05d8943142a1aa200fceff09ba0b6c08d8117003e260c45980d7034a06a40d6895d12aa26a42a980c513ae1aa42938f1f0c6d031600f80d71dfe045c4c1811b116606b44d48f2f15be06944ae8559132211b41c285530a8e06a44aa82bd0586045449f811911ee0b6c08582cd082203140538095012e03bc4ba89a10e861e644118211034e25ac0e7861509e5031600f80d71e5e2b7c08b811b116606944ae8eff130606b44d485591322) (ReplayFast.packedGroup 6 0x3ac30a46258c460f9c3ec46159de23a9a307c60f05f1184e0ed8b8c85670f9c159460f857a3a9a305c1fd1d3d157611f855c8c1306145bf460384023c42300c22b0c7117f674b854485bb08fc2a382dd1d0117ee12081668a8f00c42a345f9877a2e722f6c00b001232822f3c0070bc3009c0b68c5c8bb31a1432f4125828a04921bac14506ea13320ddc025000902de0dd80b68297052c39987ec8bab009435f459b870a3a542a2458d81821c0c3a645898e9a07222c1c1fd14e115760c287388ab7115419745538d66049a2a7c73d145d153676180728a97361411f8de08a8b05142a24547847e05922a2c1fd027914de0158a7c8a5f0eec72b405d8662017215cc43300660ae2295c4351cad01760b4807500b9149e587876c86a70d4c172452388662abc73a451d81c2023213ec1f904fa023228ac72109bd03961a980e500bd13161738a7c89830a6c12f44bb865e39c460044b58d0a1952258c4eb09d2139c2c7854f0ca9123658d8d1c8913128408144878232045c045417b82f605cc12f446f886608fc332446d85ce1354005842e88cb09147224463846e02e2230c47308f60cb222fc145085510be0198004885b10cc5cb442b840604f43948aaa8853077458f4411889e0eda207c44f02162b1419743fb9d0e1d1474043f5884e2f1a1c2c1dd17610dce557832086e3002c173803514f90dbe2188e56867300c411f8af91d010c3e2138f0c85af116c00f42c5866209aa0d9c1b3031d0b0e0188a7c857f395c13582bd884e0cc419642b98f4a3a9a15bc0310fb90ace17587c681f7044c07d42b182261ee2157c02d154d0a2e0868bc284db00c453d426b80161a92134c50517a90856131821484cf09cc13640b38a1202ca0d1c5b1158d02c60d680b080f7068c03d42658a1a2c5a092c007024908f61a08e5a847714fc5ec42398d3e178210cc38b1e2508462858ef4840f14f475141df8a06179a0d3c53f1ca5065e29e8e6a832316dc103418380662fda085c54317b503de2da8ebe81eb16d45ff40f188e21c3a049c501012503be20e8ea481db140463440df8556319206cc41717c5035e27f8bd6818b0a8462440bd8b7e076205dc507060102e62df81d6816f0e4c04040b38b4214ba058c38b00ee1b2478940a988ee19da051c1af031d024e0bc813080f715d42ce401f899e045408b82cd1dfe007c03d80b70176028c05880b9015212c425a84891272024c4a282690cda20842b680b30d2e1a6429d80de8167045c08d8115115215bc2c18f131281024e08a81171dfe028c058801f00f602ec05b80b90152122449c8487127a031421684b50962024c08c88ef0446046c45486a1021602cc29d86490ab613cc49b855d1386010c19c8793047602f2062c4cf059a162c307869881670b5426b80b281730b5426b863b1d8202ce33b84fd1e4502a677f807b0476045408b8eff0126007c03d80b7023202ec47782230822046c45486a109ba042c27080b9018a270c13280a908c6118422f8945126e24ec2aa80b3128102a641281150216045c262866d01522512062c11702360454454810b018a13141c2838b126e15644a040c5822a045c06240b981263bfc00f807b016e045408c8117017623bc111811b11521a8408580bd138602e4062c46308c225142b0893681733bfc08b8115003e01ec05d810b01261a8405b811b115204644778223017a270c20882db05be02e44a280a90eba15b42ab8941035a1ed406284db0a2224a41318753125d02f613281a5065102e60498eff003e01ec05b81150232045c05d88ef0446104408d88a90d42042c134866d0652208c0d681a50e8625044e183850ab224da051c0931dfe007c03d80b7022a046408b80bb11de088c208811b11521a84085864309160a34051894508c609a43368823104a1d0c19483850716069449b89410ab2270a051c07b051a007c0498eff016e045408c8117017623bc111811b11521a8426e810b09c2028c230845f126e24ec2aa85611282270c13280b381f614442898bf11269028e77f801f00f602dc05d80a9051a122c32186790126045408c811711de104435082db02160b541668725104e19fc2f485ed0bd624c449e80a309ba133c1fa40a9822e046c08a88a9070a0e2c49b85551281028e10685bf1ce6176203dc01f022a045c77f807b09fa15fc05180b51e4602c4245811b117a119404988f308221a8408580a90ece10dc62540a9803e3bfc05180b5022a045c03d84fd0afe3c8c058848b023622f4232809311e6088c20886a113ca035c08a811b117a042c05e89ee8147045408b8eff00f613f42bf8f230162007c499848d023622bc2e1809311e6088c20886a10216028c054898501660ae40d2895b0ab2155c4bf8f31131102ce08b810b11e6046c4578115126612340548985053203641c280ef175a25fa054c1ad07160362051ceff00f615fc00f842b08521aec62f407b81263bfc00f88f304461044350811b0216045c051848d016a22bc0548985035a0e2c03d895b01b2118c23089890ac225fa03dceff003e028c05a8117023622bc0548985071606b442480b9012623cc1118411016603ac05386f90dc601ec01d8a7c8167046c08b88af071606b40c140a9803e3bfc05180b5091a024c47984110d42042c07b80a9098a1bf4479822308222002054c01f1dfe)) (q (ReplayFast.packedGroup 6 0x2d40668bd0925b05a41988d0d1716011c2a748d5945e1cf43c38185022a045c032892d11aa259c19049399a1a2e2a46ac4270a9e00e44a08b8a863f05a446a893912d60c7a49cc93912cf0cc468689669273045408b896100c624e246ac11b11aa25ae0c28bfa92cf01045c5425b899e0b5426b82cd04b5257e7238a8c92bb08dc414495b822a045c16a82cd1392306212dc25b08ba007a4aac53b14f10dd60c283749297252c16f82d51a1a05f24a5c0b305be0b540be835118491dbe1748c38896b16d425a46d989ba045c26b81190b6607442df8a80816723ac19882df05aa05f405982f3822e0e0a059c2df05aa05f460f80b30236045c08c8487011a1b641dd82f3004102ce3b982df05aa05f460f82ed05ce05a426e811b022e138408c8487011a076c36c83bb00420c6c725876f01662ea44a58b948edf0b9c5c1894b173502ce3b787650ee60b9c1b585cf0c4202cc5c88ba51297002460e494389ba045c26b8119090e02340fb83e09283307c4a048eb91d60d1c61c494189ba133c08a82d509c20b3400f80e304a923ae0b48331063a1c1c4758165046e007c49fc427185124d61eb83dd05c924ce2dc81d4925f2f1c459841309460fe23ccc41d07690f063bc83c08d03106420f83b48b3b09942d54571848a09046b144c389f63bda13fc27f0ced10362068078896f12dc6c387991c2912de1608e29086e3622160c4330862364a15ac4c305820ad425b85710b3a0b8617086808e83139c3a044818a0e04c21cec053090109a61ce8268829f053c0984547839a22cc04480d0898308942604213847e084c2a3492985d61afa48cc6710a7615fc32b849f08e61162481c5b303ad21f60fe887c8e7300ac39c48f991f235c46b584311ad123e66de8437086a36e2459c5bf076d118623088b291ef1e04419c7cd1365076606582a303b1120e2df81d481cf120c07347118e2220ca240c48101cd09a60df808083d716cc0f581d504d2075a479c5b1076a140c24648df8b5e17942ee8421046218da3f2c4f50fc9231627a85a10507159c2b1828308fa19da45ec4ef09da0cb41db83b908f622ce20984ba896b14fc25a448d891a0c0a457c02906660c821cdc39b0ac5212614f8256908f095c14f80cc867f30d419f86cf065d12361828c35076d0b0e0a98c6680e707f416182e700e619a4677407385ce07f424684551e1a01ca246c669091901ce4008009000207f41618c9118f206145388b7f0e5608dc120806b199a11542ad80d306ae03a4039460f877a183a0a6c1f70299200617387dc8cb700bc32d47c585d21352217c2e9085d0ac635182b081f71a8c07d428b8d3a0a2a207c543081d099e34f82668f5b13dc400476d89ee1eb203dc37d00f502ce27a80b2847b14f411e45738d3e15ca370c23701a518ae3588e4714e108be11781f88c2b01cc21382cf846e0b3a1a9c185005a1a9a045c0e101150c3e09a876d02610b0e161830f0002211c6e38433047e33ec075835305e21852187c2c300160024000862b108e32a46cf8cfb01d608fc18784e70dc10c3e2a187c51b9e0ef41878614908f0b9c11f8a208c570b0c0058001108e33ec6cf8dd301d608fc21a862b01820ef43818dcf0a0a0ada423c2e703fa1574246482584ee095232ac6710ca90bd618382f4901313f4780477183fa1dc2307c7a90ee6183a315c243086a00ac31548018b5a31ca3f8c6711dd91fb60ff8a708fcb168429647e385960952328c5430ca1156e2a1855a8fbb07f460d8a7d1cf6391c0aec15d027d1f1e2f285dd03b618840e38a3f0be91ee62858ee08f6b397c72e87d480d31bc45c480688b8f150428685c683770b9c00481ba8f630eec35c47ad8b5a18bc2ee46b99cba204c0e486b90c89014601880508f4b14e42b54799886a387a215c3e708551e560bc812c8d271294349479389de19c42bf865718121e3e16587228e87168429841518bbe05443a145d585ce17523b8c0ed01261db60ed81411d251d9e15586988ec300c411f858c8ebf08041f387f08ebb16bc59747518d7a3a7a36bc6710dae15fa3a2c23f0e891d2e33885e48e8b07fc3044743883a18da39fc02718f51ce607580c08e67062c0b3472f8aee191a394c6610ad50b0e17382c28d2f0904016869685af10c452f4259859a135c16a825905ad1c860188bb48e1f0914608470d83fa08046eb46ed805603ac37688e08c5b00ac075862d11c1175600485d480d32a7c544806900091bb6376809e8e17397c0b48546856f1cf415b435f9d7603f41af88328e0b150c77046c798c21e8c36387a88df316f475e42b78e9a0ada37bc43706411bd62a18ece827b3ac409e46e185ce1b6a36bc65505421a6209ec1fd171a1b5c09e46df8bca177436ec23117bd1b6e72c84d50d8f397c3a782b68d73198435c46c18a8616ec27946b983b61792354c23f03fa3932353c1fd151505be1ad816e8d3713d4710466d828a19b234bcbef18211a560fe89928b1b07f46354353806a16321a6c34d06a519f627a8cc482df062c0b741c59cba071217ac33105e919be27e84f51c5919b635e8a828cd71154786458d9cea1c1406041cb8b1a072a293c52705f119a67588a708cb70d6c5f6465188aa0cb2012c02518f5153e01686bf0a9d131600584c48c93062c590463d85ce21da31cc241039518b638080c08c57) (ReplayFast.packedGroup 6 0x90470641a18c66030203cc063034201e2365c4970d951e7e14f8108820f12b4083475788f60e5406047438be219fa397c48f06c51c4e351880281b7124c04d80da8a6b0e2c29a47038b6e30fa36cc275053a02ca367c5b91d9119e62188c288c8f3974582881303923a9c2e586448c6b16845ae420796b613fc103811711a918b608b832c87e70f3c1f946298a1213d43a146138c8e059c33c817f0d991786218824115623a9c3d18e5f1d521cbc0b345d98e2603f22c6c3ab0bc906ce0d9858e8ab305b40038efa817f1cf438180be8a8f08dc32e4535835a01e2298c3d10919149e2298f270a8e1f22271ca8901d63b1a270c16d0251137601a80271955135e25084a7178d133e60b809e86470d6c47b8322898716d429f85d8898316ec59744bb88622fb2246c48d076907ae13a80b2803f007c0f5448d803e1232243c01f1269118600f8460881f007c25d43f3803e23ca1eac01f11790dce00f84c0867f007c19f434d803e0d32179c01f081d05ee00f817a85cb007c1ea42df803e316a16dc01f15890b3600f8c0684bf007c6114017803e005a12dc01f1599078e00f89228257007c3ab411b803e1b3a08cc01f03c5045e00f84e2822b007c78b40c1803e0b92059c01f04bd01863cf83bd0a4d011e3cf83bd06e5010601780048073120478584fb01760c0c2ac85310a6a142c20e85d7046218d200fc01f084e010200fce510072011c00287a9003e045c08c892d117630f2020c8ad0081011e00f82eb125a30f2021c1db124d010600f892d17a230f401882eb14fa00e600f8117023618a44c180411716307c00f892d1766137426782db0236045408b82cd023208241f98043008e025c47880391149011e08d811712e600e446c40439766046c08a81170232026c47a8039118501064c180410232046c0108c1f0086121a020cb8b003e259c02040438256007c2838bb317f6018460940418236045408b8041115200f449b4041823604540238039117d007e00f804101660b6c16f8c1f02a9010627084dd003e0c6c08d81190041007e06080430166096c08a81170a12010478e8c25130a007c11b8e5105ce310c5fd81870fad030626b825b022a045c02180b3130a3c7400f80c109ba046436c84f309fa23a2060c53d04b502ce12d895b0085010661288eb0081010e17980428083010461280b3001600242618b8080872ecc12d8041068e30940598043001600245c080c10a022e140308b828087309417380410662010a179c03112fe009c5be42d585ce0cc443b425b8082309426b84e111d60d52051c5bf07a607b42f2406183fa0c3a025c141008b06145f98a2e808330940208009008a012c1798b8517662e0c0fe82e70c25012e08d81171281011602080090236045c12d804512960104004800b1a1a250c5c0404197660b5416f804b127200dc5cf806101d601040be8943008a307c4a54061808a012c3288bd080970b9c08d8117014601845c78a7c8087045c08c8c5510ed0106020811b022a045c0218937007e22fa021c11b022a045c02580431151116e27e87f085e7002c06042dd886e18b2020c11b022a045c4e2892b008222e2022cc25008a0b74179896b173d0bce013800905ce1f5a16ec8eb1715096e005805b0181084e0c587d68183307c5c04045808a08dc00f80b903b6045408b80cb1a1a307c060821305ce002c12d85e116f9096e12285e71731084e5e68245186d03065fa82451781025633d8862803f007c2678115022e135c065845a808b0b541668257022a045c0658c13008a0b541668257012a34345ca8b9916fa090400f80c10e9a3a045c08501056d025612d8c1309ae0b540228677012a30c45e6853d04b22f9c28084870ad6076c0b4821284b305b416e409580120b9c5d98e51131216345e282e70baa1392022c25905aa0b3412b8115022e032c16a82cd04ae01141798989012a2df44758bcc812b046c08b809500b62e1a04ac11b022e025402d8b98812b046c08b809502d225f2060c42717661c0c39c8b76812b0b9c5d9801f1ca2109c08c80510c1a1cf438180c1012a026c35f8913122e0bc41d5891485e7303c4758b84808b0b5416682571ca201146078c2117920b9c00486bf0e7a0144179816d17c901165e8898904b6007c728842709fa234461b8991008a191429e8728808b205440b87030d8602fc0b2804b008a21fc35f4991806e0b5416f899091a3096c27e803705aa0b7c29e88d113230bcc0be48d19312007c213811b022e15ac3308991132605b44684993825a2fd24c8c6450baa20524c4c23f04822f824c3c4fd0d55256e08a811712b603324c2c4511159260e5c5800717d11af635e813a885b0d6c21649819466295c03689c092ff23ac612497d80c22e2a4bac7810f12391c3618a71182225b60fd823701790c7e18f8c10824f002c0934967822e046417d808c92b7114422a825891d7390c4758d0c8c5318a40518e4292970b54166844f003e256c12a46138c26121a4a0c0a300c124b608b811907a2023246ac3410dc922ee62a8ea68ca7194c55442599c9e133c12c476f830a30aa383c35b031626ca1b6c33110510c7e7248a70814730e426784e106da0b3405187070ede252c18f8b9e915b045408b80cc863f05a408d8115022e0c7c5fd8a2f030a1cf43c388d5117622b44968e75084e))))) (q (q (q (ReplayFast.packedGroup 6 0x85c09b814a834314ec33885af0372078c059865d0cae1a3434786890882068426c85a70c6d06860d085aa83eb14ec33885af0cae195423a84a1019211620f5c475093603020d2c421063500fe32a857f0d1e07aa00dc53b09fa19c42b285af0bba006c28d8b2e8037154c0f6845b007e195423a801b0a7613f43388565072e03042d785dd0aa608c431b844d0476195c13a87e2818b26644da894512d225e4149835e803716bc27e86710bba116c01f86550a76195c00d839f0a7615941cb8425099211d40628459068e205a0aac53b101100fe22d853b09fa19c42b283970b5e17742a9823102aa11d401f415588b614ec27e86710aca0e5c11885af0afe09d415080b30b5216940aa81950dad006e29d84fd0b5e006c279415589920b62062c44d018e0304212808c807f127c06086330c6200fc34685a503ea02ca01fc78f0b55006e29d84fd0ce215942d785dd0a36006c32e86570bfe031200dc5af09fa19c42ee853b0aca146c22d83970aa609d40f6801b084a08d42ff859d0caa0b2c23a80c1089a095200dc01b07c616bc1da855303ee07b413a84fd0ce2177429d85650a36116c1cb823103b618ec01f82cb0542094414f85ab0b3a0e4432a88f50c6e11d40ef84c908b20d1c23c829b02aa350469b8d5d1abe34f43598d46807f154c0f682750b5e13f433885dd0a76159428d8231016616940d2803f0ca906963c9825482ab0ff421081550136026447e88fb11de020c482415591e20444249809711d2242c486890f0d3a0dec401411193b627644f08083891e0dec34f8802807f17fc31b84c90dad006e29d84fd0ce215942d785dd0aa608c40fa811107fa006c32a857f054202cc2d481950c6d006e08884b909660ff42a981f508b614ec27e86710aca0e5c2d785dd0462170c31d84750182127c250849b00362d345028b4f0cce13cc40c851b104e18dc2f4829880370e5c1fe84750182112424d84a1089a127425e84b90b8618ec203840b0036199c40f882110461de437185db078a0bb41aa8037043a00fc041839d1212240448e88a700ca069403b403f931a149418d401b964e2a1c49080830036269401f88e48223154c0f681f51226154c0fb81ed03ea116c29d84fd0ce215941cb85af0bba08c42e1863b122a11d40608633084a105c31883b509e6031432b879308b21f8c1a3856f0b4a160423c815501660a1c14f8111043e09c623584691349087e3bb83c282232ae40888b4d140a2d3c52d891f150a067c1388499043e18723bbc7ab0eee209c411866714222efc5af47e38fc616aa3c9c0c70119031629d84fd0ce21594062857d0f2524562a981f50a7613f433885650b5e177411886550afe0a8405985a5032a1a62489c45b0a7613f43388565072e16bc2ee85530462132448986550d1e0b642d480b29227132422d853b09fa19c42b283970b5e17742a98231089a127c32b84f30a3618dc3f1859c88bb126c1fc84d108b9138e0c684e291ab0d0427f8f0511a924461ad8add048d20ce278818b10661cda483c051048a02fa1c7c30506020e3c24348ff8126003c628403982a60c6401c48f781c2016247acbdd11bd0416338810491e7190c2bd48eb8b6e3b2217cc6d11cda013c17c80d5180923a6488809b120d0bbe23382ee8de71ecc37946838be21a0a46cc3470101174e1c4872c87030dec1ae433792e2266c2f8899e8223043408888fe85df0e04177833688fb174c23e83e085b31a1c345863705b216aa0dec29506bd05560de81548c3b1a7430e48d1891e124452c4235884a08d431b44db8d3a0a5c24884da851f2894149828f14691a0e149868285330a6433f48c3882a105c3f24799805230a23a5c34f069203022a9c5af09fa1d2a07bcb4103d2089c78340f5828a154a077c41d01de2d1c0ea40d981ea099476480d901ed19562d7853b0ca918d6284863481b313d427584e909ce03643cc8c32917f13e4298464d8a0e07a411381d4807f069401f458d8b6219342c642d185920b440f28256917b16fc298479f8b7614c2253c4a70f3d0c0e18184eb076922ee0f68c6c8ffb07543fe81d6917307b448181d50ffb08dc0fd831e8ff300040fe8afe8de31bc43fe475989361172098c50102611cce14d82a3019509e61208ae2848f00bc3fc421584c6070c10a8759048d039e13c80c701cd0dce13a8372893b12741c680c084bf0bac3584227853604d4099822704bd0b4e1a88662831f0b1c169818e89e300b4399433f87a23abc27884eb065a0cfc18148ad894e12ac527433f85f60edc1d984f1067d22a60ef8015011d1fbe0ee800702da1fba452c16d02c5073e0c38b64839b07340e78af684fb09f404746b3828a07fc359812690ff03343cf80d08f7b109c56d474389d611443a183b88b9f1ef42e7487787a62cfa40bcb4501191d0e27584e908a211841db46c588320232142cbc708c222ca083c2ab020d09fe2488742815302a413f8285012100fe362803f176d081610b8137040901e61c480788bb31a7413186430c39052e1c3851702950d7e24c806d0aee0d7a03dc07b00da0a542ec476b86fa2cb21b1c37d0aea01ec73b836281fb0a4424b80fc836306c404045678ac63a3c2b346c98ed61b2429a4233846602ca40ac5b116d912fe13984be9007043c2388a4301e114a60de852918890c5618a8eee8fe3) (q (ReplayFast.packedGroup 6 0x156c0608449007e0f142bf407b8b5e19c42a9853b09fa1774118801d0eda18a403c85110ac6006c2e1863b010601ec1bb83990192087407c80db14a626f45238a5b14ce125c0ca40db81b6123c24989b881b703f406d8a5714da28cc4c0836281fb28e44dd8a2b14a2087c52e40f9821a044c45b40c980f60ddc064801d0c5213f404185af0ce2154c29d85dd04621db403c85110ac6006c2e1863b0cae005c063828f039a234407e81ad0d3e07d42f88949146e03e451c41f584fe298a0e6ca5314d2291c52d8a6714ca0ad424a8195880e0c6a03dc01d0c5213f404181df019219c429d85630eda02342d785530bba08c403c86330a22006c2e1863b0182121424f844d0cae0a0400b828f01fa0d5401b817b049e073452989bd145a2994627819500f507360d6826712b217c44a441ad94e617c451e40c9803a18a427e86710a76158c3b6808d0b5e154c2ee8231003619542bf86d70542132c0bd8110811b14ec2d7829881070074338853b09fa158c2d78709076a07d203cc1cd15ee0a6c1054017853a005a02bc03706a90076338853b09fa158c2a9801b04f616bc2ee82310b8618ec03c8637046a1b7446f84d909920ff4064808d00ae0d1c2ad82810df606b477280830ade1a64165801c835b05040104083842e020c4648a4b148e292452284710359020e041820507121a7c25f8803104215b410c8a65091e2952041c8cd1196020c4674217929e2534455895112a6255c247837b02260c6a102ca6114ce295c536846b035b123c158408d89fa19c403c88df0aa616bc2ee8235046218dc29d8563035a197419280578036077c1cd8057011906b606485af09fa19c42ee8553046201e431b84c905421a642c58986833f25bc2f8898e832b08043e340c7818e0a02064c6710a7616bc32b865509fa17742a9823100f218dc26c84d111be1b742b1801b01920b2c0b983c308aa04460ef8354819319c429d85af0cae195426484d10aa613f42ee823103c603241a3810f876a1162064c553003609ec00e40798ce214ec27e85630aa6006c13d85af0bba18c408880c900f203161a6801c80f3154c2d784fd0ce21774118801b0a76158c318811101921d4c13d80b30d12195c12882810caa11d424e829f0db20dcc14385e90b8618ec242849b032a03f4078819f034a03140fb817d00aa0054087867f105e1b8c2b6807913f60e1c50e407981362a5c572807911b5043e584809b144503161ff80c5021e11ac0d6820514462b445b3806d0d460df43654205874219fa0d6caed16922ad433f8711040906961ff82bb1032209c3d9867f034a06b404d83ea835b1a7c4a38a1f04e2280a0d2c69f15de25ec1388b02833f09ec2e181f702fa00dc02a801500ee23945618b2716b22bec0a5c1ad029501de15d8267104226544b288b1127a2634371806d033e0e2403b40f184f608c405982870b8603c40d28a05169a2d2c578899b021a1a7c25f81ab042e09cc59d40f18516085c078867f133e2afc5aa8b5304e608143aa810f0e2503c6415882d0d5e1d54102896301e22af2145caf513ba2a440de8aea834b09ec11880b3050e170c0fb817d006e01540d2897104ce2bca0d2c09b042e230449d8a0b141206b43d740fd81fa296c51c89bb0136069207ec27f0cfe20ac41886af0e2e0aec5338a3d1382260452b809b01f909fe5348a7314b229bc4ac83ff0d3e09c61be8802834b298c4dd8a2b037a29420cac5530b5e13f433885dd003609ec118853b0ac618c408880c901661a242a985af09fa19c42ee82310a76195c00d827b01660944140808c82230cf41a280c108921a1c32a40c980360b2c2d784fd0ce21774318853b0ac6154c064834f0692030434386570caa11341e140c98b5e13f433885dd0a7603240ca865681b70ffc18d40c98b5e13f429d84f30192036c00d81b5035e05cc2d784fd0ce2177431885e90a76158c2e1863b0bfe181c3028655034a0d7c22080c7093a02bc1aa837702222d345938b5f04e2101c1454111821a08e44a9898d132a25cc4cd89a312ca269c10b8407092e0a442ba85728193036c00d81730b5e13f433885dd0c6214ec2b1863b02aa17fc3028655034a0d7c22080c9018e12741aa8a0f13fe24f450989f7142228141bb86a3092a03e6203880281b716bc27e86710bba14ec2b183e306be065400d85af09fa19c42ee8b3f015e06dc0da81af033618c429d85e90ac6170c31d865503ea110422680c701821274095837701b6181c27940db88160ffc06d842101f20444149827f105620bc35787910576274450088c700ce15dc397442187fe0434249809b06362b9451e8aed152e2c0446d8b090aee018c28b876a81b70ffc06d8111021a124c18d8aed152e06f45844111822224c206dc0db01f20a4c13f849107fe0e86416878b07d50aee234866681f3288c11c894681b70ffc086849305220c6c07c80c5074211ac06d82bb0e49102e20584930842026c14880f90e2a1c5c3aa883104fe298c1028abe884325c411c8af2881724ec11c8a0a86371a7c234831a86bf006c0b982cb0b5e13f433885dd0a76209460a8e9906be17fc32a43c585960f0a1cdc4d109b20d520d2c1a5072a0e6a1e1c1ed10490d7e23a845909960d5218dc72d0d5e199a16cc1130802174a14cc4c708ea1b5a10fc09b00f5087615480168297) (ReplayFast.packedGroup 6 0x30ac06e815915250c6e732824f8886093a186c345067a030217bc54b048a09046bb42e1805a00c467542dd994a0ef464e42d98fa203e438f83bb0f0e2cac4594233892e0d720dac1b5046504860908e7c82b7139c27584e914f2056c64f42bb828a1dba15ac3bd07ce03220adcca90cfa056c74e84ff196e0b9c758415b8cfa32a40ad82dd03f613ac15a81d5195d0ad6173814503b62e820adc4f509fe056c16c82bb00160ad4653859b19050b6616c82dd89fe32da16cc2d909fa332216cc4f502b60aec16c814519510b6615d82e703ba1c6a15dc4e709d613a453c8c9e8573002c1738292856b13f427f8cbe833f07b40cf42b198221464538424983ce0922154c1ff04820c7a14fc18d0c16069e7628b6282b7056c27f8cbd05ce3a0a0adc15b09fe32f417382a900161c7c35f8abb0cde13a419c8035192a333c3a1860f053d056e33782a903ba072427f8cbd00160b9c3e8815b14f9036606c8685034e0fb425885a304b50aa627584e909ce13d453c8ca2853f13d466a429d86960bfa0f5c41903d50a6e1cc81ea853314e427a8bd2852700b40c286bc851f016402d816906d90a2e31185f2851300c40138c9085030da4060404180821f1213fc2eb09a9099e0ff826684e708fc39c42718866196a133ce911461095601a85fa849f10ec06042398bbe179420e8b46846b31f40b68cf8843f1004185421985c2086210ec1d7044e24ca054c4770151085e01a85e0842b009c2ac420b9232005a102c02d0c9107d6175862483b300c448341cd8056138a0dec033174506b6017832283570ba416e41a98a72231205dc0bb124d06962478380834300cc37b419f87be22a20cdc24d03b1024e2838092832b1424461417d883a11f20b7c451067d058e2dd8410829700b45474137806a058a08ac00b05ed044628487e4821f106c3ab40fd895a1d9a07cc00b0a2903c617482b881b70ba40b7409381ae0d440bc809301da14a477380bb8902141c54c80bb18b215a42b585390a510326175891a818f35f40fe8d74817f00c411f80bf1cc5031611f87d68163128c252858e8137104c362408d87b2005a041c289042901ee00587dc80ef34e46e883e71b91015e6af81ff1a810076018801b85d624a427240178b5e19c427e853b0bba006c00b81b9003a13cc28d8390803b006c00b84fd0aa609ec2d786710bba08c40dc80b300f60a8432a853b00ee0684041801d00ad020e2a9801b04f616bc27e86710bba08c400b81b9016601ec15086550a36194a03dc53b09fa19c42d786570d121a3403d851b09e501ee2d584d90c6d01de154829d0cad0076366850d0c6e1b7426884c90039015e00d801709fa154c13d85af0ce2177411881b90166068429d84f30a3616ac26984cb09b218dc34486050caa007613d81f7076a05f45b48458802f16bc33885530a7613f42ee801d0eda3c542b18633002e044c32e86570e460b2c00d827b018900fe1c4838b06fe2c8a00bc5af003a3c54338876d0a76005c01f8655094a1b5a01fc0170b5e13f433885dd003a18cc3b680da802f16bc27e86710bba154c118801b0a76158c00e876d011a005c0408f1500f214442e1863b00ae00fc1bb84cb067a1b5c32780c700ee01ec19b82bb104215b408781e30336167c4d889770be2268a03dc6710a7613f42b185af003a1db4046801b01023c5401f833d09961b5c02b85c3010501de338853b09fa158c2d785dd003a18cc3b6808d0192006c78a86d7066205a42e1807b00ee020e11c80af021d01ee6ec8dd516c233f203bcd1b1c3a38d40c6835b12c100fe2d784fd0ce217742a98231003614ec2b1801d0c661db404680c9002e020402b84f31e2a01e428f80f900f6170c31d80c1090a020c01f849f0892031c57e8355006e05ec0b98287013603c40d280768137099c34f8337057611a403b88210d5e067c2b6838705b222d201fc6710a7613f42b185af0bba0074319876d011a154c118801b018213cc28f8655007e1a3c0b981110ce214ec27e85630b5e177400e86330eda02340648553003609ec2ad81ed04a9020e2d78f150e12128432a4081873206dc02a808080af154c2d784fd0ce21774118801b002e14ec00e876d09e63c5403c851f0ac618cc04680c901f201ec08a80830182121402b40838ce214ec27e85630b5e177400e86330eda02340648553003603e403d84f30a3e08c478a8079002e0454288837709960cf436b80830c9e02c45ac8acb160228745b3809b0be206f2058c1ab01fa167c3f5875b016215d403386c8822b2c945768ab511c6052c5a14057803a16bc27e86710bba14ec279851f0ac618cc3b6808d019203e403d851100ae2ca44738b511596101c1bd81a900ce103202bc5af0ce2154c29d84fd0bba08c400e876d09e63c5403c851f0ac618cc04680c901f201ec28880fd03be015a07ec8db11ae04dc2ba8dcc80af06ac07e87eb0eb61f8472a837d00ae02c655e8ac3155a0ffc186405786fa15d4033836101620c7402b41138cba127c32b40fd86fa167a07cc53b09fa16bc29084f2811b16bc78a808c81930e3424e81150ca901ee2d784fd0ce2177400e86330eda01ec064865501b7126c1fc40c9894a0fe203dc01d0b5e13f433885dd0a7601ec28f84f280f716bc27e86710bba0074319876d0a76158c00d8553046218a4046807b067a))) (q (q (ReplayFast.packedGroup 6 0x1b46c1809504ba2f1c052c4271a16046c6a140998af2381a04bc2e71c1a01b46c187210e76091404a8c1504ba376c04b85b109fa0ec421386b8812f0b9c706824500da1c8439d8e5d182a376c0e488831c12172c44480a90765021604a8814810314f4141406d80ca0b9c68581851b850196103806480cf000c085406585d20bac70a806387a2000c54c403f87a22a62001c2e905d600fc70a809500c6029404a80630006111c03283170255000e031803f05d234446c3809500ce0bf417d8c151bc602943cf833f084e387c70e82431a96000c07582010395019e04a806580c60f44181406398c600fe1a082e71a1600fc04c8095010a06545278c27178e110c60a810f0b7e0bac032889710b22234249810d052a018c200883d0732020412788650d0210740ce88431136025c350822307d21edc194826104de0e744254065807e026404a8085032a293c6138bc708863054087806700da0e6442e8855049e1074430806510be2da4134406586f6100417482e70aea144c0d28363061100fe04c8095010a06545278c27178e110c60a810f0b7e00fc1a082eb10d621b44278869092610040798065106e0e641278681083a2104437809704460fa43db86fd014d03ce1738d0a813300fc0428095032a30ec527834105ce026417b825d01e5019e0368067106903ce173885310ce22040368d0a813302540428195149e00fc61d834105ce040c0808ecd0132132c16582f710ce220403388d91071026617482e7020e097417b88671116220444282970aee123c1b2877b10623aec34185e90bd621cc44382a30456083201fc03f072a086c0428095032a30ec527834105ce360c7068e0701e606c4264841b084630546ed824303c2342c1538d4301d6026441f41b1810a0c6c0ca40f3807e0e540428095032a30ec52781b1049e2f1c05a80f283630b9c1a08085012a065461d8e0d149e360c01f841b182a376c12180f384ba221201fc21b012a02140ca8a4f06820ba41738e07067a03cc0d883fd007e225c447837b06161dd472a8233054e217201fc095010a065419e82e704360d0470380f3036230ec7068a4f1b0600fc2c28581079230546ed824303c207ec6a1820118de382a0f0c17f00060b8a0d8c24f068900fe173821b0682381c01f80f3832a02142218e64807f02540428195149e086c1a082e71b0600fc19e8b69036100fe17482e7043e00fc079848f06ba1e5c3ce876903c208f44488535054e0c9210fc2e905ce20ec41e837b043e06921b1c7690f2d0c9617482e7007e03cc247806506ba215410fc7970ed2087a079c2e705d6225c4468899107a100418587750efa1ecc0f08535054e216407980eb07d108f61bd821e843715bc0c941958682065205ac0b5047e09146f640b59af209046c9408586c608f404240a587a20eca042c363095612a41b48485064a02541738e0705ce0bac7018ead1c16021461d867b1c19021617382eb1c060ecc450889f10c6021442680cd016a360a042c2eb0112021443888450436025c20280a50de60fa21b1c325012a0b9c17583411c060c341e483b2868b030423d83b2865f139c2778530862713e445e42af8a0616c436f84771e11071e281833e832f0c4c060419585ce0bac701411b848a1c8476b8738813b16ec21e8ad8812b025417582e71c060ba470a8b5b012a0b9c1758e0305d238541a0853d013a13fc1c740a1868213fc1c78b68813b126c2518326812b0b9c04e80a11a160b9c04e80a11a860b9c04e80a10236065c6c1833d099614f404a80eb07f2065419582e706ae0d9c157818b1c0d06562db82e7046e091411f8e0d1bb6113c38c865e8237027429e8095049e046c1a2840e8237027404a824f06ed02861a084ff0a7a0c141d58460813b0ba41738e0109fe02741a4830505d20b9c1e88e00813b071c05082e705d2380427f809507c60f4445e85310f3e0c1419f8ef31bc616c470f834f1c3a046c70d80c1094a352c100809d032a1bbc31187fb1c2e180c31a8e18838f0b9c1748e0109fe02540e383d10e960c12177c34906261b920e3c2e705d238041f183ef0936128c2528e1d1a960f4417488b31bc6080417488b31bc60b9c70084ff0f3e1aec70f808f1c36076c0e387470fea3c445558e190c6a385a0cac09d0de217d204ac41508263bcc1738c6305d6380c177832f089e38341b68d8307da382c6a184891a1603ac0ca8e070d2602520cacc6305de0cbc1b682e705d6380c2448d831a86342c075841510aa105c43083af07da382c29e8413032a381431185131c12217c27e85dd0aaa0caa177c2e706da360c1758e0307da382c6a18c630826105c20a83fd09920ba41b1837d06fe065470284891a1603ac42d885710c2215423382ef0c461e343bc83be86ff0b9c63182eb1c06104c0858e0d07da382c20a83fd05d2381c349867b112a227444982ef08ce0f043c6437d8992318c1b6836306ef14f4196436d85ce0bac70183ed1c16350c631853d0826105c20a874316f211441428f0307aa376c7048201041e0b9c43c88750c461714702887b0aaa14b21b1c2e705d6380c1f68325125e0b9c6c182eb1c06350c1f68e0b1bb60804685810301d6083c428432f8a7a0cba1b0c5070f3d0d7e283853086ab13fc3cf434b85d200bc315433f8b6e14c219bc4ef17120c8e36182b082b3) (ReplayFast.packedGroup 6 0x11241c783a11a250e3e005838e839b150c28585091c4e388c1a3832b06ae35340e68d12871f0e3c70143a1828a0a4a15ccde91c6a1d1468b426d9c0a376c704859b1a8502c605882f304da0bcc1d080b105e60ae4136c7050dea389c1368de485730bcc71082b91a2502c605882f31a260e8438286f51c4e1d146f243a18a221a6a058c0b105e60c3215cc14509fe0ae4701430d8576344a0b1c14506f502c62a18e2b1c42113c2dd86c11876058c2098ad900c60c342a880b0873b0e1c517432f865e36221cdc1db0f810e566b9806780ce0e546b340ef8ce2005c0778e68872b362c15d8cee8723028c35d88150cea1d621c5c3d3002d019e0338d72849f0b2c39e406780ce359c1278d87006a14246c6812b02da0b4c648432f80ce0cbc127437f83fe02121b2c18706c90cfe0b682fc85b30904090425b8b6a0f441da8eaf07de0fb421e825b021a0a72134c3e711d909760b683a68467001c14a420386661e620e3c5bd165d04860f082950d8604840b2415783c21b0c17187cd031613c432d835b11e5055618481e0827709041b94123806a0ccc0b686b702ca097416c40c7886219e419880b58a5e2a62033cd7304060e2c03380b51ace031c0a282e31c8e071c2a280dd1d0e0b8c723812304d234c2091cd9b027609840ab8122818f35b46cb8d7d03ba06740638d2e816b093c1c6815480cf019c1c58d8702aa093c2d68283046602d20e3c2bb19d902d62d685030169067e1a88a9880cf36240cf80670406359c0e38d971afa043c72e83851a5d0b0655d81e0838f35e46c7859b1a55067e0aa81c7049d019e127819f1b12080c0aa85b9049e13fc177848d07960f1c06083ef0e06127c033409595fa0254331423d8f060bd2101c23d07160554127838d04060b046bc824104c2363a0d4c1a91e1d0b066c08d9b03ba0c6c1698c96842f2ebc0f041598596162205ac2c11b2636346bc80b502b2085c3d8873a847b0cfc1c58d8702aa093c1c6839f11f2358c1c68d710ae208f404b8d6e847b358c27c85ad06fe0cc411e438d8b6a0a0a1c5c1550b720e2617181e11c8e1b0c1588cee867f055412784f9067e36221c3c6c303c10e0611b8e6e86ff15c473a8785160a2a8435c42f1806a19e414a82f106dd0df658282ea85030b2c3954267846e099a0accd931b1a0a046bc4003800605621bdc0030fcd0aee00182ba8243000c090429380060a4a1bbc0031ccd0a2e001828a86eb000c758404180060102062c00301890dce0018e6086db000c4084215800608521b5c0030fad0d9e00187f286cb000c353435380060d4a034c00300d10d8e001876086bb000c36d43458006153a19ec0030cd90ce600186968653000c3764327800614da102c00304090c960018c5c8637000c2f3431780060ce2189c0031d410c2e00184388613000c60e430380061f6217ec00310090bee00186b085ef000c35642f580061ad2175c00311c1037600180dc85d3000c72c42e780061392171c00318350b2e00186be800b000c00242af80062a52153c0031cf50a8e0018e9a852b000c53e40d98b6a0362133c1db1df9090e27b87b907a61aec325876c82ab05546b9423d87be3c3a0aacd911ace055411e800309aa2e245998d2a847b05146c541a38cf229ac1b7415583460554127823d1b0d044677781110c520f5c569423d9b260dbc0d2c3bb15f9068e6b3824f047a068c0d2824f02aa36242df83d11d5e117460a41a3849e05546b3823d0346362211ec003048608441338d95047a35ea133c31915ad090e1898d88846713fc35541a3879e068c78482af0eb105566b3829502aa366400182bb19e505561278d6702aa0a0c2de8242834b0694151814504ce08ca151c003047a35f20d2cd97034a35fa14bce5d021d0a566c8824f1ace0a5429d875d14ea2bf41dd8d791b1e07743af8d2a852b361c14a8003063214ec3ae80d714ea36546498d7b000e00a40ee86951a590a5627c879e850713fc76c4281830e0952110c003030e00d47308bed0c860882137c1690c520bd414c4269848209860018e8484bb076c231424f9b0e359c1b88d828487000c6c78d79047b077450d42339afa34a40a281ca834b07fc0a281a4845716f4158422787be005a111c3bb002d024e04985391819087e0b4829884370eec310887c84271a442c842118632077a106c0030fb9080e1ef855f1e1e15243b641e1800613520e5c203034906c60a081a58006293203dc00300f506760018b8c82cf07a40b3419780061d420cac003163504f6001813c82cf120c11380b88257000c1b5411b8a16130427a87050b6a19c4317821104161eb429985a906e609d411686190d1202ca087c0031d15043618b81968217062c0018baa820f05b40038374820707fc0fe8d5881e709d412b40a9800630aa053c3bb01e102962db83b708c23ab204cc0030425025e00186471d15025619883bb06423b2c6234085800619a2040c03502cd019600183bd0b9d000e17482e700060194700406d901a3772033c6170c02187a001c00305d60b9c1038e0280c7150419383670501000e033806d00060b9c29e8b7900c638346c18721048a1cdc3e68097010a029c433809509d60eb404083270b32161c1ab8098812b0b9c03180671c1a000c29e8b791b06025403680a50771029e173806300ce000c29e8b791c1a)) (q (ReplayFast.packedGroup 6 0x36e28584c08103020400580250b76036c6ed88bf0349036e01285bb003a036c16682bb1c09036e0578c270b7622fc6a1818501d63c5470081990326381c1ad89cc81030094040802b0b760b2c158832a81030074012808101f634fc06d81cf098103ee01585bb074d02d61ad80fa810300ac19b8de2804b02040128d1281631e8459940258102009400580b10866342c00380b518f102c6040801d1a21020600e80250162047c0a5800b024e061411f80810e6e1cec7238e5d099a3a04710831903be38920a5c23f0c1207f46ab412795921fe46a3411f81620094093811f02960aec710414b8a7e142453a8de4823f007401280b1023d050e4888372823f388c70a818d06b635345b18ec30daa1c9c39b8a83023e052a093c00b1592045e08b80a8823708fc30481fd1a8902c60a1812702360094058800b030e04e40d28745057638ba0d2c2bb1bcd02c60a1812702360094284853f000e002c0c38a3b081216d405881c703ba069423741c785a632ba0c3c4331bb6061405fc23f017e304406a8e5f185905ae6588ccf19a2166c6434143824e046c012801d001638040c3813989fe08ea093c025003a05ac0a1813904e2049a0a1c5b500160074285814304e20a0c7034143800e002c0a18e0082d7046c0b5801d030f38743a28de282d709c415c414385a6330209cce17028a0eb470c411b82360092093c2bb1c55046e2de8001076503be2de84fd01dd04560a0826e804b0c9c0128d1281e300cc14a40259582009205ac3510169009600e80251a21029e11f818506d50096012801d014e03141db832b01e20eec00b8300818b0e8470b40a789ea00ac49480c506a2050c0538a98818b049c08a8433005600143c481851cea00641a280c50662087c6264115824e00ac17b8e6d12521d347008de3022a0c1c0578ae1062e387408d8e1a824f049c01580050f1210b421985bd1cea0bf4198816908b60a640788e33077a381a093c5bd00560bdc73689290e561c7c70081850702386408a83070c52050409381c7027104565c981150446386a0a1c74d0a7602bc3dc8e1d0456378c2148e8d1c3608dc2d7820a804b007414a803300560092050c1fd06510076179801d014236b2083ccc3042a388a00ec2f301420074083866b1b11041e0508143020e156c328845505b605ac0c38c7d000e083467441878142050c08384550ab6194416d8187068232ea0c3c0a10286041c0af816b88aa156c32882db03860d046ef415f800e057a0a1c0a1020e194422a855b05b6344c2ad845506ae002c0168288820f007405082f319e209fc64940a1820e19ac16781070286150c1a1832d089202820a1c3af0286002c6c14143875e055467740fb830e00b41a283c306120a4c17d833d032e05ac14887df02861b5475980fb16f50b86013826780120a52083c2670256041c167c3af1acd099e083826703860b3c64d8c9d00e63202167c10704ce33dc16780270ab60d5c22a8288859f00246d24289830a0dac16783c284cf041c1d78d65191e0b84004801a84bf0a5c0e44233804e08ca0e1c4550ab6150c133410784be041c1d7812b0511057e013816d06ce0614395873d027e057c0e1832485133244677800706ce1cf40b6814b0781041e12f810702570d04328410784be0ebc2a18c9119de35e401185bd02da041c6c58a3b0256363212fc25f051232dc6858d43000e0d4a144c3c504be002c400800b0ab60d5c22a8ce7051232121e2c3af1b06097c1d7800b1002338463f80230529097e2a1825f0ab611541e282671bb50f162ad835708aa150c00582671a0232bc144c16d0511099e2de825304ce12a432f4289804e0d9c0c283c30e7a03a4370815e84cf3c9c129881d01a5097e1d78d83075e002c6778d79051234ac12f895f04cd0f0667783c11b1a041c0ee8d8b17ba363a1e1c02d030a153417a43c186363242133cc9119de0a241338d90813300b404c43af878200741e1800119ee08fc1d743c3803a33dc01589290e7a08fc6014381830e0e041b543c1803a33dc00e83bf1b450ece0c283b301090efe2de832385c607847238322876f00c42de892905610ece28c8372876301ac5b143af830a0dca10ac1870429048611f8120874f0b2c158c72b0e7a0ac21c7cd25024a31f219bc2cb04571cf4395822a838f076c1d341a78062002c00d4117823e0e7200ec01d071e002c19b8117040e2da46858e051a860d5c0c281a70999045e2a181171a16350c0e3855d1bb50cde1c78007001631e465b83370576331219bc3410cc504a61fd812886030c5c71683a11a31099e0b68367030a0c9439e826702bd045e1a18b6f065a13e408b83008567001430740b19bd638e43a28d18803b02c400e83370016001c65b82b3198a0aec63c43ad830e02a2159c50b15fa332c1dd82b319090eae28585091c690df61be8ea6866f007419b80af05110cde00d80b084ff061410a401d8162150c00e838f00160734685833704fd0e9e0fd8f06803b150c00e800b039a376c1d3823f1c0e350c28481fd0bfa38121d3cddb0d52350a1c7c03105290cae6f383a11a01073e285850905710736273898b068618b45b740b185e6073466180b11c42041c68940b185e60734058850b0a12388c7138cc302da073c0c387371c8e2a246a641cd85e602c42738543039a38841a3832d0656) (ReplayFast.packedGroup 6 0xdfc64f8db50b6a14343428021084e0b6c26184b503be08dc0be8ba70c1100861de80471d4e0cc43d187cf1cbe008205fc185086602fa04fc13906fe36d2020c01d008236aa04ac253013e3c9a033c3bf009101962188094809301940a18db7005e19e4033839d06de0a5402482dc80cf0784361802f0cf20cc418e839d0e1e05a43e7806682c30d3c1ee8304828701946db802f018d019608081431b6636dc6d28da3005a06141de832303c2043c1b985b917122c143b282371b6a29c40fd81d303b601942e885ef0c820e8a0a1c2071b5504060428db681b3121c18a80c0810b00b4121406b810a36c40c98d9f031603646db806b1b6a04046d181971a6504066d88d9f003a36ac1ad81990322149c699810102c2359a035cdb100d60dfc6d1406b81b236dc00e8dab0b7600b429389750562359c035814281b3061c6da85b705f1021615485b71b3e061417c8db701b20d5c69982fd1b4607f404242fd830a149c15883b11acd0be60c2802d02760be2154cd9f1b6a0aa46db85bb06fe0be61918da28553367c0c3c2a9030e368a140c007050101f603e88f685cb1284084406391aa018a16dc24b0985018e1a08a990776018a0d4c35103510b5608d877e859f13fc1a08e78839b13b40e6422f87a2067a0efc51d045e1eea00ac3df03be005428e42b9851205b439a4273988e09cc19042a788a2038406688ad10fd091e01a873e8187078417380c30d861e1c12340639d4e0f74213806285471eec20f808a853f002c0038cb6825311542ad80cd095621fa019c033086e04a214ec5f70fea0b8a089c53b0b5e005c338811305c90a6621980170776148c75383310f461c2c22d429386a2189a148c03301e90a3601a81a280a3318478d8050825304a43094289848208aa142c3870457009c1154281804e0cfa052c451014909fe26884c908ad09f63e788a307e109ce1dd83311531062611f84330311093e127816484e307841208bca84df13fc45e411f9d860ba2029c053023d096e1de825a848f00d4123835b03161854278426d82d23974407425b866600243524243830a04ea116c009158108ae0b681648447090410b4221821e2c141538bcf06d906960fe81a480af1c3402b8d3c843f002c0048c98816b002405a421d806a00c46c3421b8ace11fc2b2420b801232320f5c451050902661208098839f17b465c80071b4d071e69a801b1a7506b6198893e835736740038ca6834b18340b4830e832f0dd4305418d84820a8a0c3c5bf0645060e1ad822082d70f4c3dd414b8a02059a09fc3330d49010e3a6873d048205940e481690085045608a818b07c60fd40d6412986ae060a093c5b31171045e1468116823f13f41c8411183be0442001c5b9043900060008002820b14ec08240a389fa028a00dc11d0035046e00482f880f3089403c41178916176208ac35b022a25b441941159e221f6c38340fb848a06aa07cc33112b9036606c88ea81eb10cc078ce5714d630a2001c145000503ae0b6833301f1036e21386d3160e0342062c53b002e19c41dd82d50ac502d60028789066622bc59c863c814f0774094402182d204da00dc01d00420e5400d80a7016a031406bc0e1002103160058d0a816b029c075801a814f006c015c185022d006e00e80a7003600ac00e80d701b6061401682cb0e5613340628e2f016a13fc11d8e2a81af007406b40db805a0a043f640d7805a0d4c165872b0fda035c05a8d5307560e3206bc4f90dce387200dc01d0036029e5608d1080370074015801b06e20d4c6a1401b818a006c01682cb0e561fb4053408181c20202053ce1501b63872040c4531662272425383f0803700b400d402b8102340400e8021072a00ac04080f101ae0b4c6f38145008a05a405340d7800e32ba008c0d706a2004402d40f18016376a040c02b003a00841ca80811e4e094c04f80eb800e31e2053c3510f9d027e5598c53089a2072015c09f00563402050c57f135e116a015c09f00560e846f3409f8056027c00e8021072a3c9c0fd87c903b603d468a801d00420e5479381fb0695027e015801d013e340c1d08df0813f007401083951e4e07ec3e481db01ea385a04ec76301b900ae560802a8103008400e8081072902161ba813e805700740158d1081033c9c0fd80848057007401083950056378c2de87c903b6386429f8a3b1c0200b4184832506ee1dcc08a402b803a00841ca8de31e4e07ec0168196804b0d6c7924021805600840128081000e002c2dd8d151a1631e41e8853104b60ed42818d1b07c6346422f8ce68103002c2dd88bf1a15014e35d881509fa1f0c0f6858c8057008400e80f11a21008601280810042014c05080070016027401585bb0e8a029c1e88eaf076a109c22283e3021a0bfc19880fb01d607f404f8b0f0dd503ee6a9825b1909029e6a180eb03fa07041368e05102a15141f184ce8143002c3a285bb117e029c6a18e0b0e8e03ac0fe80a10486142c3748e071c12027c34281dd07c6185c10d83b480a7014c04040a78b7622fc6a18e0b070a090c70440a186b60a7a029c02b014d008604081c1004a16ec00e809d0142002c003811b07a23abc29888bf0a060ed4222816b021a096c17f829d07f207ac04d827d011e014c116802081430204012801d00560bac38085bb01f60f8c0508d4a81f70ee421382731a95)))) (q (q (ReplayFast.packedGroup 6 0x91472f87831d5200ca00cc1590fa6093a001c00302960362009c3d303ee0534009808e8007006400181e900ca00dc6854003800600640f480371a25000e00c801f03d200dc1738ce71a321e9c1de83a51a36140400140378ffa13ac0254019820e0194022850503ee0064050804b19fd0066022814d028207dc2828019006e0eb40b185c70096338c0e58d08806f01140fb85050032057c03980370706012c1ae80e119c10116022815b008a02860af806503c22e240508d490b06343a050c085032a07f4672404785d60bd412087b4808b057c0228deb1a020784361810f0eca06141ce8c11015205a40a0812f03b6174452f86411bd9011600c815f00e635540428ce6806f078408d803704ce31d201bc08504160c2200cc019003e00640968179008a379400c812d02d200dc01a82230161011601b8019029a05040968169008a02c421880c5008e31dc01a812d02d207dc05040c58162006401b812d02d2011c0ad40b1803200dc0af80b1199a04b40b4803503ee0ccc08840b1803205340a0812d02d201140af80651a1d0286457833305a9011e01a8222806f00640968169008e378c1208037042d011e00c8505029a0504023815f19a637d400480270616356a023c15f00ca32e46ee8e0f004e09040d28d44806f009c66040198a02011c00c81e901d9006609980b1006a00640508047006e057c0bc80e50cee04ec0628d7a8277078436181bd08ca0cc43d28df8826702c40508127806a090408781e11cba1b0c3ea40c580da06b43e740b1824e006600c80a105e20064050804701da076c0588df3048207243a48e5f18223482058c0ed03b6057c1de8de3006e090436380b10cc9028602380a102be37f43b88d608143011c00c80a102be031458e8d26818b00d40af82e903c2397c3a780c502ca05a409a81db039237b2062c23705ce1e9c2fc8b1d077a057c72b842707e233d2050c15f0142348a058cd87084e01b6070884707e100de0f9817502690066036803500ca011c05880ed03b607a400c8ddf159204ea00cc037023a0544218803504820724571874d0e921e1c72f8ea9018a006412a864506f2060419d40b180ca057c0508d0e80db011c032815f1c1e03b414b81db03d201b2023c501008e07a409e8133028205f40588187031233640f08b8916663222058c17d008e07a40998141027a057c0c38183031e0b5c66d80b11915063e64681cb19bd06260f4813502d20ccc01a81e90221061e02381e90306012c63d418385c205f2058c0b104d105f60238065027a07a409981410096382c03281cb19c9011e0af804702fa060c6ff8dfb1be632d42188202830705f40238183196608b46f741839bc6096c657417d808e060c0be8e3f045a335a0bec15f1c3605f41998187048210c4062882904da1e120c3c15f1c75060e02381831986011c0c1822d1c29060e0af83bd0306096c1b78ccc83070b84660417d85e23372023c0651bb6019470480651c0605f4120804700ca38020bec06502be38320b1c04b1a0d02d601480b482c3002419987bd115d03de28080f6820f041c6f2415f81b216f40f487c9071216f40f48b41046e00c40ea81fb03c21b0c0af40d98a0203620afc16502d206c4097415b80ca376a025c133009604d20a8c0a119fd04f60f48002824f028468f41258666056a08dc02d004e31d2088c00902360bda083c501027a028467341018a0216bc0fb867102a2005a063c01b00410196032801b0042040403280c70a0e049a080c2070202141c09e8b1d19cd04062838160818f16f4061406580ca031c28381670a0e03660508127027a339a063c06504de01941e8819f00420fcc57e80dd021e3a1c72e80d9024a031a06cccaf198a33242cd8c84818f38b46f383851a9d024e08080d880cb081c049820700ca00840638111020e035c10e8e2905b2341415d8df6818f0194088802102fa019c063815f05b237c40b18cb0818f031c66681631c6105f6010811102fa067c1dd80d71b0e14ac69182bb1c8105f60cf83bb06de38c40a1c2bb1a390446032802102220b4c0f086c30306050c10a82891bd1057e6fa8d2302be334a0a1c183042a38da088c1010082036410885a11e2a14e427f81a90b82084c0c78e89043501961038064820f050c0b6823505763352032c10700ca008409c817c820f01940108187061a3882032c2070042019418c82d30222041a032c02105a60c6408880670306085470c80651c6d060e6668cc118f2060c663411189fe1b3c0884187833e0eec06b84b71cad05f668a816318f104e60168138812f077404b414381ba0e74743838e827300ac14a4093812604e2021c43100861e1c3d382728273141c0338143027205860508d108287028468941398a0e02840d18d1c824f0284680410186920c4437240c383d2030a062c4311ce9030e32681d6817f00d407840a1830a0e7451380a8813f141c514404b82d2012a04bc0070571015e0e0805680d7087c0d54067805a091a024c4fd018900860108cf6808f10c404b402180d636b40108d9e808313fc0b040218042010400e8dab030a00bc173839d06e61e1c0b482370141010609381011b450096016823d00490086024801d1b5606140338da3004236c41ad81890186359a010c067009201ac6d98da3008200746d58185017e359c04f8da50012) (q (ReplayFast.packedGroup 6 0x175c30d8021018e015c03f80350e3a1f4202bc0ab00ea199439d80570389031e6e380ab0cca040c18f8d1e8137038409c408181c204ec04040958156076c12f408180aa004416380df04a214ec62982ab01ae01f42d78c5680fb0b24163800f00de01640fc809480ab003c00882c900b20384786834716d210fc225805b07260034060851d01160f6476e401180b20384065827704ae04a4008805501c201f4070805900de05a4065823704ee095c06180110662371c414842710fe132426380cd095a05cc32a83e10fd10046037800f00b20384065827704ae030c11b8107004205a402d814501660034008851d01160eec04081db046207c41f084c9013621fc213864f00fe186c3e880770e3e1e9c06340df80de016422b806c818f0e8c6e4400f82f223dc00781308103131c239887e80ff37143328dbe80df01bc1e483cd00b2038404080c701be016c006807f0116030413d844700d9037e03780c70792038c040805901be09dc42440df81be0fc2071c3c901c2033406fc4470699031e040806f07920f3402c8117010e022c0608447015b0fc413a806c810f23dc1cc87ce80df1474037811680eb00d40b2406f967e01643dd827b00da111c28e80e1001a02b41a6805a80b301640e0805f010e07940e080e116d20d1c1ab805b0f9e01d40bd824d18a603a40558cfb005a047c037408781c2022c0438347026502563dd83db0115021e02c80371b8d017e0558dc680b3021c18e80950f9201640a0823701c603841a8805f02d2249203ec35100b5016602c808701160384124819b00fa075204ac059010e022c07085bf090609240cd807d845202ca02cc0590b7e01f202cc31d00b205141a880e280b3021c0eb8237028a0cc404580e1001a01640b481af03720a3c3cd842706ae033401b8cfb063a00b419880df0b26031a043c31d010e0252063c0e71035021e0a8808703ce079407085bf1166066c2138447016604240a28117018e314a0a8c1e703ca038428e81510b7e0f240cd80b3028a0d3426b84470199054618e8095812a05040e8807c828b038402d81b70f9d038e2de85b30282074412687bb0116107c1f084c709a611cc08480e2828303841f88c530942115c09dc47308ea04e628e8133801a016a07ac1e1085e03d208bc00d11ed044e0ef80e10f760b1c13a80ca820f038439982090452089404540f985c61fd417387a70bea0a742e48643074503d61798dc68123077412e405380a60242078c15519f5032e06882e50195039e6e3835b1b99033e07f80ce818f05a407c40bd806e33ea03dc07b015502e611b80b9017a076c0fd85cd0c7e0a2a061c003018d02c602486f8810716fc78a406380ca073a00ec00300390126024806501ce01242738063039a0d446e38305077600d472b81e101ea109c361827d1ae5018e02480e70186018c2868dd11b3e14246e58bf917fa18ec273856f1952001c0588dc700520bbc0b6837b01ea03c415782170292051c11b8083022e044c1458dce8163081c024406381ce01242738dd300c6371c1b783bb020d018e02480e70186367c0e68ca90162001c00287a900c504be243840282370d746b940c381ce143428480c31b9613bc273811a808700d4021411b85ce1e9c6e88d3900ee080418181f5074a067431085e31b9d030e02484ef01863702073cdc900ca012602480e7025e012407380031b4a0124000811a825f000c6d2801b1c19046e0738049000614342848e111b52006c7098101831a02aa073c0e70092000c28685091b6a38bc00d80011c79039e073804881df002c01040e7818a002c08782e30156397472381ff1d1a057414a4069800636bc00d8e3080933724034850d1b8601246b980ef0202109c07341019ba614346e185090b860364338865502020eec2be8d9f058a1d02077c50d01ce109c2188dc71cca0da467d887f02aa03840048ca881cf043c5828077075101266e4850d1ba2142403484ef09ce012421a8245021e08844098dc10c8a07b445d8661047101260188dc91b8601a42e18dd301ce371c07784271e1a1954654857d00120122077c5c30a1214346e980d9077633ec08d823f01de370208dcea70f461bfc39c8d3881cf10cc0738e5680d301a46e480690a1a37446e18dcf077a0b9c3d383a51a7101a6284800300d23694702801b00023832034c0690a12000c6d98e2d0036000471d406980d2046c062850d0002051400d8e3d0856355208dc11b00d1000600082d90155046e001850d1b5a389c0a281e117122ccc6a640698a123884284850d000636bc1de800b1c5e34546a783a500d21ea2088c3bb077a0362083c19f034600a465440e7877603666e780171ba502c6654802319f502ae0588037018a002c0aa8d00806f031405880ab01ce07840058155006e16cc06c831300fa33ba01bc00b020e14f401b4107801605541de8d1881cf02c4062800b015607840aa80e7062633bc1538d1281cf0314072c0b101b3002c0aa823318f102ae05880c501561312062c003004102ae01a802d1a21028e39e871f02da08ac3df87d081231f0c0f680a307a61aec073809080a707b40b5805280fb01f40f280ab011502c603280a98006008409c8d0a80fb0924070819b016605ec03e40a180ca3692047c655054215fa025c03504f10116213837c806f1a9415e8e568067) (ReplayFast.packedGroup 6 0x7f4001806700fa0014165805d0f121dcc3a6863900fe0e146d58c9f1b6e00c42dd816080ff000c03f801b1b66004c6d8407f9c76004c71b407d800603bc032829f006101ee0238dd280f301e40018d3880f334e4699801b1aaa09041308d5107e6350c03ac0ef02aa339a038c2f31ba5015628381270f3e374a018c0a11b3d004e009803100aa0fcc56080ef1b4a003414f405587e6004c0188dc7015601540fe819500e221dc03d8dba80e3369c00d8e0e80ab371c02a8d5b020209946ac403180260e7c197803100a60042018c03102420082037cdc3063e342a036c1c10156370a035c00d065d01066e3843300810136026829480c708340554061810a02aa02ac055038d01761b280aa80b70d8c0554059867202aa02bc00300c501560018dc680a3096c6e7404f801e35ca024c0490a1d0136006806a804b00d40c5835b040a009402e8070807f14046b9803f008a370201ec03d03410116280835c807f059c0f48dc9026a10d40b481d900a203541dd8806807b0cc401e8dc3066632a407681db03d209c46e0403d8c7602ec01f87cb02d237241dd8050802b0c7401e8dc7001a35cc2198017002a370a020c0171b86005401ec03d0f2a367a01ec00d008235ca00bc22f1b92005c103803d1b8d01060178dc708da370c01ec4ff052100be47f8d9f005e372410381a71b8500be47f8d9f00620b3c014c4c51b85005e0068d72801f030c027800f1b81005652f8dce801f00bc6cf8015001e32a200ac03d1b9200bc6cf80151b86002400b8dcf077a006409f8dc6802f372400a8dc3002e00646e34017802e0eec33885af002a370c0048dc9005205340fb812d11ba05dc0da8045011d00f60178d9f002a370c2dd82f31b8e003c01dc0b5195100be00a8dc3007637241798b3f1b8e0eec01781dd0716373a01dc0151b8618ec01d8dc7022214ec15f403b802a370c31d803b01b20eec0068ca9066609aa01dc0151b8607741de802f81d60034654401586aa0054032803b008237446e4802f03ba0c6c65482d3007900be032802e8083013c0328dc0807b372c0fa8d388077019401d8d9e805f089c6e740158a7613fc2da823b018633ec0958dc701ce00bc6e6818b0cb60ba41b984270fee08dc00a403b86c200ec02082ef021a04ba01dc44d09fe013c0f7803b0326013409a814f03e6078c01e80b2809b1134027817105be078c01ec68f01fe0ab473f820e8077000c67d84ff03de1134095800d09ba371c027853b009208ec3458ca900ee083c1fb8055095e0d5c01d8331060a0eec026816902e20b7c0f182ad02fe04dc39b86d500e2372401e80c8809b07bc2268135029e07cc04481e3019e02ca01dc44d0a760124345805509fe08ec1fb84af06ae013c107800300ee00340958ca90ade33ec0f784dd1b8e3c943c087890daa01340b48135029e07cc0f180b3055a05fc038803b00090136001812b1b8e33ec22684af06ae3c943bf86d1001a32a427f81ef09ba013424089c7016e2ee4469404d889a121431d817105be078c14380cf0cb203542ab8561009a2cd410c8b3680ab03fc25581b30b2d013e02a81c10156094c5a0800d0f92076c035804f1b3a329c16084e0809f015c29382531016373c0e18dc7009e00343e48f2703b60ccc0928cad00b2198404e85d080b316f429d865d0cae01642b182a50372046202bc52704a62d04006880b1b9e070c26e8dc70f92076c29d806100d6367465384e102da016c06d871e809f149c1298b41101600343e481db0386070429d83310156371c26e8dcf00d601846ce8ca709c205b402d871f084e1b4c02780d500ad018603581c309ba371c3e481db0b7a094c02d84270cba015c33080d500c23684656816d156e028a030c3bd0b2a174202dc06b06421dfc743805b09c232b40308ca680b736840308d9c80b315ac2b28397185d015e12980d080ab13fc45e85bd050613fc3e48f2704a614ec05880550ce6015c2878093089a197c07e80d280af01941298f270b7a0a0c3088e7f084e13fc0e18dc7017e372202ac0790c22195a00cc00d1952002401380551ba6070c32884550a8637041598dcf0a0a04b42d780190ac2151a02ac00d1952009c0048501008e370400f813d1b9e374415a8d38802b31042bd401181563702006c00d00aa003408b8059002201bc00688f7002a1f3c02b829b010e11d4060849f01c2128462980f30e66003c168827503f214742eb861b08960eec11b842703b60cc43ff80c6802b0a8c00a805780220164056401580de003400887cf068e09fa008c00d010e0044226800f00b2015c24380150225015e00687cf066201bc007801108aa030c6e3842719f600b4190877f1cda00840438475089a030415181db00b20384046811300fa0eec26f807f046e032a008c05701ae004202bc00d00ab045c0454011801a004408b851c80230fc4128824b01c2033400688f7001e016400880b303f206fc0824011801a1f3c23d806f03e20f842648108801b016400882c7001a0fc4128806c801b01540b48427010212846298237001a0cc402d8095001e05a402a8427010212846298237001a0cc41a887bb0776015c010405b9052371a02bc82904d63802006c0110102128462982370936127c2138055001e038439982c900de016402d809b00ae00340454057877605a40ed8edd0526))) (q (q (ReplayFast.packedGroup 5 0xc0008daf00d2009468a4001803a000c00d80010041006e00181431b6d006600280030016385c6d5801b0002387a002cdc7000a081c6e14005800a373c00c80ef01e100660038dc9003235cc00f8505005d00160038dc905da33ec01680051ae600640264005800e37240f080af14be109c78680051951002e011800b1b8e370c67d803301de0552019ccfb005a00cc16180108067001c6e484c51b3e13ec0a98b3d047e00646b9400b800e030c0058d1300c238a2005c0ab0006008401180a900160554688800300e601d2011c66306820b4c6e3806700ae0a52002c009037600140118cee8063005c05580070a2201246e0803105ce1e9c01985bd12a900c65fc803519f600840188015195100ce6e982691a7100c60f08abb05d2397c1bd822b114a09740a38149046e076c13187c103a6240c6e981fb1b9e12ec33c80f905160d6419a83e509b500ae00f8050802f02ac6e840138086374a003c007006e001c2df81c1006200ac6cf82cd00da004c0198ca8802700ac00385bf059a01b40778d390026374c0e08017001a02f402f80fb1ae5005e018853d014a005a019c1230146017c29e80a50baa35ca018c0070062020c6e68dd10026374c0e0803300be045467d4033800e00c40418dcd0026374c29e81eb1ae609140858cfa8063374400385bf1b9600ac6cf8281195200c429e81eb002d00c600380131ba616fc1408ca9017a00b41738787021e204c3b282e90382017c0ab8dcd0a72014c6e780b9042e00340b48d73034210dc01983310c8a139c394402b8296001e0038010804b00ac02c401386aa004c07b80130a02003c012402f86ba3702012c00302360042009c0210036370c00980070156367a009c01b0016003c07a839f05e60cba003c079000e031402e8062800f001c009800d002f00bc6b94013800e32a401380131b3e01c400b874302de370c0048046802f32a40388013007e367a009c285048201c2003c0311b8e001c6cf8013002e35cc6548025001201546e14025806a1404007807a802f005c27585bb056e374c3c3803c802f0d7c01d8dc2802700c40038d9f001a01146b940078062047400980ef000e370c00b8ca8802700c40128ca902da004c6e6820519f5004e0188025195205b46e380790026373c0ee87ef014e09640258201046e35cc6e9806b1ba100960188dc7006a01e467d82cb0e9a016c6e980251b9a004c6e78aa51d020c5c6e882371ae601ae22984c2804b00d417d86d50049016e0188dc7006a0b2c3a68cfb048202647408dcd0026373a018c079073e000c01880c500ba016c035405d803607f400180ef00ca1fc4037403180f2) (ReplayFast.packedGroup 3 0x2c00283330e6236cc0038003001a00546db8001063a02ac6d6800f00250056003800d0006002c00280011b5a10c410180a0801b0394005c00b00ca002c00680c480270a641ca400d801602a41b880008017001c00080151b9100160008ca900ca000c64f829f1581000e002800b000632a2002c0070026003400280031b8e372401580108027000c00680111b86141c01c813d000e000c6e58dc9000a00c46e3400d8032004c00280031b8e370c04f804f0019004e00480128033001c0018dc880270014005806705290036003800300263722005c003001a35cc0038003000a01046e44005863a000600580050032)) (q (ReplayFast.packedGroup 2 0x3724313828d0682371a006c007000600046e48d9f0012374c005800502da009c6e780970022037410b82811d0e08dc2dc825d002e076c0e981fb00ee03e2004c001044e373c00180011b3e002c002816d004e037410b8e87046e024412e839b00210006001800d0142002c0028009000e000c00680011b5a) (ReplayFast.packedGroup 0 0x6002c00280011b3e009c0148007001a140c00080091ba6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25278 : (runProg 6 (evenMask 217) (s25278,get4 s25278 0) p25278).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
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
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h35 h50 h51 h53 h57 h67 h68 h74 h85 h99 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u71 := (R u68 (R u67 (R u65 Z115 65) 67) 68)
  have u75 := (R u68 (R u67 (R u65 Z116 65) 67) 68)
  have u83 := (R u68 (R u67 (R u65 Z117 65) 67) 68)
  have u4 := (R u68 Z141 68)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s25278 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1376,Z5290,Z1376,Z1376⟩,⟨(R u48 Z2247 48),(R Z6420 u83 83),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3031,(R (R Z7733 u35 35) u99 99),Z3031,Z3031⟩⟩,⟨⟨(R Z403 u71 71),Z4523,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u96 Z1559 96),Z5484,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2389 112),(R Z6918 u75 75),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3235⟩,⟨⟨(R (R Z771 u71 71) u75 75),Z4931,(R (R Z771 u71 71) u75 75),(R (R Z771 u71 71) u75 75)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5703,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R (R Z7119 u35 35) u71 71) u99 99),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3446⟩,⟨⟨(R u21 Z1149 21),Z5140,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u48 Z2041 48),Z6046,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2820,Z7443,Z2820,Z2820⟩,Z3663⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z3877,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨(R u32 Z1431 32),Z5311,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2285 112),Z6530,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3052,(R (R Z7776 u35 35) u99 99),Z3052,Z3052⟩⟩,⟨⟨Z565,Z4707,Z565,Z565⟩,⟨(R u96 Z1602 96),Z5539,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2431 112),Z6951,(R u112 Z2431 112),(R u112 Z2431 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z900,Z5045,Z900,Z900⟩,⟨(R Z1896 u53 53),Z5760,(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨Z2663,(R Z7149 u71 71),Z2663,Z2663⟩,Z3496⟩,⟨⟨(R u32 Z1209 32),Z5178,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2084,(R (R (R Z6136 u35 35) u71 71) u99 99),Z2084,Z2084⟩,⟨(R u118 Z2867 118),(R Z7494 u83 83),(R u118 Z2867 118),(R u118 Z2867 118)⟩,Z3699⟩⟩,⟨⟨⟨Z262,Z4067,Z262,Z262⟩,⟨(R u21 Z1484 21),Z5368,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2331,(R (R Z6580 u35 35) u99 99),Z2331,Z2331⟩,⟨Z3115,Z7807,Z3115,Z3115⟩⟩,⟨⟨(R Z644 u9 9),Z4777,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1639 32),Z5574,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2468 48),(R (R Z7001 u35 35) u99 99),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3327⟩,⟨⟨Z989,Z5069,Z989,Z989⟩,⟨(R u118 Z1956 118),Z5827,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u113 Z2719 113),(R Z7346 u75 75),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3531⟩,⟨⟨Z1254,Z5206,Z1254,Z1254⟩,⟨(R Z2158 u10 10),Z6294,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2942,(R (R (R Z7579 u35 35) u83 83) u99 99),Z2942,Z2942⟩,Z3760⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4243,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1519,Z5401,Z1519,Z1519⟩,⟨(R u48 Z2350 48),Z6660,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3158⟩,⟨⟨(R u74 Z702 74),Z4875,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1656 96),Z5660,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2485 112),(R (R Z7053 u71 71) u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3394⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5107,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z2001,Z5865,Z2001,Z2001⟩,⟨(R u118 Z2780 118),(R Z7382 u75 75),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3616⟩,⟨⟨(R Z1333 u10 10),Z5256,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2183,Z6346,Z2183,Z2183⟩,⟨Z2995,Z7696,Z2995,Z2995⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3864,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1407 u75 75) u83 83),Z5294,(R (R Z1407 u75 75) u83 83),(R (R Z1407 u75 75) u83 83)⟩,⟨(R u48 Z2254 48),(R Z6440 u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3035,(R (R Z7738 u35 35) u99 99),Z3035,Z3035⟩⟩,⟨⟨(R u74 Z504 74),Z4547,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1573 32),Z5505,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2403 48),(R Z6925 u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3250⟩,⟨⟨(R (R Z775 u71 71) u75 75),Z4960,(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,⟨(R Z1839 u35 35),Z5707,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u113 Z2602 113),(R Z7126 u71 71),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3452⟩,⟨⟨(R u21 Z1163 21),Z5146,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u48 Z2048 48),Z6064,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2827,(R (R Z7454 u35 35) u99 99),Z2827,Z2827⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3881,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1445 96),Z5332,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2302,Z6540,Z2302,Z2302⟩,⟨Z3075,(R (R Z7781 u35 35) u99 99),Z3075,Z3075⟩⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z4751,(R (R Z591 u4 4) u10 10),(R (R Z591 u4 4) u10 10)⟩,⟨(R u96 Z1607 96),Z5547,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2435 112),(R (R (R Z6962 u35 35) u83 83) u99 99),(R u112 Z2435 112),(R u112 Z2435 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5057,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5784,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2673,(R Z7296 u75 75),Z2673,Z2673⟩,Z3503⟩,⟨⟨(R u32 Z1218 32),Z5183,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z6158 u71 71),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R u118 Z2879 118),Z7525,(R u118 Z2879 118),(R u118 Z2879 118)⟩,Z3706⟩⟩,⟨⟨⟨Z266,Z4147,Z266,Z266⟩,⟨Z1498,Z5378,Z1498,Z1498⟩,⟨Z2335,(R (R Z6596 u35 35) u99 99),Z2335,Z2335⟩,Z3132⟩,⟨⟨Z660,Z4789,Z660,Z660⟩,⟨(R u96 Z1644 96),Z5581,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2473 112),(R (R Z7006 u35 35) u99 99),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3335⟩,⟨⟨Z1004,Z5076,Z1004,Z1004⟩,⟨(R u118 Z1962 118),Z5837,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2768 118),(R Z7361 u75 75),(R u118 Z2768 118),(R u118 Z2768 118)⟩,Z3557⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5217,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u74 Z2166 74),Z6306,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2962,(R (R (R Z7598 u35 35) u83 83) u99 99),Z2962,Z2962⟩,Z3764⟩⟩,⟨⟨⟨Z314,Z4383,Z314,Z314⟩,⟨(R u32 Z1523 32),Z5407,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2360 48),Z6692,(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R Z3180 u54 54)⟩,⟨⟨Z724,Z4900,Z724,Z724⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5679,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2507 113),(R (R Z7061 u71 71) u75 75),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3424⟩,⟨⟨Z1095,Z5113,Z1095,Z1095⟩,⟨Z2017,Z5872,Z2017,Z2017⟩,⟨(R u118 Z2784 118),Z7403,(R u118 Z2784 118),(R u118 Z2784 118)⟩,Z3620⟩,⟨⟨(R u74 Z1341 74),Z5261,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R Z2211 u35 35),(R (R Z6366 u35 35) u99 99),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z2999,(R (R Z7701 u35 35) u99 99),Z2999,Z2999⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z174 67) 68),Z3869,(R u68 (R u67 Z174 67) 68),(R u68 (R u67 Z174 67) 68)⟩,⟨(R (R Z1411 u75 75) u83 83),Z5301,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨(R u48 Z2261 48),Z6496,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3043,Z7757,Z3043,Z3043⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4575,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1578 32),Z5525,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2407 48),(R (R Z6937 u35 35) u99 99),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3254⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5001,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1856,Z5727,Z1856,Z1856⟩,⟨Z2628,(R (R (R Z7137 u35 35) u71 71) u99 99),Z2628,Z2628⟩,Z3458⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z5160,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u112 Z2064 112),Z6086,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2835,(R (R Z7459 u35 35) u99 99),Z2835,Z2835⟩,Z3677⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3885,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1452 96),Z5337,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2312,Z6558,Z2312,Z2312⟩,⟨Z3081,(R (R Z7786 u35 35) u99 99),Z3081,Z3081⟩⟩,⟨⟨Z620,Z4762,Z620,Z620⟩,⟨(R u32 Z1628 32),Z5562,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2456 48),Z6984,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3319⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5061,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1924,Z5795,Z1924,Z1924⟩,⟨Z2677,(R Z7304 u75 75),Z2677,Z2677⟩,Z3512⟩,⟨⟨(R u96 Z1235 96),Z5189,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2130 u97 97),(R Z6252 u75 75),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u113 Z2927 113),(R (R Z7535 u35 35) u99 99),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3713⟩⟩,⟨⟨⟨Z287,Z4207,Z287,Z287⟩,⟨Z1508,Z5390,Z1508,Z1508⟩,⟨Z2339,Z6608,Z2339,Z2339⟩,Z3150⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4802,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1648 96),Z5586,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2477 112),Z7013,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3372⟩,⟨⟨(R u68 Z1029 68),Z5081,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u118 Z1969 118),Z5848,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2772 118),(R (R (R Z7367 u35 35) u75 75) u99 99),(R u118 Z2772 118),(R u118 Z2772 118)⟩,Z3564⟩,⟨⟨Z1287,Z5233,Z1287,Z1287⟩,⟨(R u74 Z2171 74),(R (R Z6314 u35 35) u99 99),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z7603 u35 35) u83 83) u99 99),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3771⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4467,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1534 32),Z5416,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2364 48),Z6710,(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u118 Z3189 118)⟩,⟨⟨Z738,Z4909,Z738,Z738⟩,⟨Z1730,Z5687,Z1730,Z1730⟩,⟨(R u113 Z2515 113),(R Z7075 u71 71),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3430⟩,⟨⟨(R u118 Z1134 118),Z5131,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R Z2027 u71 71),Z5942,(R Z2027 u71 71),(R Z2027 u71 71)⟩,⟨Z2795,Z7410,Z2795,Z2795⟩,Z3639⟩,⟨⟨(R u74 Z1349 74),Z5265,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2236 u99 99),Z6392,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3018,Z7706,Z3018,Z3018⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z3873,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u32 Z1419 32),Z5305,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2275 112),Z6512,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3047,(R (R Z7772 u35 35) u99 99),Z3047,Z3047⟩⟩,⟨⟨Z522,Z4635,Z522,Z522⟩,⟨(R u32 Z1582 32),Z5531,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2411 48),(R Z6946 u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3262⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5007,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u68 Z1860 68),Z5745,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2648,(R (R (R Z7142 u35 35) u71 71) u99 99),Z2648,Z2648⟩,Z3467⟩,⟨⟨(R (R (R Z1200 u71 71) u83 83) u85 85),Z5170,(R (R (R Z1200 u71 71) u83 83) u85 85),(R (R (R Z1200 u71 71) u83 83) u85 85)⟩,⟨(R u112 Z2071 112),Z6098,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2840,Z7477,Z2840,Z2840⟩,Z3684⟩⟩,⟨⟨⟨Z258,Z4007,Z258,Z258⟩,⟨Z1476,Z5356,Z1476,Z1476⟩,⟨Z2317,(R (R Z6570 u35 35) u99 99),Z2317,Z2317⟩,⟨Z3104,(R (R Z7794 u35 35) u99 99),Z3104,Z3104⟩⟩,⟨⟨Z633,Z4769,Z633,Z633⟩,⟨(R u32 Z1633 32),Z5566,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2461 48),Z6993,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3323⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5065,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1948 u54 54),Z5810,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R (R (R Z7323 u35 35) u75 75) u83 83) u99 99),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z3521⟩,⟨⟨(R u96 Z1242 96),Z5200,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6284 u75 75),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u113 Z2934 113),Z7539,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3741⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4223,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1515,Z5396,Z1515,Z1515⟩,⟨Z2343,Z6628,Z2343,Z2343⟩,Z3154⟩,⟨⟨Z680,Z4843,Z680,Z680⟩,⟨(R u96 Z1652 96),Z5649,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2481 112),Z7020,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3388⟩,⟨⟨(R u21 Z1045 21),Z5087,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z1981,Z5858,Z1981,Z1981⟩,⟨(R u118 Z2776 118),(R Z7375 u75 75),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3591⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z5248,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u74 Z2178 74),Z6328,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2991,(R Z7628 u83 83),Z2991,Z2991⟩,Z3821⟩⟩,⟨⟨⟨(R Z378 u4 4),Z4503,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1548 96),Z5430,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2378 112),(R (R (R Z6892 u35 35) u71 71) u99 99),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3211⟩,⟨⟨Z747,Z4926,Z747,Z747⟩,⟨(R Z1737 u50 50),Z5695,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u113 Z2551 113),(R Z7088 u71 71),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3436⟩,⟨⟨(R u118 Z1140 118),Z5136,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u48 Z2032 48),(R Z6032 u71 71),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7435 u35 35) u99 99),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3654⟩,⟨⟨Z1355,Z5272,Z1355,Z1355⟩,⟨(R (R Z2240 u75 75) u99 99),(R (R (R Z6413 u35 35) u83 83) u99 99),(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,⟨Z3026,Z7714,Z3026,Z3026⟩,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1380,Z5291,Z1380,Z1380⟩,⟨(R u48 Z2248 48),(R Z6424 u83 83),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3032,(R (R Z7734 u35 35) u99 99),Z3032,Z3032⟩⟩,⟨⟨(R u74 Z497 74),Z4527,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1560 96),Z5487,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2390 112),(R Z6922 u75 75),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3236⟩,⟨⟨(R (R Z772 u71 71) u75 75),Z4932,(R (R Z772 u71 71) u75 75),(R (R Z772 u71 71) u75 75)⟩,⟨(R (R Z1762 u66 66) u97 97),Z5704,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u113 Z2556 113),(R Z7120 u71 71),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3447⟩,⟨⟨Z1155,Z5143,Z1155,Z1155⟩,⟨(R u48 Z2044 48),(R Z6050 u83 83),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2821,(R (R Z7444 u35 35) u99 99),Z2821,Z2821⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3878,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1432 32),Z5312,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2286 112),Z6532,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3054,(R (R Z7778 u35 35) u99 99),Z3054,Z3054⟩⟩,⟨⟨(R (R Z586 u4 4) u10 10),Z4719,(R (R Z586 u4 4) u10 10),(R (R Z586 u4 4) u10 10)⟩,⟨(R u96 Z1604 96),Z5540,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2432 112),Z6953,(R u112 Z2432 112),(R u112 Z2432 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5053,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R Z1897 u53 53),Z5764,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2664,(R Z7151 u71 71),Z2664,Z2664⟩,Z3498⟩,⟨⟨(R u32 Z1210 32),Z5179,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2105 u9 9),(R Z6148 u71 71),(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R u118 Z2869 118),(R (R Z7513 u35 35) u99 99),(R u118 Z2869 118),(R u118 Z2869 118)⟩,Z3701⟩⟩,⟨⟨⟨Z263,Z4091,Z263,Z263⟩,⟨Z1485,Z5372,Z1485,Z1485⟩,⟨Z2332,(R (R Z6586 u35 35) u99 99),Z2332,Z2332⟩,Z3121⟩,⟨⟨Z647,Z4778,Z647,Z647⟩,⟨(R u32 Z1640 32),Z5575,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2469 48),(R (R Z7002 u35 35) u99 99),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3328⟩,⟨⟨Z991,Z5070,Z991,Z991⟩,⟨Z1957,Z5833,Z1957,Z1957⟩,⟨(R u113 Z2724 113),(R (R (R Z7353 u35 35) u75 75) u99 99),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3533⟩,⟨⟨Z1255,Z5211,Z1255,Z1255⟩,⟨(R Z2159 u10 10),Z6296,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2946,(R (R (R Z7588 u35 35) u83 83) u99 99),Z2946,Z2946⟩,Z3761⟩⟩,⟨⟨⟨Z308,Z4251,Z308,Z308⟩,⟨(R u32 Z1520 32),Z5402,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2351 48),Z6664,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3165⟩,⟨⟨Z706,Z4881,Z706,Z706⟩,⟨(R u96 Z1657 96),Z5662,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2487 112),(R (R Z7057 u71 71) u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3395⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z5108,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R Z2002 u35 35),Z5867,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R u118 Z2781 118),Z7400,(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3617⟩,⟨⟨Z1335,Z5258,Z1335,Z1335⟩,⟨Z2189,Z6348,Z2189,Z2189⟩,⟨Z2996,(R (R Z7697 u35 35) u99 99),Z2996,Z2996⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1408 u83 83),Z5296,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u48 Z2255 48),(R Z6444 u83 83),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3037,(R (R Z7739 u35 35) u99 99),Z3037,Z3037⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4551,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1575 32),Z5507,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2404 48),(R Z6929 u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3251⟩,⟨⟨Z777,Z4992,Z777,Z777⟩,⟨(R (R Z1840 u4 4) u35 35),Z5712,(R (R Z1840 u4 4) u35 35),(R (R Z1840 u4 4) u35 35)⟩,⟨(R u113 Z2603 113),(R (R (R Z7128 u35 35) u71 71) u99 99),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3454⟩,⟨⟨(R u21 Z1164 21),Z5147,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2050 48),(R (R Z6066 u35 35) u99 99),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2830,(R (R Z7455 u35 35) u99 99),Z2830,Z2830⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3882,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1446 96),Z5333,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2305,Z6544,Z2305,Z2305⟩,⟨Z3077,(R (R Z7783 u35 35) u99 99),Z3077,Z3077⟩⟩,⟨⟨(R u74 (R u68 Z605 68) 74),Z4752,(R u74 (R u68 Z605 68) 74),(R u74 (R u68 Z605 68) 74)⟩,⟨(R u96 Z1608 96),Z5548,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2436 112),(R Z6963 u83 83),(R u112 Z2436 112),(R u112 Z2436 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z920,Z5058,Z920,Z920⟩,⟨(R (R Z1920 u69 69) u97 97),Z5785,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2674,(R (R (R Z7298 u35 35) u75 75) u99 99),Z2674,Z2674⟩,Z3505⟩,⟨⟨(R u32 Z1219 32),Z5184,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2110,(R Z6160 u71 71),Z2110,Z2110⟩,⟨Z2891,(R (R Z7531 u35 35) u99 99),Z2891,Z2891⟩,Z3707⟩⟩,⟨⟨⟨Z267,Z4159,Z267,Z267⟩,⟨Z1502,Z5380,Z1502,Z1502⟩,⟨Z2336,(R (R Z6598 u35 35) u99 99),Z2336,Z2336⟩,Z3139⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4791,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1645 96),Z5582,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2474 112),(R (R Z7007 u35 35) u99 99),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3337⟩,⟨⟨(R Z1014 u4 4),Z5077,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1963,Z5839,Z1963,Z1963⟩,⟨(R u118 Z2769 118),(R (R (R Z7362 u35 35) u75 75) u99 99),(R u118 Z2769 118),(R u118 Z2769 118)⟩,Z3559⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5224,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2167,Z6308,Z2167,Z2167⟩,⟨Z2965,(R (R (R Z7599 u35 35) u83 83) u99 99),Z2965,Z2965⟩,Z3765⟩⟩,⟨⟨⟨Z315,Z4391,Z315,Z315⟩,⟨(R u32 Z1531 32),Z5412,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2361 48),Z6696,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3181⟩,⟨⟨Z735,Z4902,Z735,Z735⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5680,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2508 113),(R Z7068 u71 71),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3425⟩,⟨⟨(R u21 Z1100 21),Z5122,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z2024 u99 99),Z5879,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u118 Z2785 118),Z7404,(R u118 Z2785 118),(R u118 Z2785 118)⟩,Z3632⟩,⟨⟨Z1342,Z5262,Z1342,Z1342⟩,⟨(R Z2214 u35 35),(R (R Z6368 u35 35) u99 99),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3005,(R (R Z7702 u35 35) u99 99),Z3005,Z3005⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z175 67) 68),Z3870,(R u68 (R u67 Z175 67) 68),(R u68 (R u67 Z175 67) 68)⟩,⟨(R (R Z1412 u75 75) u83 83),Z5302,(R (R Z1412 u75 75) u83 83),(R (R Z1412 u75 75) u83 83)⟩,⟨(R u112 Z2269 112),(R (R Z6498 u35 35) u99 99),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3044,Z7758,Z3044,Z3044⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4587,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1579 32),Z5526,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2408 48),Z6939,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3258⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5003,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u68 Z1857 68),Z5733,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2645,(R (R (R Z7138 u35 35) u71 71) u99 99),Z2645,Z2645⟩,Z3460⟩,⟨⟨(R (R (R Z1197 u71 71) u83 83) u85 85),Z5164,(R (R (R Z1197 u71 71) u83 83) u85 85),(R (R (R Z1197 u71 71) u83 83) u85 85)⟩,⟨(R u112 Z2065 112),Z6088,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2837,(R (R Z7460 u35 35) u99 99),Z2837,Z2837⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3886,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1457 96),Z5338,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2313,Z6560,Z2313,Z2313⟩,⟨Z3092,(R (R Z7791 u35 35) u99 99),Z3092,Z3092⟩⟩,⟨⟨Z621,Z4763,Z621,Z621⟩,⟨(R u32 Z1629 32),Z5563,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2457 48),Z6985,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3320⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5062,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1931,Z5801,Z1931,Z1931⟩,⟨Z2678,(R (R (R Z7311 u35 35) u75 75) u99 99),Z2678,Z2678⟩,Z3515⟩,⟨⟨(R u96 Z1236 96),Z5191,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R (R Z6258 u35 35) u75 75) u99 99),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u113 Z2928 113),(R (R Z7536 u35 35) u99 99),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3716⟩⟩,⟨⟨⟨Z288,Z4211,Z288,Z288⟩,⟨Z1511,Z5391,Z1511,Z1511⟩,⟨Z2340,Z6616,Z2340,Z2340⟩,Z3151⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4807,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1649 96),Z5597,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2478 112),Z7015,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3378⟩,⟨⟨(R u68 Z1031 68),Z5082,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u118 Z1970 118),Z5849,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 Z2773 118),(R (R (R Z7368 u35 35) u75 75) u99 99),(R u118 Z2773 118),(R u118 Z2773 118)⟩,Z3566⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5236,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u74 Z2172 74),(R (R Z6316 u35 35) u99 99),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2984,(R (R (R Z7604 u35 35) u83 83) u99 99),Z2984,Z2984⟩,Z3773⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4471,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1535 32),Z5417,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2375 112),Z6712,(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u118 Z3192 118)⟩,⟨⟨Z739,Z4910,Z739,Z739⟩,⟨(R Z1733 u50 50),Z5691,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7080 u71 71),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3432⟩,⟨⟨(R u118 Z1137 118),Z5132,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R (R Z2028 u71 71) u99 99),Z5943,(R (R Z2028 u71 71) u99 99),(R (R Z2028 u71 71) u99 99)⟩,⟨Z2796,(R (R (R Z7414 u35 35) u83 83) u99 99),Z2796,Z2796⟩,Z3641⟩,⟨⟨(R u74 Z1350 74),Z5266,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R Z2237 u75 75) u99 99),Z6396,(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7709,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z3874,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u32 Z1425 32),Z5306,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2279 112),Z6520,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3048,(R (R Z7773 u35 35) u99 99),Z3048,Z3048⟩⟩,⟨⟨Z531,Z4639,Z531,Z531⟩,⟨(R u96 Z1599 96),Z5534,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2428 112),Z6948,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3264⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5028,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1865 u99 99),Z5746,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2659,(R (R (R Z7143 u35 35) u71 71) u99 99),Z2659,Z2659⟩,Z3488⟩,⟨⟨Z1201,Z5172,Z1201,Z1201⟩,⟨(R u112 Z2073 112),(R (R Z6118 u71 71) u83 83),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2864 u54 54),Z7487,(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z3686⟩⟩,⟨⟨⟨Z259,Z4011,Z259,Z259⟩,⟨(R u21 Z1480 21),Z5357,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2326,(R (R Z6572 u35 35) u99 99),Z2326,Z2326⟩,⟨Z3105,(R (R Z7795 u35 35) u99 99),Z3105,Z3105⟩⟩,⟨⟨Z634,Z4770,Z634,Z634⟩,⟨(R u32 Z1635 32),Z5569,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2462 48),Z6994,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3324⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5066,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1950 u54 54),Z5813,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R (R Z7324 u75 75) u83 83),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z3522⟩,⟨⟨(R u96 Z1244 96),Z5201,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2136,(R Z6288 u75 75),Z2136,Z2136⟩,⟨(R u113 Z2936 113),Z7545,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4227,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R Z1516 u85 85),Z5397,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2344,Z6640,Z2344,Z2344⟩,Z3155⟩,⟨⟨(R Z694 u10 10),Z4847,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1653 96),Z5651,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2482 112),Z7034,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3390⟩,⟨⟨(R u21 Z1050 21),Z5091,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1993,Z5859,Z1993,Z1993⟩,⟨(R u118 Z2777 118),(R Z7376 u75 75),(R u118 Z2777 118),(R u118 Z2777 118)⟩,Z3613⟩,⟨⟨Z1307,Z5250,Z1307,Z1307⟩,⟨Z2179,Z6336,Z2179,Z2179⟩,⟨Z2992,(R (R Z7688 u35 35) u99 99),Z2992,Z2992⟩,Z3822⟩⟩,⟨⟨⟨(R Z379 u4 4),Z4507,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1556 96),Z5453,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2385 112),(R Z6893 u71 71),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3222⟩,⟨⟨Z748,Z4927,Z748,Z748⟩,⟨Z1749,Z5696,Z1749,Z1749⟩,⟨(R u113 Z2552 113),(R (R (R (R Z7098 u35 35) u71 71) u83 83) u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3437⟩,⟨⟨(R u118 Z1141 118),Z5137,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u48 Z2035 48),(R Z6040 u75 75),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2813 u51 51) u53 53),Z7437,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3658⟩,⟨⟨Z1360,Z5275,Z1360,Z1360⟩,⟨(R (R Z2241 u75 75) u99 99),(R (R (R Z6414 u35 35) u83 83) u99 99),(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,⟨Z3028,Z7715,Z3028,Z3028⟩,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z3862,(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨Z1385,Z5292,Z1385,Z1385⟩,⟨(R u48 Z2249 48),(R Z6428 u83 83),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3033,(R (R Z7735 u35 35) u99 99),Z3033,Z3033⟩⟩,⟨⟨(R u74 Z498 74),Z4531,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1561 96),Z5488,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2401,(R (R (R Z6923 u35 35) u75 75) u99 99),Z2401,Z2401⟩,Z3248⟩,⟨⟨(R Z773 u75 75),Z4935,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5705,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u113 Z2557 113),(R Z7121 u71 71),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3449⟩,⟨⟨(R u21 Z1160 21),Z5144,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2045 48),Z6058,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2822,Z7452,Z2822,Z2822⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3879,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1440 96),Z5328,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2287 112),(R (R Z6534 u35 35) u99 99),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3055,(R (R Z7779 u35 35) u99 99),Z3055,Z3055⟩⟩,⟨⟨(R Z588 u10 10),Z4739,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1605 96),Z5541,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2433 112),Z6956,(R u112 Z2433 112),(R u112 Z2433 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5055,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1899,Z5766,Z1899,Z1899⟩,⟨Z2671,(R Z7152 u71 71),Z2671,Z2671⟩,Z3500⟩,⟨⟨(R u32 Z1215 32),Z5181,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6154 u71 71),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R u118 Z2870 118),(R (R Z7522 u35 35) u99 99),(R u118 Z2870 118),(R u118 Z2870 118)⟩,Z3703⟩⟩,⟨⟨⟨Z264,Z4119,Z264,Z264⟩,⟨(R u21 Z1486 21),Z5374,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2333,(R (R Z6588 u35 35) u99 99),Z2333,Z2333⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z648,Z4779,Z648,Z648⟩,⟨(R u32 Z1642 32),Z5576,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2471 48),(R (R Z7003 u35 35) u99 99),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3331⟩,⟨⟨Z993,Z5071,Z993,Z993⟩,⟨(R u118 Z1958 118),Z5834,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 Z2763 118),(R Z7354 u75 75),(R u118 Z2763 118),(R u118 Z2763 118)⟩,Z3553⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z5213,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R Z2161 u10 10),(R Z6298 u83 83),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z2958,(R Z7590 u83 83),Z2958,Z2958⟩,Z3762⟩⟩,⟨⟨⟨Z309,Z4339,Z309,Z309⟩,⟨(R u32 Z1521 32),Z5404,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2352 48),Z6668,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3168⟩,⟨⟨(R u74 Z715 74),Z4892,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1658 96),Z5670,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R Z7058 u71 71) u75 75),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,Z3397⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z5109,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R Z2003 u35 35),Z5870,(R Z2003 u35 35),(R Z2003 u35 35)⟩,⟨(R u118 Z2782 118),Z7401,(R u118 Z2782 118),(R u118 Z2782 118)⟩,Z3618⟩,⟨⟨(R u74 Z1336 74),Z5259,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2192,Z6358,Z2192,Z2192⟩,⟨Z2997,(R (R Z7698 u35 35) u99 99),Z2997,Z2997⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z172 67) 68),Z3867,(R u68 (R u67 Z172 67) 68),(R u68 (R u67 Z172 67) 68)⟩,⟨(R Z1409 u75 75),Z5298,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨(R u48 Z2259 48),(R Z6448 u83 83),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3041,(R (R Z7740 u35 35) u99 99),Z3041,Z3041⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4559,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1576 32),Z5513,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2405 48),(R Z6931 u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3252⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4994,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1843 u4 4) u35 35),Z5720,(R (R Z1843 u4 4) u35 35),(R (R Z1843 u4 4) u35 35)⟩,⟨(R u113 Z2612 113),(R Z7130 u71 71),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3455⟩,⟨⟨Z1167,Z5151,Z1167,Z1167⟩,⟨(R u112 Z2058 112),(R (R Z6068 u35 35) u99 99),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2833,(R (R Z7457 u35 35) u99 99),Z2833,Z2833⟩,Z3674⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3883,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1450 96),Z5334,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2310,Z6548,Z2310,Z2310⟩,⟨Z3078,(R (R Z7784 u35 35) u99 99),Z3078,Z3078⟩⟩,⟨⟨(R u74 (R u68 Z606 68) 74),Z4754,(R u74 (R u68 Z606 68) 74),(R u74 (R u68 Z606 68) 74)⟩,⟨Z1624,Z5549,Z1624,Z1624⟩,⟨(R u112 Z2437 112),(R Z6964 u83 83),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3317⟩,⟨⟨Z927,Z5059,Z927,Z927⟩,⟨(R (R Z1922 u69 69) u97 97),Z5787,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2675,(R Z7300 u75 75),Z2675,Z2675⟩,Z3506⟩,⟨⟨(R u32 Z1221 32),Z5185,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2115,(R Z6236 u75 75),Z2115,Z2115⟩,⟨(R u113 Z2921 113),(R (R Z7532 u35 35) u99 99),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3708⟩⟩,⟨⟨⟨Z271,Z4187,Z271,Z271⟩,⟨Z1504,Z5381,Z1504,Z1504⟩,⟨Z2337,(R (R Z6600 u35 35) u99 99),Z2337,Z2337⟩,Z3141⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4793,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1646 96),Z5583,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2475 112),(R (R Z7008 u35 35) u99 99),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3339⟩,⟨⟨(R Z1015 u4 4),Z5078,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u118 Z1966 118),Z5841,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2770 118),(R (R (R Z7363 u35 35) u75 75) u99 99),(R u118 Z2770 118),(R u118 Z2770 118)⟩,Z3560⟩,⟨⟨Z1281,Z5227,Z1281,Z1281⟩,⟨(R u74 Z2169 74),Z6310,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R (R Z7601 u35 35) u83 83) u99 99),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3767⟩⟩,⟨⟨⟨Z320,Z4399,Z320,Z320⟩,⟨(R u32 Z1532 32),Z5413,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2362 48),Z6704,(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R Z3182 u54 54)⟩,⟨⟨Z736,Z4903,Z736,Z736⟩,⟨Z1712,Z5685,Z1712,Z1712⟩,⟨(R u113 Z2511 113),(R Z7071 u71 71),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3427⟩,⟨⟨(R u21 Z1101 21),Z5127,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z2025 u71 71) u99 99),Z5914,(R (R Z2025 u71 71) u99 99),(R (R Z2025 u71 71) u99 99)⟩,⟨(R u118 Z2786 118),Z7405,(R u118 Z2786 118),(R u118 Z2786 118)⟩,Z3635⟩,⟨⟨(R u74 Z1343 74),Z5263,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2218,Z6380,Z2218,Z2218⟩,⟨Z3006,(R (R Z7704 u35 35) u99 99),Z3006,Z3006⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z176 67) 68),Z3871,(R u68 (R u67 Z176 67) 68),(R u68 (R u67 Z176 67) 68)⟩,⟨(R u32 Z1414 32),Z5303,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2273 112),(R (R Z6500 u35 35) u99 99),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3045,(R (R Z7769 u35 35) u99 99),Z3045,Z3045⟩⟩,⟨⟨Z518,Z4619,Z518,Z518⟩,⟨(R u32 Z1580 32),Z5529,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2409 48),Z6940,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3260⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5005,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1858,Z5743,Z1858,Z1858⟩,⟨Z2646,(R (R (R Z7139 u35 35) u71 71) u99 99),Z2646,Z2646⟩,Z3463⟩,⟨⟨(R (R Z1198 u71 71) u85 85),Z5166,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u112 Z2067 112),Z6090,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2838,Z7471,Z2838,Z2838⟩,Z3680⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3983,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u96 Z1458 96),Z5339,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2314,Z6564,Z2314,Z2314⟩,⟨Z3101,(R (R Z7792 u35 35) u99 99),Z3101,Z3101⟩⟩,⟨⟨Z622,Z4764,Z622,Z622⟩,⟨(R u32 Z1630 32),Z5564,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2458 48),Z6989,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3321⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5063,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1933,Z5803,Z1933,Z1933⟩,⟨Z2679,(R Z7312 u75 75),Z2679,Z2679⟩,Z3517⟩,⟨⟨(R u96 Z1238 96),Z5192,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6264 u75 75),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u113 Z2930 113),(R (R Z7537 u35 35) u99 99),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3719⟩⟩,⟨⟨⟨Z289,Z4215,Z289,Z289⟩,⟨(R Z1513 u85 85),Z5393,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2341,Z6620,Z2341,Z2341⟩,Z3152⟩,⟨⟨Z671,Z4818,Z671,Z671⟩,⟨(R u96 Z1650 96),Z5603,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2479 112),Z7016,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3384⟩,⟨⟨(R Z1037 u83 83),Z5083,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨Z1972,Z5852,Z1972,Z1972⟩,⟨(R u118 Z2774 118),(R (R (R Z7369 u35 35) u75 75) u99 99),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3575⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5242,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2176,Z6320,Z2176,Z2176⟩,⟨Z2985,(R Z7610 u83 83),Z2985,Z2985⟩,Z3774⟩⟩,⟨⟨⟨Z353,Z4487,Z353,Z353⟩,⟨(R u96 Z1546 96),Z5423,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2376 112),(R (R Z6885 u71 71) u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,(R u118 Z3201 118)⟩,⟨⟨Z740,Z4915,Z740,Z740⟩,⟨(R Z1735 u50 50),Z5692,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z7081 u71 71),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3433⟩,⟨⟨Z1138,Z5133,Z1138,Z1138⟩,⟨(R (R Z2029 u71 71) u99 99),Z5951,(R (R Z2029 u71 71) u99 99),(R (R Z2029 u71 71) u99 99)⟩,⟨Z2797,(R Z7417 u83 83),Z2797,Z2797⟩,Z3652⟩,⟨⟨(R u74 Z1352 74),Z5267,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2238 u75 75),Z6398,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7711,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z3875,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u32 Z1426 32),Z5308,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2280 112),Z6524,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3050,(R (R Z7774 u35 35) u99 99),Z3050,Z3050⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4671,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1600 96),Z5537,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2429 112),Z6949,(R u112 Z2429 112),(R u112 Z2429 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z883,Z5030,Z883,Z883⟩,⟨Z1871,Z5749,Z1871,Z1871⟩,⟨Z2661,(R (R (R Z7144 u35 35) u71 71) u99 99),Z2661,Z2661⟩,Z3491⟩,⟨⟨(R u32 Z1203 32),Z5173,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2076 112),(R Z6128 u71 71),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2865,(R Z7491 u83 83),Z2865,Z2865⟩,Z3688⟩⟩,⟨⟨⟨Z260,Z4019,Z260,Z260⟩,⟨Z1482,Z5361,Z1482,Z1482⟩,⟨Z2327,(R (R Z6574 u35 35) u99 99),Z2327,Z2327⟩,⟨Z3108,(R (R Z7796 u35 35) u99 99),Z3108,Z3108⟩⟩,⟨⟨Z638,Z4773,Z638,Z638⟩,⟨(R u32 Z1636 32),Z5570,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2465 48),Z6995,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3325⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5067,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u118 Z1953 118),Z5815,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R (R Z7325 u75 75) u83 83),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z3524⟩,⟨⟨(R u96 Z1245 96),Z5202,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2144,(R Z6290 u75 75),Z2144,Z2144⟩,⟨(R u113 Z2937 113),Z7551,(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z3758⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4231,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R Z1517 u85 85),Z5399,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2345,Z6648,Z2345,Z2345⟩,Z3156⟩,⟨⟨Z695,Z4848,Z695,Z695⟩,⟨(R u96 Z1654 96),Z5657,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2483 112),Z7035,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3392⟩,⟨⟨(R u21 Z1056 21),Z5097,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R Z1998 u35 35),Z5861,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R u118 Z2778 118),(R Z7377 u75 75),(R u118 Z2778 118),(R u118 Z2778 118)⟩,Z3614⟩,⟨⟨Z1316,Z5251,Z1316,Z1316⟩,⟨(R u74 Z2180 74),Z6340,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2993,Z7689,Z2993,Z2993⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z391 68),Z4511,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u96 Z1557 96),Z5455,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2386 112),(R Z6894 u71 71),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3228⟩,⟨⟨Z749,Z4929,Z749,Z749⟩,⟨Z1750,Z5697,Z1750,Z1750⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R Z7105 u71 71) u83 83),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3439⟩,⟨⟨(R Z1142 u85 85),Z5138,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2038 48),Z6042,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2818,Z7438,Z2818,Z2818⟩,Z3660⟩,⟨⟨Z1374,Z5280,Z1374,Z1374⟩,⟨Z2242,(R (R (R Z6415 u35 35) u83 83) u99 99),Z2242,Z2242⟩,⟨Z3029,Z7717,Z3029,Z3029⟩,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z41 1),Z3863,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1399,Z5293,Z1399,Z1399⟩,⟨(R u48 Z2253 48),(R Z6436 u83 83),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3034,(R (R Z7737 u35 35) u99 99),Z3034,Z3034⟩⟩,⟨⟨(R u74 Z501 74),Z4543,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1572,Z5497,Z1572,Z1572⟩,⟨(R u48 Z2402 48),(R Z6924 u75 75),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3249⟩,⟨⟨(R Z774 u71 71),Z4936,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1818,Z5706,Z1818,Z1818⟩,⟨(R u113 Z2558 113),(R Z7124 u71 71),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3451⟩,⟨⟨(R u21 Z1161 21),Z5145,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u48 Z2047 48),Z6062,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2823,(R (R Z7453 u35 35) u99 99),Z2823,Z2823⟩,Z3668⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3880,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1444 96),Z5330,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2295,(R (R Z6536 u35 35) u99 99),Z2295,Z2295⟩,⟨Z3056,(R (R Z7780 u35 35) u99 99),Z3056,Z3056⟩⟩,⟨⟨(R Z590 u4 4),Z4745,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1606 96),Z5543,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2434 112),(R Z6961 u83 83),(R u112 Z2434 112),(R u112 Z2434 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5056,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R Z1918 u97 97),Z5777,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2672,(R Z7171 u71 71),Z2672,Z2672⟩,Z3501⟩,⟨⟨(R u32 Z1216 32),Z5182,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6156 u71 71),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R u118 Z2878 118),Z7523,(R u118 Z2878 118),(R u118 Z2878 118)⟩,Z3704⟩⟩,⟨⟨⟨Z265,Z4123,Z265,Z265⟩,⟨Z1489,Z5376,Z1489,Z1489⟩,⟨Z2334,(R (R Z6592 u35 35) u99 99),Z2334,Z2334⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z654,Z4782,Z654,Z654⟩,⟨(R u96 Z1643 96),Z5580,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2472 112),(R (R Z7005 u35 35) u99 99),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3333⟩,⟨⟨Z1002,Z5072,Z1002,Z1002⟩,⟨(R u118 Z1960 118),Z5836,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2764 118),(R Z7355 u75 75),(R u118 Z2764 118),(R u118 Z2764 118)⟩,Z3555⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5216,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2164,(R Z6300 u83 83),Z2164,Z2164⟩,⟨Z2959,(R (R (R Z7597 u35 35) u83 83) u99 99),Z2959,Z2959⟩,Z3763⟩⟩,⟨⟨⟨Z310,Z4379,Z310,Z310⟩,⟨(R u32 Z1522 32),Z5406,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2359 48),Z6672,(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R Z3179 u54 54)⟩,⟨⟨Z721,Z4899,Z721,Z721⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5671,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2506 113),(R (R (R (R Z7059 u35 35) u71 71) u75 75) u99 99),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3399⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z5110,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z2006,Z5871,Z2006,Z2006⟩,⟨(R u118 Z2783 118),(R (R Z7402 u35 35) u99 99),(R u118 Z2783 118),(R u118 Z2783 118)⟩,Z3619⟩,⟨⟨(R u74 Z1339 74),Z5260,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2205,Z6362,Z2205,Z2205⟩,⟨Z2998,(R (R Z7699 u35 35) u99 99),Z2998,Z2998⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z173 67) 68),Z3868,(R u68 (R u67 Z173 67) 68),(R u68 (R u67 Z173 67) 68)⟩,⟨(R (R Z1410 u75 75) u83 83),Z5299,(R (R Z1410 u75 75) u83 83),(R (R Z1410 u75 75) u83 83)⟩,⟨(R u48 Z2260 48),Z6494,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3042,Z7747,Z3042,Z3042⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4567,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1577 32),Z5524,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2406 48),Z6932,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3253⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5000,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1844 u4 4),Z5724,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R (R Z2626 u83 83) u99 99),(R Z7136 u71 71),(R (R Z2626 u83 83) u99 99),(R (R Z2626 u83 83) u99 99)⟩,Z3456⟩,⟨⟨(R (R (R Z1195 u71 71) u83 83) u85 85),Z5156,(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R Z1195 u71 71) u83 83) u85 85)⟩,⟨(R u112 Z2061 112),Z6070,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2834,(R (R Z7458 u35 35) u99 99),Z2834,Z2834⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3884,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1451 96),Z5336,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2311,Z6556,Z2311,Z2311⟩,⟨Z3080,(R (R Z7785 u35 35) u99 99),Z3080,Z3080⟩⟩,⟨⟨Z618,Z4757,Z618,Z618⟩,⟨(R u32 Z1627 32),Z5558,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2453,(R (R Z6983 u35 35) u99 99),Z2453,Z2453⟩,Z3318⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5060,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R Z1923 u69 69) u97 97),Z5788,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2676,(R Z7301 u75 75),Z2676,Z2676⟩,Z3510⟩,⟨⟨(R u96 Z1229 96),Z5186,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2121,(R (R Z6244 u75 75) u83 83),Z2121,Z2121⟩,⟨(R u113 Z2924 113),(R (R Z7533 u35 35) u99 99),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3710⟩⟩,⟨⟨⟨Z272,Z4199,Z272,Z272⟩,⟨Z1505,Z5389,Z1505,Z1505⟩,⟨Z2338,Z6604,Z2338,Z2338⟩,Z3147⟩,⟨⟨(R Z668 u69 69),Z4797,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1647 96),Z5585,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2476 112),Z7010,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3341⟩,⟨⟨(R u68 Z1027 68),Z5080,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u118 Z1967 118),Z5842,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2771 118),(R (R (R Z7364 u35 35) u75 75) u99 99),(R u118 Z2771 118),(R u118 Z2771 118)⟩,Z3561⟩,⟨⟨Z1284,Z5230,Z1284,Z1284⟩,⟨Z2170,Z6312,Z2170,Z2170⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7602 u35 35) u83 83) u99 99),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3769⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4411,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1533 32),Z5414,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2363 48),Z6708,(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R Z3184 u54 54)⟩,⟨⟨Z737,Z4904,Z737,Z737⟩,⟨Z1723,Z5686,Z1723,Z1723⟩,⟨(R u113 Z2512 113),(R (R (R Z7073 u35 35) u71 71) u99 99),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3428⟩,⟨⟨(R Z1121 u54 54),Z5128,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R (R Z2026 u71 71) u99 99),Z5930,(R (R Z2026 u71 71) u99 99),(R (R Z2026 u71 71) u99 99)⟩,⟨Z2787,Z7408,Z2787,Z2787⟩,Z3637⟩,⟨⟨(R u74 Z1347 74),Z5264,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2227,Z6388,Z2227,Z2227⟩,⟨Z3009,Z7705,Z3009,Z3009⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z177 67) 68),Z3872,(R u68 (R u67 Z177 67) 68),(R u68 (R u67 Z177 67) 68)⟩,⟨(R u32 Z1418 32),Z5304,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2274 112),Z6508,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3046,(R (R Z7770 u35 35) u99 99),Z3046,Z3046⟩⟩,⟨⟨Z519,Z4627,Z519,Z519⟩,⟨(R u32 Z1581 32),Z5530,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2410 48),Z6945,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3261⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5006,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u68 Z1859 68),Z5744,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2647,(R (R (R Z7141 u35 35) u71 71) u99 99),Z2647,Z2647⟩,Z3465⟩,⟨⟨(R (R Z1199 u71 71) u83 83),Z5167,(R (R Z1199 u71 71) u83 83),(R (R Z1199 u71 71) u83 83)⟩,⟨(R u112 Z2070 112),Z6092,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2839,Z7476,Z2839,Z2839⟩,Z3683⟩⟩,⟨⟨⟨Z247,Z3995,Z247,Z247⟩,⟨Z1466,Z5353,Z1466,Z1466⟩,⟨Z2315,Z6566,Z2315,Z2315⟩,⟨Z3103,(R (R Z7793 u35 35) u99 99),Z3103,Z3103⟩⟩,⟨⟨Z628,Z4768,Z628,Z628⟩,⟨(R u32 Z1632 32),Z5565,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2460 48),(R (R Z6992 u35 35) u99 99),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3322⟩,⟨⟨Z941,Z5064,Z941,Z941⟩,⟨(R Z1945 u54 54),Z5806,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2680,(R Z7313 u75 75),Z2680,Z2680⟩,Z3519⟩,⟨⟨(R u96 Z1241 96),Z5197,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6272 u75 75),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u113 Z2933 113),(R (R Z7538 u35 35) u99 99),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3724⟩⟩,⟨⟨⟨Z293,Z4219,Z293,Z293⟩,⟨(R Z1514 u85 85),Z5395,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2342,Z6624,Z2342,Z2342⟩,Z3153⟩,⟨⟨Z679,Z4824,Z679,Z679⟩,⟨(R u96 Z1651 96),Z5624,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2480 112),Z7019,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3385⟩,⟨⟨(R u21 Z1044 21),Z5086,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1977,Z5856,Z1977,Z1977⟩,⟨(R u118 Z2775 118),(R Z7370 u75 75),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3579⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z5247,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u74 Z2177 74),Z6324,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2988,(R Z7616 u83 83),Z2988,Z2988⟩,Z3820⟩⟩,⟨⟨⟨Z377,Z4491,Z377,Z377⟩,⟨(R u96 Z1547 96),Z5427,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2377 112),(R Z6890 u71 71),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3207⟩,⟨⟨Z741,Z4916,Z741,Z741⟩,⟨(R Z1736 u50 50),Z5694,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u113 Z2550 113),(R (R (R Z7086 u35 35) u71 71) u99 99),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3434⟩,⟨⟨(R u118 Z1139 118),Z5134,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2030,(R Z6030 u71 71),Z2030,Z2030⟩,⟨Z2807,Z7434,Z2807,Z2807⟩,Z3653⟩,⟨⟨(R u74 Z1353 74),Z5271,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R Z2239 u75 75) u99 99),(R Z6408 u83 83),(R (R Z2239 u75 75) u99 99),(R (R Z2239 u75 75) u99 99)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7712,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z3876,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u32 Z1430 32),Z5309,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2281 112),Z6528,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3051,(R (R Z7775 u35 35) u99 99),Z3051,Z3051⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4691,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1601 96),Z5538,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2430 112),(R (R Z6950 u35 35) u99 99),(R u112 Z2430 112),(R u112 Z2430 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z895,Z5036,Z895,Z895⟩,⟨(R Z1894 u53 53),Z5751,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2662,(R Z7145 u71 71),Z2662,Z2662⟩,Z3495⟩,⟨⟨(R u32 Z1206 32),Z5177,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2083,(R (R (R Z6134 u35 35) u71 71) u99 99),Z2083,Z2083⟩,⟨(R Z2866 u54 54),(R (R (R Z7492 u35 35) u83 83) u99 99),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3697⟩⟩,⟨⟨⟨Z261,Z4055,Z261,Z261⟩,⟨(R u21 Z1483 21),Z5362,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2330,(R (R Z6576 u35 35) u99 99),Z2330,Z2330⟩,⟨Z3109,Z7800,Z3109,Z3109⟩⟩,⟨⟨(R Z643 u9 9),Z4775,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1638 32),Z5571,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2466 48),Z6998,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3326⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5068,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1955,Z5816,Z1955,Z1955⟩,⟨(R u113 Z2718 113),(R (R (R Z7344 u35 35) u75 75) u99 99),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3525⟩,⟨⟨(R u96 Z1247 96),Z5203,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2157,(R Z6292 u75 75),Z2157,Z2157⟩,⟨(R u113 Z2939 113),(R Z7578 u83 83),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4239,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R Z1518 u85 85),Z5400,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u48 Z2349 48),Z6650,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3157⟩,⟨⟨(R Z697 u10 10),Z4854,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1655 96),Z5658,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2484 112),Z7036,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3393⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z5100,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R Z1999 u35 35),Z5862,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R u118 Z2779 118),(R Z7381 u75 75),(R u118 Z2779 118),(R u118 Z2779 118)⟩,Z3615⟩,⟨⟨(R Z1330 u10 10),Z5253,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u74 Z2182 74),Z6344,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2994,Z7690,Z2994,Z2994⟩,Z3825⟩⟩,⟨⟨⟨(R u68 Z392 68),Z4519,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u96 Z1558 96),Z5459,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2388 112),(R Z6917 u75 75),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3234⟩,⟨⟨Z766,Z4930,Z766,Z766⟩,⟨(R (R Z1760 u66 66) u97 97),Z5701,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z7118 u71 71),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3445⟩,⟨⟨Z1148,Z5139,Z1148,Z1148⟩,⟨(R u48 Z2039 48),Z6044,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2819,Z7441,Z2819,Z2819⟩,Z3661⟩,⟨⟨Z1375,Z5286,Z1375,Z1375⟩,⟨(R u48 Z2243 48),(R (R (R Z6416 u35 35) u83 83) u99 99),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3030,Z7731,Z3030,Z3030⟩,Z3859⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25278 ok25278)
