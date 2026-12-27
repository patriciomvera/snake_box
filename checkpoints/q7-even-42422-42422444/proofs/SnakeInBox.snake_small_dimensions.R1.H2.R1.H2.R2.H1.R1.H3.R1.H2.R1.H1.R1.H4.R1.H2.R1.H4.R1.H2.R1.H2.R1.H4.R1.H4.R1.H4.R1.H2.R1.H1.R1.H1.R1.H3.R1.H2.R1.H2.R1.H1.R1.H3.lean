import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s20168 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 9298276008120105762874) (lf 1138821) (lf 1138821)) (node (lf 31339638579237) (lf 909805195020582920) (lf 31339638579237) (lf 31339638579237)) (node (lf 1108007568621101254) (lf 1125981278890770452) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3547567)) (node (node (lf 113811198828687) (lf 725157614727577612) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094074909) (lf 7785185288) (lf 4094074909) (lf 4094074909)) (node (lf 8523604059) (lf 108858631045142) (lf 8523604059) (lf 8523604059)) (lf 7379400274593406222360)) (node (node (lf 118759605141657) (lf 10805477398) (lf 118759605141657) (lf 118759605141657)) (node (lf 13826064583) (lf 8781559983183671934988) (lf 13826064583) (lf 13826064583)) (node (lf 139654084812974) (lf 108856349179940) (lf 139654084812974) (lf 139654084812974)) (lf 8043681221830785957916)) (node (node (lf 12282355881) (lf 141304022384690) (lf 12282355881) (lf 12282355881)) (node (lf 8781650092016033906830) (lf 945833992576712718) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980598973) (lf 1126008766681628740) (lf 16980598973) (lf 16980598973)) (lf 9298140890235679752232))) (node (node (node (lf 40133852274697) (lf 9372062994310682837068) (lf 40133852274697) (lf 40133852274697)) (node (lf 65425170161687) (lf 84664140349448) (lf 65425170161687) (lf 65425170161687)) (node (lf 14564270233) (lf 84666958954518) (lf 14564270233) (lf 14564270233)) (lf 3482023)) (node (node (lf 936845490254913676) (lf 725160913396727822) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 4228341791) (lf 7453124193896525578252) (lf 4228341791) (lf 4228341791)) (node (lf 761945) (lf 765696601867190298) (lf 761945) (lf 761945)) (lf 7896017195049270280216)) (node (node (lf 8043618172539944263818) (lf 909815645750247450) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1663051) (lf 9224038647673139658766) (lf 1663051) (lf 1663051)) (node (lf 65978550091828) (lf 111058459639844) (lf 65978550091828) (lf 65978550091828)) (lf 7527046288075924013086)) (node (node (lf 95669055742090) (lf 1157536168196784198) (lf 95669055742090) (lf 95669055742090)) (node (lf 14027399313) (lf 9076689875064563744782) (lf 14027399313) (lf 14027399313)) (lf 9445881521099733975230) (lf 9371765743541136310324))) (node (node (node (lf 42333143965709) (lf 9372063002007264231514) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416524441) (lf 909811792090447880) (lf 12416524441) (lf 12416524441)) (node (lf 138003676356819) (lf 130849265975318) (lf 138003676356819) (lf 138003676356819)) (lf 3539327)) (node (node (lf 117108525670547) (lf 1157560353694859278) (lf 117108525670547) (lf 117108525670547)) (node (lf 516153) (lf 76972793446412) (lf 516153) (lf 516153)) (node (lf 1777825) (lf 891797393312727066) (lf 1777825) (lf 1777825)) (lf 7379409283991684235292)) (node (node (lf 121506572181645) (lf 141301337702436) (lf 121506572181645) (lf 121506572181645)) (node (lf 12249052440094493458444) (lf 693632411296284686) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 139654621749430) (lf 1107978974740906026) (lf 139654621749430) (lf 139654621749430)) (lf 7600896314765679738910)) (node (node (lf 11879702699) (lf 141300801110090) (lf 11879702699) (lf 11879702699)) (node (lf 119861130453138) (lf 693635708220522516) (lf 119861130453138) (lf 119861130453138)) (lf 3547567) (lf 8043735278220454035508))) (node (node (node (lf 7526974222789667537028) (lf 10804822024) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 67623924883483) (lf 93465468026888) (lf 67623924883483) (lf 67623924883483)) (node (lf 6241820749) (lf 111055640870934) (lf 6241820749) (lf 6241820749)) (lf 7527109330774125920272)) (node (node (lf 2080579607) (lf 141297177231380) (lf 2080579607) (lf 2080579607)) (node (lf 2105529) (lf 1107962482066227212) (lf 2105529) (lf 2105529)) (node (lf 2072781) (lf 1107970178648178714) (lf 2072781) (lf 2072781)) (lf 8043564128240474112028)) (node (node (lf 999887088878043278) (lf 141298653528106) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 100948774286038799349235726) (lf 78072305188878) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69277555056698) (lf 111055641018418) (lf 69277555056698) (lf 69277555056698)) (lf 9372062969021915398174)) (node (node (lf 3288670225) (lf 141304022384756) (lf 3288670225) (lf 3288670225)) (node (lf 120960574963860) (lf 81367216193556) (lf 120960574963860) (lf 120960574963860)) (lf 3522845) (lf 9150512902146787754038)))) (node (node (node (node (lf 10000375941) (lf 9371873840927309676616) (lf 10000375941) (lf 10000375941)) (node (lf 64324987412501) (lf 78073110315016) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120901717) (lf 8781541973183208931348) (lf 8120901717) (lf 8120901717)) (lf 3457359)) (node (node (lf 927837191354318991) (lf 725164211797442572) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8389107741) (lf 945866977925742600) (lf 8389107741) (lf 8389107741)) (node (lf 8523603999) (lf 945866977925742614) (lf 8523603999) (lf 8523603999)) (lf 6862900447727854010392)) (node (node (lf 50029859676187) (lf 141304022384662) (lf 50029859676187) (lf 50029859676187)) (node (lf 57729259987013) (lf 945832895347048460) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856913457) (lf 115454224400420) (lf 62129856913457) (lf 62129856913457)) (lf 8043744272225569259548)) (node (node (lf 1491118) (lf 115454224400417) (lf 1491118) (lf 1491118)) (node (lf 5436465169) (lf 1107963581577969678) (lf 5436465169) (lf 5436465169)) (node (lf 69827243663455) (lf 909835984165224518) (lf 69827243663455) (lf 69827243663455)) (lf 9298275998224501112872))) (node (node (node (lf 9597722763) (lf 9298140911126400680014) (lf 9597722763) (lf 9597722763)) (node (lf 1515577) (lf 4563582984) (lf 1515577) (lf 1515577)) (node (lf 67626072694859) (lf 84669374873622) (lf 67626072694859) (lf 67626072694859)) (lf 3408249)) (node (node (lf 115459056894099) (lf 88520215789582) (lf 115459056894099) (lf 115459056894099)) (node (lf 8523341855) (lf 9224011624975863758860) (lf 8523341855) (lf 8523341855)) (node (lf 106390194915959185433296928) (lf 909811792090529818) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 8043618169236979400728)) (node (node (lf 15944730714125) (lf 1071945232335880218) (lf 15944730714125) (lf 15944730714125)) (node (lf 6040436811) (lf 78068681195534) (lf 6040436811) (lf 6040436811)) (node (lf 69827109511223) (lf 1126015363751493668) (lf 69827109511223) (lf 69827109511223)) (lf 6715425577628246376478)) (node (node (lf 26941055131685) (lf 141300532576326) (lf 26941055131685) (lf 26941055131685)) (node (lf 49483795300435) (lf 8781559984283183562766) (lf 49483795300435) (lf 49483795300435)) (lf 1056895) (lf 7896044232040197341236))) (node (node (node (lf 95117487743115) (lf 9372081032898448162936) (lf 95117487743115) (lf 95117487743115)) (node (lf 1531963) (lf 93461307228168) (lf 1531963) (lf 1531963)) (node (lf 138003407855819) (lf 93461844148246) (lf 138003407855819) (lf 138003407855819)) (lf 7526956208386795044880)) (node (node (lf 99516071190661) (lf 725164212334313492) (lf 99516071190661) (lf 99516071190661)) (node (lf 466993) (lf 1125976880844029964) (lf 466993) (lf 466993)) (node (lf 66528037642313) (lf 1125984577425653786) (lf 66528037642313) (lf 66528037642313)) (lf 8043492070646436053020)) (node (node (lf 8117414157133615939724) (lf 17247928356) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 121509793849485) (lf 7748326143371455447054) (lf 121509793849485) (lf 121509793849485)) (node (lf 66528440393833) (lf 9076689890457726533674) (lf 66528440393833) (lf 66528440393833)) (lf 9150422816960100646942)) (node (node (lf 11745452175) (lf 115456506216481) (lf 11745452175) (lf 11745452175)) (node (lf 64327135158341) (lf 81368424038420) (lf 64327135158341) (lf 64327135158341)) (lf 3457297) (lf 9371900851529957670964))) (node (node (node (lf 7527046286980976582788) (lf 17247535112) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 138001260044443) (lf 1125993373518610440) (lf 138001260044443) (lf 138001260044443)) (node (lf 6241755165) (lf 7785037846) (lf 6241755165) (lf 6241755165)) (lf 7822320286348798918672)) (node (node (lf 5838675991) (lf 10804822038) (lf 5838675991) (lf 5838675991)) (node (lf 9445588753034933305504) (lf 8781415867995595816972) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 138554572898476) (lf 1125984577426194458) (lf 138554572898476) (lf 138554572898476)) (lf 8043591149838238384156)) (node (node (lf 1318945) (lf 1125993376136511530) (lf 1318945) (lf 1318945)) (node (lf 131405532717255) (lf 1125977980355772430) (lf 131405532717255) (lf 131405532717255)) (node (lf 140204578660539) (lf 909835981346619442) (lf 140204578660539) (lf 140204578660539)) (lf 7896017203845363302440)) (node (node (lf 16174686383) (lf 76970377445384) (lf 16174686383) (lf 16174686383)) (node (lf 65426781003847) (lf 945837291111481364) (lf 65426781003847) (lf 65426781003847)) (lf 3506477) (lf 8043681238323460374586)))) (node (node (node (node (lf 581641) (lf 9298239987019668127816) (lf 581641) (lf 581641)) (node (lf 12617973941) (lf 765693303332175880) (lf 12617973941) (lf 12617973941)) (node (lf 14564384981) (lf 909808496374530068) (lf 14564384981) (lf 14564384981)) (lf 3375457)) (node (node (lf 44531361882121) (lf 141296639967244) (lf 44531361882121) (lf 44531361882121)) (node (lf 16980091067) (lf 7785480200) (lf 16980091067) (lf 16980091067)) (node (lf 14967070879) (lf 1126010965704917014) (lf 14967070879) (lf 14967070879)) (lf 7379454317788934766616)) (node (node (lf 49481915809819) (lf 84665751052314) (lf 49481915809819) (lf 49481915809819)) (node (lf 57730333745221) (lf 666610812592488462) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175194289) (lf 945864778902454308) (lf 16175194289) (lf 16175194289)) (lf 9371927859933582409756)) (node (node (lf 12349472937) (lf 17247830084) (lf 12349472937) (lf 12349472937)) (node (lf 7583965201) (lf 78072305451022) (lf 7583965201) (lf 7583965201)) (node (lf 115457138711704186634616894) (lf 1126008766681907270) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 7527109346167288709164))) (node (node (node (lf 10403045515) (lf 9372026969911710318676) (lf 10403045515) (lf 10403045515)) (node (lf 8120639541) (lf 6979502088) (lf 8120639541) (lf 8120639541)) (node (lf 104576584825608357357961242) (lf 1125984577425457174) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3391869)) (node (node (lf 46732801155093) (lf 141296774184974) (lf 46732801155093) (lf 46732801155093)) (node (lf 17114325179) (lf 693631310174011404) (lf 17114325179) (lf 17114325179)) (node (lf 2105567) (lf 1107970178647621658) (lf 2105567) (lf 2105567)) (lf 9372062965723380514840)) (node (node (lf 51129237069837) (lf 1125984577425514522) (lf 51129237069837) (lf 51129237069837)) (node (lf 113263389532298) (lf 945833992576483342) (lf 113263389532298) (lf 113263389532298)) (node (lf 69277286588470) (lf 909820588183666730) (lf 69277286588470) (lf 69277286588470)) (lf 7822230222052832739358)) (node (node (lf 12684992683) (lf 1157560357452955718) (lf 12684992683) (lf 12684992683)) (node (lf 120410953392339) (lf 945833994053369870) (lf 120410953392339) (lf 120410953392339)) (lf 2105599) (lf 7896107282434980642868))) (node (node (node (lf 112711552835723) (lf 141296639508488) (lf 112711552835723) (lf 112711552835723)) (node (lf 67624059232283) (lf 115454224138248) (lf 67624059232283) (lf 67624059232283)) (node (lf 9224371956933029675210) (lf 945849385739436054) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 7379400270195359711248)) (node (node (lf 117110136348821) (lf 88520618704916) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564849) (lf 693631316213841932) (lf 1564849) (lf 1564849)) (node (lf 65978214719560) (lf 84670180524058) (lf 65978214719560) (lf 65978214719560)) (lf 9371657643955939688476)) (node (node (lf 34636696870935) (lf 141298653085738) (lf 34636696870935) (lf 34636696870935)) (node (lf 990906280989769868) (lf 9076491716680959082510) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140754200477912) (lf 909820591002435626) (lf 140754200477912) (lf 140754200477912)) (lf 8043699237328807100446)) (node (node (lf 16040583343) (lf 141303216980072) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400632852) (lf 81370839957524) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3424537) (lf 9371909858729212428340))) (node (node (node (lf 25840603766799) (lf 141300800765960) (lf 25840603766799) (lf 25840603766799)) (node (lf 9224227824150619963546) (lf 115454224252936) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353243) (lf 111055641018390) (lf 16980353243) (lf 16980353243)) (lf 8043708236831480463376)) (node (node (lf 47832447049751) (lf 10805084182) (lf 47832447049751) (lf 47832447049751)) (node (lf 5637734469) (lf 76972793823244) (lf 5637734469) (lf 5637734469)) (node (lf 69276749652014) (lf 891806189405683748) (lf 69276749652014) (lf 69276749652014)) (lf 7527109337371195686940)) (node (node (lf 270353) (lf 108862456250418) (lf 270353) (lf 270353)) (node (lf 122609439662223) (lf 7748398200965493506062) (lf 122609439662223) (lf 122609439662223)) (node (lf 138555311210682) (lf 108859436351538) (lf 138555311210682) (lf 138555311210682)) (lf 8855274917277769089064)) (node (node (lf 16174686377) (lf 666610811518697480) (lf 16174686377) (lf 16174686377)) (node (lf 119311441748167) (lf 7453250299084138692628) (lf 119311441748167) (lf 119311441748167)) (lf 3391803) (lf 8043708259921224646714)))) (node (node (node (node (lf 1677860873) (lf 9372081006510169096264) (lf 1677860873) (lf 1677860873)) (node (lf 103366442524820) (lf 909808493555515400) (lf 103366442524820) (lf 103366442524820)) (node (lf 14564368585) (lf 1125981278891311124) (lf 14564368585) (lf 14564368585)) (lf 3490145)) (node (node (lf 82209907429036952849072136) (lf 88520082227212) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091037) (lf 1126035154961088520) (lf 16980091037) (lf 16980091037)) (node (lf 14966972575) (lf 7785480214) (lf 14966972575) (lf 14966972575)) (lf 6862999526919656341528)) (node (node (lf 120409073868947) (lf 88521021358106) (lf 120409073868947) (lf 120409073868947)) (node (lf 13960290502) (lf 7748299121773691174926) (lf 13960290502) (lf 13960290502)) (node (lf 66528305913909) (lf 1107994367903711268) (lf 66528305913909) (lf 66528305913909)) (lf 6862945487022662680606)) (node (node (lf 3892690987) (lf 17247928388) (lf 3892690987) (lf 3892690987)) (node (lf 14027448465) (lf 7453376396575170412558) (lf 14027448465) (lf 14027448465)) (node (lf 140204578824383) (lf 1126030756914561134) (lf 140204578824383) (lf 140204578824383)) (lf 9372026949020989390894))) (node (node (node (lf 13624369291) (lf 9372081014206750490710) (lf 13624369291) (lf 13624369291)) (node (lf 12416639129) (lf 84664811470856) (lf 12416639129) (lf 12416639129)) (node (lf 121510733439131) (lf 108856349065238) (lf 121510733439131) (lf 121510733439131)) (lf 3506557)) (node (node (lf 86321931657363) (lf 88520216346638) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226783) (lf 76970377527308) (lf 12819226783) (lf 12819226783)) (node (lf 2105565) (lf 765696606027989018) (lf 2105565) (lf 2105565)) (lf 6420178592157042720796)) (node (node (lf 86322065875085) (lf 141298653020196) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535388921925) (lf 1107963581577740302) (lf 44535388921925) (lf 44535388921925)) (node (lf 140204444672183) (lf 945849385739649066) (lf 140204444672183) (lf 140204444672183)) (lf 6863008537417445982238)) (node (node (lf 846773498580123788) (lf 1157562556476244038) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 119861130461395) (lf 9076870019049658892302) (lf 119861130461395) (lf 119861130461395)) (lf 3416479) (lf 7822347327737772490804))) (node (node (node (lf 95118293082253) (lf 141297176444936) (lf 95118293082253) (lf 95118293082253)) (node (lf 67624193450011) (lf 93461844148232) (lf 67624193450011) (lf 67624193450011)) (node (lf 6241869909) (lf 1107978974740693014) (lf 6241869909) (lf 6241869909)) (lf 7379409277394614468624)) (node (node (lf 7822230220957885309074) (lf 1157540562887917588) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1548465) (lf 891789696731217932) (lf 1548465) (lf 1548465)) (node (lf 1974445) (lf 9224263834251578359834) (lf 1974445) (lf 1974445)) (lf 6862963500321660567580)) (node (node (lf 52231030431771) (lf 891806195512819754) (lf 52231030431771) (lf 52231030431771)) (node (lf 61029271330891) (lf 78069889269774) (lf 61029271330891) (lf 61029271330891)) (node (lf 69827377979483) (lf 1071950177185366058) (lf 69827377979483) (lf 69827377979483)) (lf 9150566932148176764958)) (node (node (lf 7583703087) (lf 141303217029230) (lf 7583703087) (lf 7583703087)) (node (lf 120960776315090) (lf 693635708891643924) (lf 120960776315090) (lf 120960776315090)) (lf 3391773) (lf 9372080995515052818484))) (node (node (node (lf 351306061715734543) (lf 10805477384) (lf 351306061715734543) (lf 351306061715734543)) (node (lf 4094124085) (lf 135247849472008) (lf 4094124085) (lf 4094124085)) (node (lf 14832803997) (lf 7785185302) (lf 14832803997) (lf 14832803997)) (lf 5829873772398985314328)) (node (node (lf 84628054252200188107210760) (lf 111061479538710) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 5839069255) (lf 8781541968785162420236) (lf 5839069255) (lf 5839069255)) (node (lf 140203907735727) (lf 93466273333284) (lf 140203907735727) (lf 140203907735727)) (lf 8855274910680699322396)) (node (node (lf 1319057) (lf 141301337702450) (lf 1319057) (lf 1319057)) (node (lf 8191291231262545068174) (lf 9076563774274997141518) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 114852675792889672658288700) (lf 111058459639858) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 9150485872852442087464)) (node (node (lf 3624304691) (lf 765690004797243400) (lf 3624304691) (lf 3624304691)) (node (lf 135804116164807) (lf 9224137730163476873236) (lf 135804116164807) (lf 135804116164807)) (lf 3408193) (lf 9298140900131284402234))))) (node (node (node (node (node (lf 1204357) (lf 9372062984415078187066) (lf 1204357) (lf 1204357)) (node (lf 33538661834789) (lf 945833992576417800) (lf 33538661834789) (lf 33538661834789)) (node (lf 1777753) (lf 909808493555908628) (lf 1777753) (lf 1777753)) (lf 3457357)) (node (node (lf 783713206245908618) (lf 725160913262510092) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8389107765) (lf 945864778902454280) (lf 8389107765) (lf 8389107765)) (node (lf 6376087583) (lf 1071965570347876374) (lf 6376087583) (lf 6376087583)) (lf 7526974227183351070744)) (node (node (lf 972878685320454292) (lf 17247928342) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 14362935495) (lf 909804098328018956) (lf 14362935495) (lf 14362935495)) (node (lf 131957436039342) (lf 111055640870948) (lf 131957436039342) (lf 131957436039342)) (lf 8043699236229295472668)) (node (node (lf 12215238824) (lf 108862456250436) (lf 12215238824) (lf 12215238824)) (node (lf 1712209) (lf 78072305303566) (lf 1712209) (lf 1712209)) (node (lf 1153060609606779068) (lf 137447141703748) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 9371927866530652176424))) (node (node (node (lf 40134926016521) (lf 9372081008709192351820) (lf 40134926016521) (lf 40134926016521)) (node (lf 16577405111) (lf 2416099336) (lf 16577405111) (lf 16577405111)) (node (lf 16711884953) (lf 891797393312530454) (lf 16711884953) (lf 16711884953)) (lf 3506545)) (node (node (lf 10403094675) (lf 88520215674894) (lf 10403094675) (lf 10403094675)) (node (lf 8523341883) (lf 7748272099076415275020) (lf 8523341883) (lf 8523341883)) (node (lf 761937) (lf 84665751076890) (lf 761937) (lf 761937)) (lf 9150395792063801491480)) (node (node (lf 8043618171440365453450) (lf 945844442769276954) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 50033081294923) (lf 693632409685639182) (lf 50033081294923) (lf 50033081294923)) (node (lf 68177573347380) (lf 1107996566926999588) (lf 68177573347380) (lf 68177573347380)) (lf 8043555122140730982430)) (node (node (lf 102266125508746) (lf 945864784204152902) (lf 102266125508746) (lf 102266125508746)) (node (lf 16174948497) (lf 9224263827654508593166) (lf 16174948497) (lf 16174948497)) (lf 9445881521099197104318) (lf 7379535397975390371892))) (node (node (node (lf 42334217707533) (lf 9298276037806919712880) (lf 42334217707533) (lf 42334217707533)) (node (lf 16711622825) (lf 945840589646282760) (lf 16711622825) (lf 16711622825)) (node (lf 122610245066907) (lf 7784923158) (lf 122610245066907) (lf 122610245066907)) (lf 5756068777307456864272)) (node (node (lf 117110136283283) (lf 1125988427059118094) (lf 117110136283283) (lf 117110136283283)) (node (lf 516145) (lf 1071933684510277644) (lf 516145) (lf 516145)) (node (lf 2105553) (lf 84669375070234) (lf 2105553) (lf 2105553)) (lf 7526983236581629083676)) (node (node (lf 6936696433977169445004) (lf 10805379108) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14027432139) (lf 693632412504244238) (lf 14027432139) (lf 14027432139)) (node (lf 136356019486902) (lf 7453376411968333201450) (lf 136356019486902) (lf 136356019486902)) (lf 7822257243650597011486)) (node (node (lf 11879702671) (lf 1157560357721391178) (lf 11879702671) (lf 11879702671)) (node (lf 1744981) (lf 81366276554772) (lf 1744981) (lf 1744981)) (lf 3383707) (lf 8855392017465150701620))) (node (node (node (lf 7527046280383705464964) (lf 93469293232136) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 94905178124558541550665754) (lf 1071950177184858120) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369941) (lf 115454224252950) (lf 8389369941) (lf 8389369941)) (lf 8043618164838932889616)) (node (node (lf 30238650343447) (lf 1125988427461771284) (lf 30238650343447) (lf 30238650343447)) (node (lf 1450145) (lf 765688905822715916) (lf 1450145) (lf 1450145)) (node (lf 2072749) (lf 1125984577426096154) (lf 2072749) (lf 2072749)) (lf 6862999529118679597084)) (node (node (lf 999903581619609754) (lf 93469293838378) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 114912858300615) (lf 1071934784022020110) (lf 114912858300615) (lf 114912858300615)) (node (lf 69277487677498) (lf 6979878962) (lf 69277487677498) (lf 69277487677498)) (lf 9372080983420424912926)) (node (node (lf 7583703057) (lf 1157562559697469558) (lf 7583703057) (lf 7583703057)) (node (lf 120960776315028) (lf 81368424153108) (lf 120960776315028) (lf 120960776315028)) (lf 3359007) (lf 9372026953419035902006)))) (node (node (node (node (lf 9933258885) (lf 9150539933640156676168) (lf 9933258885) (lf 9933258885)) (node (lf 64324987297813) (lf 1125977980355592200) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973385241) (lf 891794097865015316) (lf 5973385241) (lf 5973385241)) (lf 3424597)) (node (node (lf 927837191354310794) (lf 765700456734605324) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12685107381) (lf 111058459639816) (lf 12685107381) (lf 12685107381)) (node (lf 14967070935) (lf 111057654333462) (lf 14967070935) (lf 14967070935)) (lf 7379409281792660979736)) (node (node (lf 50031738724379) (lf 88521021095962) (lf 50031738724379) (lf 50031738724379)) (node (lf 40136939708425) (lf 1125976880844800012) (lf 40136939708425) (lf 40136939708425)) (node (lf 13577380161132323012656) (lf 7785185316) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 8855419025868775440412)) (node (node (lf 1384489) (lf 115459526115396) (lf 1384489) (lf 1384489)) (node (lf 5436448785) (lf 891790796243107854) (lf 5436448785) (lf 5436448785)) (node (lf 69827243663423) (lf 9076707920249398837318) (lf 69827243663423) (lf 69827243663423)) (lf 9372062974519473537064))) (node (node (node (lf 10403029131) (lf 9371927887421373104206) (lf 10403029131) (lf 10403029131)) (node (lf 3825655861) (lf 108856348950536) (lf 3825655861) (lf 3825655861)) (node (lf 50033349713947) (lf 1071941381091704854) (lf 50033349713947) (lf 50033349713947)) (lf 3449251)) (node (node (lf 1220629) (lf 765700456868823054) (lf 1220629) (lf 1220629)) (node (lf 12819325111) (lf 666609712141336588) (lf 12819325111) (lf 12819325111)) (node (lf 1827037) (lf 84669374955546) (lf 1827037) (lf 1827037)) (lf 7822320290746845429784)) (node (node (lf 33537051025429) (lf 88521021751322) (lf 33537051025429) (lf 33537051025429)) (node (lf 120410416455883) (lf 78069889155086) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528440148023) (lf 1126030756914511908) (lf 66528440148023) (lf 66528440148023)) (lf 6862999530218191224862)) (node (node (lf 33538124898341) (lf 1157555959406379078) (lf 33538124898341) (lf 33538124898341)) (node (lf 5772050515) (lf 909805197839646734) (lf 5772050515) (lf 5772050515)) (lf 1056893) (lf 8043618184630142189620))) (node (node (node (lf 112709673787531) (lf 88520082333708) (lf 112709673787531) (lf 112709673787531)) (node (lf 33539064487979) (lf 3355738120) (lf 33539064487979) (lf 33539064487979)) (node (lf 120410684874907) (lf 93463052107798) (lf 120410684874907) (lf 120410684874907)) (lf 9371630615761105649680)) (node (node (lf 117108257235077) (lf 765700457271476244) (lf 117108257235077) (lf 117108257235077)) (node (lf 96718788214909369626001440) (lf 693631310845132812) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 66528037642281) (lf 891797393312874522) (lf 66528037642281) (lf 66528037642281)) (lf 8855148809891132719132)) (node (node (lf 8117414157133615890572) (lf 141303753916452) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13758980237) (lf 693632414920163342) (lf 13758980237) (lf 13758980237)) (node (lf 66528440393817) (lf 9224263843047671382058) (lf 66528440393817) (lf 66528440393817)) (lf 9297996769550045495326)) (node (node (lf 16040452267) (lf 141301337981010) (lf 16040452267) (lf 16040452267)) (node (lf 46734814781461) (lf 891794094777614356) (lf 46734814781461) (lf 46734814781461)) (lf 3490065) (lf 8043744285419708792884))) (node (node (node (lf 1171471) (lf 108862456250376) (lf 1171471) (lf 1171471)) (node (lf 855787295844155546) (lf 4563812360) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 8389369885) (lf 135247849472022) (lf 8389369885) (lf 8389369885)) (lf 7896107262643771342864)) (node (node (lf 47832447000599) (lf 93461307203606) (lf 47832447000599) (lf 47832447000599)) (node (lf 46734412161093) (lf 9224137725765430362124) (lf 46734412161093) (lf 46734412161093)) (node (lf 1957999) (lf 9224480007033692536858) (lf 1957999) (lf 1957999)) (lf 6863008536317934354460)) (node (node (lf 270367) (lf 1157562554597195818) (lf 270367) (lf 270367)) (node (lf 113813078204559) (lf 765690005334343694) (lf 113813078204559) (lf 113813078204559)) (node (lf 139654890217690) (lf 945864778902454322) (lf 139654890217690) (lf 139654890217690)) (lf 9150395800859894513704)) (node (node (lf 11879686313) (lf 891789696731021320) (lf 11879686313) (lf 11879686313)) (node (lf 47834326425623) (lf 81371645378580) (lf 47834326425623) (lf 47834326425623)) (lf 3522861) (lf 8855337977568157040698)))) (node (node (node (node (lf 188431) (lf 9372026963314640552008) (lf 188431) (lf 188431)) (node (lf 103366442524820) (lf 81367216062472) (lf 103366442524820) (lf 103366442524820)) (node (lf 14564384969) (lf 945837293393559572) (lf 14564384969) (lf 14564384969)) (lf 3408225)) (node (node (lf 44533509398537) (lf 1157533965281181708) (lf 44533509398537) (lf 44533509398537)) (node (lf 12685058221) (lf 130849669234696) (lf 12685058221) (lf 12685058221)) (node (lf 14967038159) (lf 115455700910102) (lf 14967038159) (lf 14967038159)) (lf 7527046284777389129752)) (node (node (lf 120407060603027) (lf 88521021210650) (lf 120407060603027) (lf 120407060603027)) (node (lf 57729259970569) (lf 666610813532012558) (lf 57729259970569) (lf 57729259970569)) (node (lf 1153054011731607728) (lf 108858631045156) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 9372026939125384740892)) (node (node (lf 1400875) (lf 141303216980036) (lf 1400875) (lf 1400875)) (node (lf 14027448525) (lf 78073110757390) (lf 14027448525) (lf 14027448525)) (node (lf 115457138711704186097745982) (lf 9224444002425929318470) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 8043618180232095678508))) (node (node (node (lf 11476787339) (lf 9372081013107238862932) (lf 11476787339) (lf 11476787339)) (node (lf 8120639513) (lf 130849265860616) (lf 8120639513) (lf 8120639513)) (node (lf 104576584816600607743361050) (lf 93461307228182) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3416479)) (node (node (lf 46732801187861) (lf 1157533965415399438) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819292335) (lf 76968230043660) (lf 12819292335) (lf 12819292335)) (node (lf 1826977) (lf 1125984577425539098) (lf 1826977) (lf 1826977)) (lf 9372080980121890029592)) (node (node (lf 85837127663781805736280084) (lf 1125988427864424474) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 119860459298954) (lf 78072305074190) (lf 119860459298954) (lf 119860459298954)) (node (lf 65978684325942) (lf 93465468092458) (lf 65978684325942) (lf 65978684325942)) (lf 7896017198347805163550)) (node (node (lf 11611234445) (lf 1126008766681628705) (lf 11611234445) (lf 11611234445)) (node (lf 118211795902611) (lf 945833994858676238) (lf 118211795902611) (lf 118211795902611)) (lf 2105597) (lf 9150485879449511854132))) (node (node (node (lf 86321394720901) (lf 78067540279304) (lf 86321394720901) (lf 86321394720901)) (node (lf 34638576115755) (lf 130849265975304) (lf 34638576115755) (lf 34638576115755)) (node (lf 8191345281055680184474) (lf 93465468026902) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 8043483056850111528976)) (node (node (lf 117110136283269) (lf 1157533965818052628) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564833) (lf 9224065668171392303116) (lf 1564833) (lf 1564833)) (node (lf 65977744687144) (lf 1107970178647883802) (lf 65977744687144) (lf 65977744687144)) (lf 6641584557038233780252)) (node (node (lf 52228882915351) (lf 93469293445162) (lf 52228882915351) (lf 52228882915351)) (node (lf 1695823) (lf 9224065669270903930894) (lf 1695823) (lf 1695823)) (node (lf 1153058410315055288) (lf 9076707904856236048426) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 8043708244528061857822)) (node (node (lf 16040452239) (lf 10805477480) (lf 16040452239) (lf 16040452239)) (node (lf 102762974726248130400518164) (lf 1071938082556788756) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3490073) (lf 9150666023434607001652))) (node (node (node (lf 43432789811215) (lf 141301337702408) (lf 43432789811215) (lf 43432789811215)) (node (lf 1126003273486385306) (lf 6979731464) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 14832853149) (lf 115454224400406) (lf 14832853149) (lf 14832853149)) (lf 9372026932528314974224)) (node (node (lf 5838921751) (lf 17247535126) (lf 5838921751) (lf 5838921751)) (node (lf 5637767237) (lf 76973599129612) (lf 5637767237) (lf 5637767237)) (node (lf 61580100878382) (lf 909820588183601188) (lf 61580100878382) (lf 61580100878382)) (lf 7600896313666168111132)) (node (node (lf 1319071) (lf 141300532297778) (lf 1319071) (lf 1319071)) (node (lf 131405532684431) (lf 765690008958222350) (lf 131405532684431) (lf 131405532684431)) (node (lf 139654822838458) (lf 1107994367903711282) (lf 139654822838458) (lf 139654822838458)) (lf 9150422822457658785832)) (node (node (lf 16174686353) (lf 78066802081800) (lf 16174686353) (lf 16174686353)) (node (lf 135804250415315) (lf 7748398204264028389396) (lf 135804250415315) (lf 135804250415315)) (lf 3506491) (lf 8043735281518988918842)))) (node (node (node (node (lf 2751602697) (lf 8043708269816829296716) (lf 2751602697) (lf 2751602697)) (node (lf 1499191) (lf 945837291111350280) (lf 1499191) (lf 1499191)) (node (lf 16711885013) (lf 84664811470870) (lf 16711885013) (lf 16711885013)) (lf 3514795)) (node (node (lf 82209907429036952849055752) (lf 141296640360460) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9298010295745849426076) (lf 639588115316588556) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 17114587295) (lf 1108016358136594454) (lf 17114587295) (lf 17114587295)) (lf 7379508360984463310872)) (node (node (lf 6862900449933387776138) (lf 141297579491354) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14497161414) (lf 666610817155891214) (lf 14497161414) (lf 14497161414)) (node (lf 68727329169461) (lf 1126008766681628708) (lf 68727329169461) (lf 68727329169461)) (lf 7379454321087469649950)) (node (node (lf 102816082665643) (lf 141303753916484) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027432137) (lf 7748524301755060109326) (lf 14027432137) (lf 14027432137)) (lf 140204310388959) (lf 9372080992216517935150))) (node (node (node (lf 13624500363) (lf 9298239996915272777818) (lf 13624500363) (lf 13624500363)) (node (lf 16711622839) (lf 84665750994952) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139083) (lf 111055640756246) (lf 138003542139083) (lf 138003542139083)) (lf 3539325)) (node (node (lf 99516071190675) (lf 1157555955648282638) (lf 99516071190675) (lf 99516071190675)) (node (lf 17114325167) (lf 891789696731103244) (lf 17114325167) (lf 17114325167)) (node (lf 1810593) (lf 765696606833295386) (lf 1810593) (lf 1810593)) (lf 6641539521041959993372)) (node (node (lf 103914386186381) (lf 10805084196) (lf 103914386186381) (lf 103914386186381)) (node (lf 51132458688581) (lf 1125977980355657742) (lf 51132458688581) (lf 51132458688581)) (node (lf 136905775308983) (lf 93465468239914) (lf 136905775308983) (lf 136905775308983)) (lf 7379517371482252951582)) (node (node (lf 1433647) (lf 1157540566511796298) (lf 1433647) (lf 1433647)) (node (lf 981902380739747986) (lf 9224443971639603740686) (lf 981902380739747986) (lf 981902380739747986)) (lf 3449251) (lf 7896134304032744914996))) (node (node (node (lf 95118293049477) (lf 10804707336) (lf 95118293049477) (lf 95118293049477)) (node (lf 32439015923739) (lf 93463052107784) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241869901) (lf 1125993373518610454) (lf 6241869901) (lf 6241869901)) (lf 7526983229984559317008)) (node (node (lf 7822230218758660702340) (lf 88520618999828) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548449) (lf 945832893064970252) (lf 1548449) (lf 1548449)) (node (lf 16980517069) (lf 909811794909413402) (lf 16980517069) (lf 16980517069)) (lf 8043555121041219354652)) (node (node (lf 86441664369572614550798350) (lf 1157533967294447658) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 52232104534031) (lf 891790796242845710) (lf 52232104534031) (lf 52232104534031)) (node (lf 69827377979451) (lf 1071950177588068394) (lf 69827377979451) (lf 69827377979451)) (lf 9298140884738121613342)) (node (node (lf 3288703017) (lf 1157560360137310318) (lf 3288703017) (lf 3288703017)) (node (lf 990910679573217428) (lf 693635709831168020) (lf 990910679573217428) (lf 990910679573217428)) (lf 3440925) (lf 8043618185729653817398))) (node (node (node (lf 96217938927759) (lf 17247928328) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094124077) (lf 137447141163016) (lf 4094124077) (lf 4094124077)) (node (lf 16980353181) (lf 137447141310486) (lf 16980353181) (lf 16980353181)) (lf 6346382606463792283672)) (node (node (lf 84628054252200188107194376) (lf 141301337702422) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 5839118407) (lf 891789699818504204) (lf 5839118407) (lf 5839118407)) (node (lf 132507191861423) (lf 1107978974740693028) (lf 132507191861423) (lf 132507191861423)) (lf 9150422815860589019164)) (node (node (lf 2953117733) (lf 141303216980018) (lf 2953117733) (lf 2953117733)) (node (lf 8781587041621250719886) (lf 9224137726864941989902) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 14020102025499227422780) (lf 115456506216498) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 9298059825442386935848)) (node (node (lf 3892740147) (lf 78068681129992) (lf 3892740147) (lf 3892740147)) (node (lf 9076798002144061571270) (lf 81368424267796) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3473729) (lf 9371927876426256826426))))) (node (node (node (node (node (lf 1204363) (lf 9372080998813587701818) (lf 1204363) (lf 1204363)) (node (lf 29140480991253) (lf 78072305008648) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973401685) (lf 81371645640724) (lf 5973401685) (lf 5973401685)) (lf 3490125)) (node (node (lf 927828394321764490) (lf 1157506477490077708) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4094009373) (lf 108859436351496) (lf 4094009373) (lf 4094009373)) (node (lf 8523604055) (lf 108859436351510) (lf 8523604055) (lf 8523604055)) (lf 8043483061248158040088)) (node (node (lf 1269787) (lf 141303753916438) (lf 1269787) (lf 1269787)) (node (lf 14362984647) (lf 9076707888363561631756) (lf 14362984647) (lf 14362984647)) (node (lf 139654017433774) (lf 108856349327396) (lf 139654017433774) (lf 139654017433774)) (lf 8043708243428550230044)) (node (node (lf 1425576) (lf 141300532297796) (lf 1425576) (lf 1425576)) (node (lf 5436465229) (lf 1071934784022134798) (lf 5436465229) (lf 5436465229)) (node (lf 2089087) (lf 1126035154961088580) (lf 2089087) (lf 2089087)) (lf 9298239969427482083368))) (node (node (node (lf 40134926082057) (lf 9150548944137946316878) (lf 40134926082057) (lf 40134926082057)) (node (lf 16577454263) (lf 93461307113480) (lf 16577454263) (lf 16577454263)) (node (lf 1794139) (lf 909811792090447894) (lf 1794139) (lf 1794139)) (lf 3539313)) (node (node (lf 14161191059) (lf 141296773808142) (lf 14161191059) (lf 14161191059)) (node (lf 4228309023) (lf 639588120685297676) (lf 4228309023) (lf 4228309023)) (node (lf 1056857) (lf 84666959036442) (lf 1056857) (lf 1056857)) (lf 7379517368183718068248)) (node (node (lf 8043618172539877081226) (lf 1157540563290570778) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5235114059) (lf 78067741671438) (lf 5235114059) (lf 5235114059)) (node (lf 2023543) (lf 1126010965704917028) (lf 2023543) (lf 2023543)) (lf 7379481342685233922078)) (node (node (lf 102266259726474) (lf 1157540566243360838) (lf 102266259726474) (lf 102266259726474)) (node (lf 1728595) (lf 7748542316153569624078) (lf 1728595) (lf 1728595)) (lf 9445881518900173848766) (lf 7600896326860307644468))) (node (node (node (lf 42334217805837) (lf 9372063014101892137072) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711622809) (lf 84670180179976) (lf 16711622809) (lf 16711622809)) (node (lf 138003676356811) (lf 135247849357334) (lf 138003676356811) (lf 138003676356811)) (lf 6346364587667236257808)) (node (node (lf 86321931657349) (lf 1157562552718147598) (lf 86321931657349) (lf 86321931657349)) (node (lf 499769) (lf 76973598752780) (lf 499769) (lf 499769)) (node (lf 1712289) (lf 1071941381091901466) (lf 1712289) (lf 1712289)) (lf 7600770212876601507868)) (node (node (lf 8117288054694580748428) (lf 17247830052) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 114912724082829) (lf 7305604285601620901902) (lf 114912724082829) (lf 114912724082829)) (node (lf 139654554370230) (lf 891806191687614506) (lf 139654554370230) (lf 139654554370230)) (lf 8043618172535514284062)) (node (node (lf 16040468655) (lf 1157562556744679498) (lf 16040468655) (lf 16040468655)) (node (lf 48933972369477) (lf 765693303332192276) (lf 48933972369477) (lf 48933972369477)) (lf 3375377) (lf 9150539922645040398388))) (node (node (node (lf 7527046286980976582794) (lf 141298653020168) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 94905178124558541550600218) (lf 93466273333256) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241820701) (lf 6979731478) (lf 6241820701) (lf 6241820701)) (lf 9297996761853464100880)) (node (node (lf 47830836387863) (lf 1157562553120800788) (lf 47830836387863) (lf 47830836387863)) (node (lf 2105521) (lf 7305676342096147333132) (lf 2105521) (lf 2105521)) (node (lf 1679533) (lf 1071941381495046170) (lf 1679533) (lf 1679533)) (lf 7822230220953321111580)) (node (node (lf 8191210140627843104910) (lf 141298653626410) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 114912858267791) (lf 78073110495246) (lf 114912858267791) (lf 114912858267791)) (node (lf 140204713140411) (lf 7785185330) (lf 140204713140411) (lf 140204713140411)) (lf 7379508369780556333096)) (node (node (lf 11879702697) (lf 76967290437640) (lf 11879702697) (lf 11879702697)) (node (lf 1761367) (lf 891794094777729044) (lf 1761367) (lf 1761367)) (lf 3490079) (lf 9372062982216054931510)))) (node (node (node (node (lf 122889) (lf 9371900862525073948744) (lf 122889) (lf 122889)) (node (lf 93091568025198314593337364) (lf 81365337014280) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973286937) (lf 9076689878363098628116) (lf 5973286937) (lf 5973286937)) (lf 3539285)) (node (node (lf 9346855575561) (lf 88520081686540) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685107373) (lf 1126010965704917000) (lf 12685107373) (lf 12685107373)) (node (lf 14967070927) (lf 1071967769371164694) (lf 14967070927) (lf 14967070927)) (lf 8043492068447412797464)) (node (node (lf 50031738740763) (lf 765700457674129434) (lf 50031738740763) (lf 50031738740763)) (node (lf 57729259986953) (lf 666610811652964366) (lf 57729259986953) (lf 57729259986953)) (node (lf 13577380161131920359472) (lf 135247849619492) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 9150566931048665137180)) (node (node (lf 57727649128485) (lf 141301337702468) (lf 57727649128485) (lf 57727649128485)) (node (lf 7583965257) (lf 909805195021025294) (lf 7583965257) (lf 7583965257)) (node (lf 69826975227999) (lf 9224281872839343685702) (lf 69826975227999) (lf 69826975227999)) (lf 9372080988917983051816))) (node (node (node (lf 11476770955) (lf 9372026966613175435342) (lf 11476770955) (lf 11476770955)) (node (lf 3825655849) (lf 111055640641544) (lf 3825655849) (lf 3825655849)) (node (lf 67626072694811) (lf 84670180179990) (lf 67626072694811) (lf 67626072694811)) (lf 3506553)) (node (node (lf 29139004497941) (lf 88520215904270) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819325103) (lf 666609715228344332) (lf 12819325103) (lf 12819325103)) (node (lf 1827033) (lf 1071941381091786778) (lf 1827033) (lf 1827033)) (lf 9371846792941266337816)) (node (node (lf 51129237069845) (lf 141297579884570) (lf 51129237069845) (lf 51129237069845)) (node (lf 120410282221707) (lf 891790796242731022) (lf 120410282221707) (lf 120410282221707)) (node (lf 69826975031351) (lf 93463052173354) (lf 69826975031351) (lf 69826975031351)) (lf 7379508364282998194206)) (node (node (lf 24741897609229) (lf 108860309143622) (lf 24741897609229) (lf 24741897609229)) (node (lf 6040485971) (lf 9076707889463073259534) (lf 6040485971) (lf 6040485971)) (lf 1056889) (lf 9150422829054728552500))) (node (node (node (lf 95118293049483) (lf 17247928353) (lf 95118293049483) (lf 95118293049483)) (node (lf 33539064487963) (lf 4563697672) (lf 33539064487963) (lf 33539064487963)) (node (lf 138003407855771) (lf 891806189405683734) (lf 138003407855771) (lf 138003407855771)) (lf 5829873768000938803216)) (node (node (lf 117110136316053) (lf 1157518572655034388) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564861) (lf 6272586616372495335436) (lf 1564861) (lf 1564861)) (node (lf 62129453998121) (lf 909811792090791962) (lf 62129453998121) (lf 62129453998121)) (lf 9150296715071022415900)) (node (node (lf 1302559) (lf 141304022384676) (lf 1302559) (lf 1302559)) (node (lf 14027432077) (lf 8781343811501069385742) (lf 14027432077) (lf 14027432077)) (node (lf 113643749955258445950812216) (lf 909820590197129258) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 9371783745845017919518)) (node (node (lf 131403384971407) (lf 1157560358258262098) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135158293) (lf 909808493555531796) (lf 64327135158293) (lf 64327135158293)) (lf 3522833) (lf 9150548929844295155764))) (node (node (node (lf 2080514063) (lf 141300532297736) (lf 2080514063) (lf 2080514063)) (node (lf 1126004373065261226) (lf 108856349179912) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14832853205) (lf 137447141163030) (lf 14832853205) (lf 14832853205)) (lf 8043681215233716191248)) (node (node (lf 3691241495) (lf 93469293232150) (lf 3691241495) (lf 3691241495)) (node (lf 46184589230149) (lf 891789696731332620) (lf 46184589230149) (lf 46184589230149)) (node (lf 69826572574799) (lf 93461844148260) (lf 69826572574799) (lf 69826572574799)) (lf 7379517370382741323804)) (node (node (lf 270365) (lf 10805084210) (lf 270365) (lf 270365)) (node (lf 131405532717199) (lf 7305676343195658960910) (lf 131405532717199) (lf 131405532717199)) (node (lf 139654890217658) (lf 108858631045170) (lf 139654890217658) (lf 139654890217658)) (lf 7379535391378320605224)) (node (node (lf 11879686289) (lf 945832893064773640) (lf 11879686289) (lf 11879686289)) (node (lf 65426781003799) (lf 765693305077186580) (lf 65426781003799) (lf 65426781003799)) (lf 3359023) (lf 9150485882748046737466)))) (node (node (node (node (lf 581647) (lf 9298276015816687157320) (lf 581647) (lf 581647)) (node (lf 12349513876) (lf 81368424022024) (lf 12349513876) (lf 12349513876)) (node (lf 16711885015) (lf 81371645935636) (lf 16711885015) (lf 16711885015)) (lf 3440993)) (node (node (lf 82208726765350394861289480) (lf 909815644810723340) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12685058205) (lf 1108016358136594440) (lf 12685058205) (lf 12685058205)) (node (lf 17114587351) (lf 1071972167417741334) (lf 17114587351) (lf 17114587351)) (lf 7379481339386699038744)) (node (node (lf 120409073885339) (lf 84671052791834) (lf 120409073885339) (lf 120409073885339)) (node (lf 118761216090310) (lf 7305577264003856629774) (lf 118761216090310) (lf 118761216090310)) (node (lf 68727597867093) (lf 1071965570347876388) (lf 68727597867093) (lf 68727597867093)) (lf 9372062967922403770396)) (node (node (lf 3087368235) (lf 7785185313) (lf 3087368235) (lf 3087368235)) (node (lf 14027448521) (lf 1107963581578117134) (lf 14027448521) (lf 14027448521)) (node (lf 140204578889967) (lf 9224480031222948347974) (lf 140204578889967) (lf 140204578889967)) (lf 8043708252224643252268))) (node (node (node (lf 13624270987) (lf 9372026971011221946454) (lf 13624270987) (lf 13624270987)) (node (lf 12416639157) (lf 7784808456) (lf 12416639157) (lf 12416639157)) (node (lf 121510733439179) (lf 3355738134) (lf 121510733439179) (lf 121510733439179)) (lf 3441021)) (node (node (lf 46182978224149) (lf 909815644944941070) (lf 46182978224149) (lf 46182978224149)) (node (lf 12819292319) (lf 765688905285681164) (lf 12819292319) (lf 12819292319)) (node (lf 1810649) (lf 765696602404110362) (lf 1810649) (lf 1810649)) (lf 6198817663272125448220)) (node (node (lf 85837127663781805736280076) (lf 1125984577896005658) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 119860593516682) (lf 1071934784021905422) (lf 119860593516682) (lf 119860593516682)) (node (lf 69277219209270) (lf 891806189405896746) (lf 69277219209270) (lf 69277219209270)) (lf 8043591150937750011934)) (node (node (lf 11879686285) (lf 1126008769299300422) (lf 11879686285) (lf 11879686285)) (node (lf 120410819158163) (lf 1071934784022577166) (lf 120410819158163) (lf 120410819158163)) (lf 2105593) (lf 9371846808334429126708))) (node (node (node (lf 95117487743109) (lf 88520215609352) (lf 95117487743109) (lf 95117487743109)) (node (lf 67624193450035) (lf 7784923144) (lf 67624193450035) (lf 67624193450035)) (node (lf 9224371956933029675162) (lf 1071950177184858134) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 6346391609265000529936)) (node (node (lf 6641530511650192507012) (lf 1157536164841340948) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2105535) (lf 765688905285795852) (lf 2105535) (lf 2105535)) (node (lf 2072817) (lf 891797395594592282) (lf 2072817) (lf 2072817)) (lf 6862945485923151052828)) (node (node (lf 34636696870927) (lf 141298653233194) (lf 34636696870927) (lf 34636696870927)) (node (lf 61028197556295) (lf 765690004797423630) (lf 61028197556295) (lf 61028197556295)) (node (lf 140754200232120) (lf 9224281857446180896810) (lf 140754200232120) (lf 140754200232120)) (lf 8043744273325080887326)) (node (node (lf 8781505959783715651726) (lf 17247928424) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311307530389) (lf 81371645263892) (lf 119311307530389) (lf 119311307530389)) (lf 3522841) (lf 9372026952319524274228))) (node (node (node (lf 5301854223) (lf 10805379080) (lf 5301854223) (lf 5301854223)) (node (lf 1126004372998013082) (lf 130849266089992) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832804045) (lf 6979878934) (lf 14832804045) (lf 14832804045)) (lf 9372062961325334003728)) (node (node (lf 13745439023113) (lf 108862456250390) (lf 13745439023113) (lf 13745439023113)) (node (lf 1630279) (lf 1107962482066489356) (lf 1630279) (lf 1630279)) (node (lf 69276682272814) (lf 945849385739436068) (lf 69276682272814) (lf 69276682272814)) (lf 7822257242551085383708)) (node (node (lf 1319069) (lf 111061479538738) (lf 1319069) (lf 1319069)) (node (lf 131406606491791) (lf 8781415869095107444750) (lf 131406606491791) (lf 131406606491791)) (node (lf 2072701) (lf 1126008766681628722) (lf 2072701) (lf 2072701)) (lf 9297996775047603634216)) (node (node (lf 32439284441139) (lf 693632409685573640) (lf 32439284441139) (lf 32439284441139)) (node (lf 122609976631495) (lf 8781415872393642328084) (lf 122609976631495) (lf 122609976631495)) (lf 3522875) (lf 8855419042361449857082)))) (node (node (node (node (lf 4899151881) (lf 9371900864724097204300) (lf 4899151881) (lf 4899151881)) (node (lf 65424767508531) (lf 81371645247496) (lf 65424767508531) (lf 65424767508531)) (node (lf 14564368537) (lf 765696601867108374) (lf 14564368537) (lf 14564368537)) (lf 3539297)) (node (node (lf 114908697059469) (lf 1157560353560641548) (lf 114908697059469) (lf 114908697059469)) (node (lf 4228341815) (lf 639588116256112652) (lf 4228341815) (lf 4228341815)) (node (lf 778333) (lf 137447141703702) (lf 778333) (lf 778333)) (lf 7600869289869380583448)) (node (node (lf 8043492070650799079562) (lf 891801247240732698) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 118761216090310) (lf 666610817961197582) (lf 118761216090310) (lf 118761216090310)) (node (lf 68177774944340) (lf 945866977925742628) (lf 68177774944340) (lf 68177774944340)) (lf 8043537107742221467678)) (node (node (lf 96218878664843) (lf 137449758998596) (lf 96218878664843) (lf 96218878664843)) (node (lf 14027432081) (lf 891790798524825614) (lf 14027432081) (lf 14027432081)) (lf 140204310388927) (lf 7822239241346715402292))) (node (node (node (lf 1155085) (lf 9372026973210245202010) (lf 1155085) (lf 1155085)) (node (lf 12416622761) (lf 84666958954504) (lf 12416622761) (lf 12416622761)) (node (lf 121510733373595) (lf 115454224138262) (lf 121510733373595) (lf 121510733373595)) (lf 3359103)) (node (node (lf 117108257235091) (lf 88520216444942) (lf 117108257235091) (lf 117108257235091)) (node (lf 17114325151) (lf 909804095509020684) (lf 17114325151) (lf 17114325151)) (node (lf 1777873) (lf 9224137733462011756570) (lf 1777873) (lf 1777873)) (lf 6715326497336932417564)) (node (node (lf 121506572230797) (lf 17247535140) (lf 121506572230797) (lf 121506572230797)) (node (lf 42336231399437) (lf 693632410356760590) (lf 42336231399437) (lf 42336231399437)) (node (lf 140204310192311) (lf 1071950177185071146) (lf 140204310192311) (lf 140204310192311)) (lf 8043600158137004769310)) (node (node (lf 61026049810447) (lf 141300801011786) (lf 61026049810447) (lf 61026049810447)) (node (lf 117661972979858) (lf 1107963581578510350) (lf 117661972979858) (lf 117661972979858)) (lf 3482023) (lf 9150512901047276126260))) (node (node (node (lf 112711552966797) (lf 88521021014024) (lf 112711552966797) (lf 112711552966797)) (node (lf 67623924949035) (lf 891806189405683720) (lf 67623924949035) (lf 67623924949035)) (node (lf 8389369947) (lf 4563812374) (lf 8389369947) (lf 8389369947)) (lf 8043492064049366286352)) (node (node (lf 7822230220957683957892) (lf 81371645354004) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2105533) (lf 76972793561100) (lf 2105533) (lf 2105533)) (node (lf 16980517037) (lf 1071941381092343834) (lf 16980517037) (lf 16980517037)) (lf 9297933718055750565916)) (node (node (lf 86441664369572614550765582) (lf 909820591874850858) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 61028197556239) (lf 909805195020763150) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727731871803) (lf 1125993373519216682) (lf 68727731871803) (lf 68727731871803)) (lf 9371927861033094037534)) (node (node (lf 3288702993) (lf 1157562559160598638) (lf 3288702993) (lf 3288702993)) (node (lf 990910679573217428) (lf 693635714260353044) (lf 990910679573217428) (lf 990910679573217428)) (lf 3473693) (lf 9371846809433940754486))) (node (node (node (lf 113810124972175) (lf 137449758998536) (lf 113810124972175) (lf 113810124972175)) (node (lf 4094124061) (lf 115454224400392) (lf 4094124061) (lf 4094124061)) (node (lf 6376087639) (lf 909835981346619414) (lf 6376087639) (lf 6376087639)) (lf 6641530511643681980440)) (node (node (lf 118757994471572) (lf 17247830038) (lf 118757994471572) (lf 118757994471572)) (node (lf 47284235075655) (lf 9076689873965052117004) (lf 47284235075655) (lf 47284235075655)) (node (lf 140203773255855) (lf 1125993373518610468) (lf 140203773255855) (lf 140203773255855)) (lf 9297996768450533867548)) (node (node (lf 3489988645) (lf 17247928370) (lf 3489988645) (lf 3489988645)) (node (lf 8781650092566125297806) (lf 891790796242960398) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 14020102025498824769596) (lf 7785480242) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 9371846801737359360040)) (node (node (lf 3892756531) (lf 78069889089544) (lf 3892756531) (lf 3892756531)) (node (lf 999917878962176198) (lf 891794094777843732) (lf 999917878962176198) (lf 999917878962176198)) (lf 3506497) (lf 9298239979323086733370))))) (node (node (node (node (node (lf 9799024772) (lf 9371864833728054919240) (lf 9799024772) (lf 9799024772)) (node (lf 64324987412517) (lf 1071934784021839880) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973385289) (lf 7453376399873705295892) (lf 5973385289) (lf 5973385289)) (lf 3539277)) (node (node (lf 927837190414786698) (lf 88520081457164) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8389107757) (lf 1126008766681628680) (lf 8389107757) (lf 8389107757)) (node (lf 6375989279) (lf 1126008766681628694) (lf 6375989279) (lf 6375989279)) (lf 6641539518842936737816)) (node (node (lf 32437673631771) (lf 137449758998550) (lf 32437673631771) (lf 32437673631771)) (node (lf 1646665) (lf 945832894541742092) (lf 1646665) (lf 1646665)) (node (lf 62129856913489) (lf 111055641018404) (lf 62129856913489) (lf 62129856913489)) (lf 8043735265026314502172)) (node (node (lf 1491112) (lf 141300800766020) (lf 1491112) (lf 1491112)) (node (lf 5436465225) (lf 78073110609934) (lf 5436465225) (lf 5436465225)) (node (lf 69827243729007) (lf 909835983359918150) (lf 69827243729007) (lf 69827243729007)) (lf 9372026945722454507560))) (node (node (node (lf 324281165013975049) (lf 9371909873022863589454) (lf 324281165013975049) (lf 324281165013975049)) (node (lf 135252682408119) (lf 3355623432) (lf 135252682408119) (lf 135252682408119)) (node (lf 52232909840411) (lf 945840589646282774) (lf 52232909840411) (lf 52232909840411)) (lf 3375481)) (node (node (lf 14161240211) (lf 725164211931660302) (lf 14161240211) (lf 14161240211)) (node (lf 4228243487) (lf 9076437672385918910476) (lf 4228243487) (lf 4228243487)) (node (lf 1056849) (lf 891797393312612378) (lf 1056849) (lf 1056849)) (lf 7527109335172172431384)) (node (node (lf 1286173) (lf 88521021653018) (lf 1286173) (lf 1286173)) (node (lf 6040420427) (lf 765690004797308942) (lf 6040420427) (lf 6040420427)) (node (lf 69827109511255) (lf 115456506216484) (lf 69827109511255) (lf 69827109511255)) (lf 8043564129339985739806)) (node (node (lf 1417261) (lf 108862456528966) (lf 1417261) (lf 1417261)) (node (lf 50033618231379) (lf 909805197034340366) (lf 50033618231379) (lf 50033618231379)) (lf 2105473) (lf 7822257255745224917044))) (node (node (node (lf 41784394874893) (lf 9372081028500401651824) (lf 41784394874893) (lf 41784394874893)) (node (lf 9150418326558640242840) (lf 1107970178647539720) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 122610245001371) (lf 137447141048342) (lf 122610245001371) (lf 122610245001371)) (lf 7379382255796850196496)) (node (node (lf 99516339658901) (lf 88520618328084) (lf 99516339658901) (lf 99516339658901)) (node (lf 499761) (lf 1107962482066112524) (lf 499761) (lf 499761)) (node (lf 9445732885817342951584) (lf 84670180376602) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 7895918118056491204636)) (node (node (lf 8117414157133615939732) (lf 141303216980004) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14832738507) (lf 7453178238191565750286) (lf 14832738507) (lf 14832738507)) (node (lf 2039929) (lf 891806192492920874) (lf 2039929) (lf 2039929)) (lf 8855274911780210950174)) (node (node (lf 12819226795) (lf 1157555960211685458) (lf 12819226795) (lf 12819226795)) (node (lf 51132995625029) (lf 81367216078868) (lf 51132995625029) (lf 51132995625029)) (lf 3440913) (lf 9298113875234985246772))) (node (node (node (lf 7527046286980775231620) (lf 10805084168) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 138001394393259) (lf 1107978974740693000) (lf 138001394393259) (lf 138001394393259)) (node (lf 8389369933) (lf 130849266090006) (lf 8389369933) (lf 8389369933)) (lf 9371783738148436525072)) (node (node (lf 3691192343) (lf 88521021014038) (lf 3691192343) (lf 3691192343)) (node (lf 2105505) (lf 7748398199865981878284) (lf 2105505) (lf 2105505)) (node (lf 16980222125) (lf 1107970178648277018) (lf 16980222125) (lf 16980222125)) (lf 7896017197248293535772)) (node (node (lf 999903581619609742) (lf 1157560355573907498) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 122609439695047) (lf 1107963581577854990) (lf 122609439695047) (lf 122609439695047)) (node (lf 139105067032763) (lf 135247849619506) (lf 139105067032763) (lf 139105067032763)) (lf 7822230227550390878248)) (node (node (lf 11879702673) (lf 76969169485832) (lf 11879702673) (lf 11879702673)) (node (lf 65427317907539) (lf 909808493555646484) (lf 65427317907539) (lf 65427317907539)) (lf 3391789) (lf 9372080996614564446262)))) (node (node (node (node (lf 188425) (lf 9150566955237920948296) (lf 188425) (lf 188425)) (node (lf 103366442524820) (lf 81366276538376) (lf 103366442524820) (lf 103366442524820)) (node (lf 8120901657) (lf 9224263830953043476500) (lf 8120901657) (lf 8120901657)) (lf 3359067)) (node (node (lf 26939175837705) (lf 88520081833996) (lf 26939175837705) (lf 26939175837705)) (node (lf 12685107357) (lf 115456506216456) (lf 12685107357) (lf 12685107357)) (node (lf 17114587355) (lf 111058459639830) (lf 17114587355) (lf 17114587355)) (lf 6641584554839210524696)) (node (node (lf 49481915793435) (lf 1157518573057687578) (lf 49481915793435) (lf 49481915793435)) (node (lf 57729796874309) (lf 5682263785514463297550) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175194321) (lf 909835981346619428) (lf 16175194321) (lf 16175194321)) (lf 9298140883638609985564)) (node (node (lf 57727112224777) (lf 10805379140) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436416017) (lf 945833992576860174) (lf 5436416017) (lf 5436416017)) (node (lf 69826975227967) (lf 945864781184254022) (lf 69826975227967) (lf 69826975227967)) (lf 7822230229749414133804))) (node (node (node (lf 13624254603) (lf 9372062995410194464846) (lf 13624254603) (lf 13624254603)) (node (lf 3825655833) (lf 115454224023560) (lf 3825655833) (lf 3825655833)) (node (lf 67626072629275) (lf 1107970178647539734) (lf 67626072629275) (lf 67626072629275)) (lf 3375485)) (node (node (lf 46731190542357) (lf 88520216051726) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819325087) (lf 666609718449569804) (lf 12819325087) (lf 12819325087)) (node (lf 1827025) (lf 84670180261914) (lf 1827025) (lf 1827025)) (lf 9372026936926361485336)) (node (node (lf 33537051025421) (lf 1107974029354909722) (lf 33537051025421) (lf 33537051025421)) (node (lf 119860593524939) (lf 909805195020648462) (lf 119860593524939) (lf 119860593524939)) (node (lf 69277286588502) (lf 891806189405749290) (lf 69277286588502) (lf 69277286588502)) (lf 7600869293167915466782)) (node (node (lf 11068316686594672508940) (lf 141300532674630) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 6040502355) (lf 9224281842053018107918) (lf 6040502355) (lf 6040502355)) (lf 1056881) (lf 7822320306140008218676))) (node (node (node (lf 112710479093899) (lf 88520081375240) (lf 112710479093899) (lf 112710479093899)) (node (lf 67624059232307) (lf 108856349065224) (lf 67624059232307) (lf 67624059232307)) (node (lf 138003407790235) (lf 909820588183601174) (lf 138003407790235) (lf 138003407790235)) (lf 6862891436130552741904)) (node (node (lf 117108525670533) (lf 81368424128532) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564857) (lf 693631311784656908) (lf 1564857) (lf 1564857)) (node (lf 66527500509225) (lf 84669375217690) (lf 66527500509225) (lf 66527500509225)) (lf 9297870667660967264284)) (node (node (lf 17044242358287) (lf 93469293297706) (lf 17044242358287) (lf 17044242358287)) (node (lf 14832738445) (lf 693632415725469710) (lf 14832738445) (lf 14832738445)) (node (lf 113643749955258445145505848) (lf 8781559999676346351658) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 8043681222930297585694)) (node (node (lf 12819226767) (lf 1157562557281550418) (lf 12819226767) (lf 12819226767)) (node (lf 64327135043605) (lf 945837291111366676) (lf 64327135043605) (lf 64327135043605)) (lf 3408153) (lf 9298122882434240004148))) (node (node (node (lf 3154255887) (lf 111061479538696) (lf 3154255887) (lf 3154255887)) (node (lf 1126004373065261210) (lf 111055640870920) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14832853197) (lf 108856349327382) (lf 14832853197) (lf 14832853197)) (lf 9371846788543219826704)) (node (node (lf 5838725143) (lf 10804936726) (lf 5838725143) (lf 5838725143)) (node (lf 5100863557) (lf 1125976880844259340) (lf 5100863557) (lf 5100863557)) (node (lf 69826438094895) (lf 93463052107812) (lf 69826438094895) (lf 69826438094895)) (lf 8043600157037493141532)) (node (node (lf 270361) (lf 17247535154) (lf 270361) (lf 270361)) (node (lf 131406606491847) (lf 7453250295785603809294) (lf 131406606491847) (lf 131406606491847)) (node (lf 1144052860663316666) (lf 1071965570347876402) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 8043618178033072422952)) (node (node (lf 11879653521) (lf 76973598670856) (lf 11879653521) (lf 11879653521)) (node (lf 65426780905495) (lf 7305676346494193844244) (lf 65426780905495) (lf 65426780905495)) (lf 3391797) (lf 8043699252721969889338)))) (node (node (node (node (lf 581655) (lf 9372062992111659581512) (lf 581655) (lf 581655)) (node (lf 12617949332) (lf 891794094777597960) (lf 12617949332) (lf 12617949332)) (node (lf 14564384921) (lf 1107966880113393684) (lf 14564384921) (lf 14564384921)) (lf 3473761)) (node (node (lf 82209907429036952849072140) (lf 141296640262156) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12684992669) (lf 137447141703688) (lf 12684992669) (lf 12684992669)) (node (lf 14967038111) (lf 115456506216470) (lf 14967038111) (lf 14967038111)) (lf 6715425574329711493144)) (node (node (lf 120407194820755) (lf 141297579343898) (lf 120407194820755) (lf 120407194820755)) (node (lf 118761216090310) (lf 7453151216593801478158) (lf 118761216090310) (lf 118761216090310)) (node (lf 68727597867061) (lf 108859436351524) (lf 68727597867061) (lf 68727597867061)) (lf 6641584558137745408030)) (node (node (lf 3892674603) (lf 10805477444) (lf 3892674603) (lf 3892674603)) (node (lf 16174948559) (lf 1125977980356034574) (lf 16174948559) (lf 16174948559)) (node (lf 140204578824415) (lf 1126010965705261130) (lf 140204578824415) (lf 140204578824415)) (lf 8043618181331607306286))) (node (node (node (lf 11476885643) (lf 9372062999808240975958) (lf 11476885643) (lf 11476885643)) (node (lf 12416639145) (lf 137447140933640) (lf 12416639145) (lf 12416639145)) (node (lf 138003542139091) (lf 4563697686) (lf 138003542139091) (lf 138003542139091)) (lf 3473789)) (node (node (lf 46182978256917) (lf 945844441963970574) (lf 46182978256917) (lf 46182978256917)) (node (lf 17114325175) (lf 76969169567756) (lf 17114325175) (lf 17114325175)) (node (lf 1810641) (lf 7305676349792728727578) (lf 1810641) (lf 1810641)) (lf 6346391615862070296604)) (node (node (lf 85837127663781805736230924) (lf 1157562553523453978) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1679437) (lf 78073110380558) (lf 1679437) (lf 1679437)) (node (lf 140204444672215) (lf 909820588183814186) (lf 140204444672215) (lf 140204444672215)) (lf 9150395795362336374814)) (node (node (lf 12684992653) (lf 1126008767151816774) (lf 12684992653) (lf 12684992653)) (node (lf 120410953375891) (lf 78073111052302) (lf 120410953375891) (lf 120410953375891)) (lf 2105585) (lf 7822338320538517733428))) (node (node (node (lf 112709673787525) (lf 88520618311688) (lf 112709673787525) (lf 112709673787525)) (node (lf 34638576050203) (lf 137447141048328) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029609626) (lf 93466273333270) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 6862900443329807499280)) (node (node (lf 7822122132367603810436) (lf 945837291111456788) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548473) (lf 76970377641996) (lf 1548473) (lf 1548473)) (node (lf 1974477) (lf 891797396399898650) (lf 1974477) (lf 1974477)) (lf 7379454319987958022172)) (node (node (lf 52228882915343) (lf 891806189405683745) (lf 52228882915343) (lf 52228882915343)) (node (lf 43435743043599) (lf 78068681310222) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056315) (lf 945849388021465130) (lf 2056315) (lf 2056315)) (lf 8855419026968287068190)) (node (node (lf 3288719377) (lf 141304022384744) (lf 3288719377) (lf 3288719377)) (node (lf 121510330785941) (lf 1125981278890541076) (lf 121510330785941) (lf 121510330785941)) (lf 3375389) (lf 9372062981116543303732))) (node (node (node (lf 43433863667727) (lf 17247830024) (lf 43433863667727) (lf 43433863667727)) (node (lf 1548349) (lf 7785037832) (lf 1548349) (lf 1548349)) (node (lf 16980353237) (lf 130849266237462) (lf 16980353237) (lf 16980353237)) (lf 9372080975723843518480)) (node (node (lf 84628054252200188107210772) (lf 141300532297750) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 47834058006599) (lf 7453376395475658784780) (lf 47834058006599) (lf 47834058006599)) (node (lf 140203907735759) (lf 1071950177184858148) (lf 140203907735759) (lf 140203907735759)) (lf 8043618171436002656284)) (node (node (lf 1319065) (lf 141300800766002) (lf 1319065) (lf 1319065)) (node (lf 8781650092566125297862) (lf 765690009763528718) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727732084829) (lf 1071967769371164722) (lf 68727732084829) (lf 68727732084829)) (lf 9371783751342576058408)) (node (node (lf 31889461510195) (lf 78067741605896) (lf 31889461510195) (lf 31889461510195)) (node (lf 135804653068499) (lf 765693308298412052) (lf 135804653068499) (lf 135804653068499)) (lf 3375425) (lf 9150566947541339553850)))) (node (node (node (node (lf 22541666230281) (lf 9372026965513663807564) (lf 22541666230281) (lf 22541666230281)) (node (lf 65424633258007) (lf 1107966880112607240) (lf 65424633258007) (lf 65424633258007)) (node (lf 16711885001) (lf 84665750994966) (lf 16711885001) (lf 16711885001)) (lf 3457393)) (node (node (lf 936845490254913678) (lf 1125988426924900364) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 4228341807) (lf 7305550241306580729868) (lf 4228341807) (lf 4228341807)) (node (lf 778321) (lf 1126035154961088534) (lf 778321) (lf 778321)) (lf 7822230218754297856024)) (node (node (lf 8043618172539944263826) (lf 1157533966220705818) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 14497218761) (lf 9076464695083194810382) (lf 14497218761) (lf 14497218761)) (node (lf 68177774944308) (lf 111057654333476) (lf 68177774944308) (lf 68177774944308)) (lf 6862963501421172195358)) (node (node (lf 102266259734699) (lf 141304022384708) (lf 102266259734699) (lf 102266259734699)) (node (lf 16174948553) (lf 891790799330131982) (lf 16174948553) (lf 16174948553)) (lf 9445881521099734106302) (lf 7896026217641687826484))) (node (node (node (lf 24740957921293) (lf 9298276025712291807322) (lf 24740957921293) (lf 24740957921293)) (node (lf 16711622837) (lf 891797393312530440) (lf 16711622837) (lf 16711622837)) (node (lf 122610245066955) (lf 6979616790) (lf 122610245066955) (lf 122610245066955)) (lf 3383707)) (node (node (lf 99516339626131) (lf 141296774578190) (lf 99516339626131) (lf 99516339626131)) (node (lf 516157) (lf 945832893064855564) (lf 516157) (lf 516157)) (node (lf 2105561) (lf 84666959151130) (lf 2105561) (lf 2105561)) (lf 6862900449926877265948)) (node (node (lf 103914386137229) (lf 141300532297764) (lf 103914386137229) (lf 103914386137229)) (node (lf 44535388872717) (lf 6272586617472006963214) (lf 44535388872717) (lf 44535388872717)) (node (lf 139654621749462) (lf 93466273546282) (lf 139654621749462) (lf 139654621749462)) (lf 7527109338470707314718)) (node (node (lf 11142112670088899674126) (lf 1157555959674814538) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 119860996235410) (lf 9224480000436622770190) (lf 119860996235410) (lf 119860996235410)) (lf 3514795) (lf 7896161325630509187124))) (node (node (node (lf 6346382602072256233604) (lf 141297579147272) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 67623924949019) (lf 945849385739436040) (lf 67623924949019) (lf 67623924949019)) (node (lf 6241869853) (lf 108856349179926) (lf 6241869853) (lf 6241869853)) (lf 7822230214356251344912)) (node (node (lf 7822230220957885309060) (lf 88520619098132) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515681) (lf 76973598867468) (lf 1515681) (lf 1515681)) (node (lf 16174915757) (lf 84670180818970) (lf 16174915757) (lf 16174915757)) (lf 7379481341585722294300)) (node (node (lf 105014032031887) (lf 1157536166317735978) (lf 105014032031887) (lf 105014032031887)) (node (lf 61028197523471) (lf 945833992576598030) (lf 61028197523471) (lf 61028197523471)) (node (lf 69827243499579) (lf 108856349327410) (lf 69827243499579) (lf 69827243499579)) (lf 9372026940224896368670)) (node (node (lf 7583703085) (lf 141303753916532) (lf 7583703085) (lf 7583703085)) (node (lf 118761551708308) (lf 765693303332306964) (lf 118761551708308) (lf 118761551708308)) (lf 3490077) (lf 7896134305132256542774))) (node (node (node (lf 113811198713999) (lf 141304022384648) (lf 113811198713999) (lf 113811198713999)) (node (lf 8389107771) (lf 6979878920) (lf 8389107771) (lf 8389107771)) (node (lf 6376087631) (lf 945864778902454294) (lf 6376087631) (lf 6376087631)) (lf 6862891440528599253016)) (node (node (lf 972878685320454292) (lf 141303216979990) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 118211393167559) (lf 9224263826554996965388) (lf 118211393167559) (lf 118211393167559)) (node (lf 139654084813006) (lf 4563812388) (lf 139654084813006) (lf 139654084813006)) (lf 9371783744745506291740)) (node (node (lf 3490021413) (lf 137449758998578) (lf 3490021413) (lf 3490021413)) (node (lf 8781650092566125265038) (lf 909805195020877838) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980599005) (lf 108859436351556) (lf 16980599005) (lf 16980599005)) (lf 9371864816135868874792)) (node (node (lf 1482805) (lf 891790796242665480) (lf 1482805) (lf 1482805)) (node (lf 1108007568621101266) (lf 81370840186900) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3522881) (lf 9372026955618059157562))))))
set_option maxRecDepth 524288 in
private def p20168 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d843574283846205b420780ad01ed030606085b30b6216dc42385b5108a38143ea8517120503062d985b10b6e211c2da88451c0a1f5428b880707ba1d7c3b086af0466103c01e85a705c20b5407187a1044e14942a686290b7217641068713018200ac09c8837000d08360b7846b015a1852060c5b10b6a16dc42287610d5e08cc20785a70b66211c70287d50a2e0f743af80e30f420b8416a82270a4a153431485b90c6217bc141880709720b9c16e81470156083438a8007018224b441884630af2155c12f880c8e2b16cc2db87148c5705bc70145d18c561742403c5b10b6e1d8435780090b6616c42db88470b6a211425f84b905c20b7440343dd85c20b544108227103a16c42db87610d5e130c25f84b105ce0b540b185cd07ba368418b830d102520de05383dc8b9b0024051800687bb16cc2d885b7108e16d442284bf09720b8416e821307ba1732410c2e505c2207e0c88186903b0b9c0148e0a901b09bc3ff480787c608642e6c8310b9a1f523dac16f01f6026c3bec5d10c56171a068c83101a21f52066c5b30b6216dc42385b5108a145428b8831019a1f523b0c2e505c20b7416a8dc48e2b013c02684e88d5b05b408484831b9204d2337c61b0ba5034e25f84c3062e012c2db85b50b6212e417382e5061a204c40b880d07b2029438a89d50a2e1ed406680d30d5a37fc3be80b90cde02846cf809e8e2b12fc2d884c3062e0c342da881705ca0b840c881648d6300d40034023899a008a33ac9a9137a0d544e84615851204da2e4c0a507790e3628b8df0861b207c4368985061a2642025c04b0a2a12fc26183170b6e16c417282e110f626644d7830b102638040c8877c865b0c241774293839220740c441658b6e16c40b284c91b5d05962db85b11042204a05cc4cb100d012e02580b88193178c30840c7895202ee2e8862b0c2902e62d885b50d6216dc42284c3097e0b9c1728317102e0e3405c80a10cea008443640b98b6a16c4149803d0696002405c804f000e02fc3eb851b109902e62d885b50d62102c0638463078602ac2d384b909621c5406b8289014602947098ddd08a620dc23e88408097031c2da85b10526118c05584c309720b9c05c87150512385428d87d701760324003885f0ec20cb41a880510096373401481648b7b16f42e4485f8b6216d42db88450b4e130c25f84b909620c5c40b8407071a0cb41a8803d005237741bc8487105d0cb62da85b1097e130c18b881700720cb448d891f0616217a196c1050b6a16c4173832d006a21040b281090ec138562da85b1098612fc4cc89af062e21ec1858816909b26bc2da85b1014a384c4e5890307d620da05cc4c309720b9c16e80b9018a001c027835100720522063c5b50b6205b40b787150d62031c426851b0fad178e31f85e29c2712fc25880a507f90a4e70a85b30b6e13a40d3877f052614544a489d5099605ea149c5b50b620b8470989990a360a4c3eb4e158efe16dc2da85b1098612fc422851513320bac18b88129c2716d42d884c3097e0bac18a88169c0703ec70181369c23097c0fe4e0f87ca0eaa706c37d0609382e015816485f30be4178481f90da0c4c40f48f3801e23ca704c429075d10b621683ae9c0f02843394daf899e1e1a410c4cb0ef91ab626184bf063e16dc2da85b10d5e1ac441086ac8047008c43b48238b6616c42da88490b6e211c26184bf063e2064264802110ed2086264886d1322207e18589a8903b0b8416a82268b9b145c6d745c18b821732403c01f10ed1f8e10d81f88eff16cc2db85b10b6a2084411881f098612fc25c877f0a2a20741ec87e30a92132440383151b420bb44cd4e0585c20b741084e038bb218cc2e7477f8b6e16d42d88821103e0b9417081910efe380626589d48c3f16f430f4dff85c20b940c84dfd8b6a16c42a0486d90da21a418488769bf700b40034df981560f8a6fbc0a51beb002400347e5805e001a3eec039000d1e862d885b50fca16cc3f382e105ba1f743d089d49be7078c1c8850c9be30a0c2be4def8c6618c23f1c2f313211f762d885b70fc616d43f284c91bca1f722eac5c10ba91e8628b82110f4137b625c82e705ba052c05181489bd704cc2ef85bf0c7215f26f4c0a7000d379e19e83269bcb130c25f831e9bc7029c6f0c031000d1b76105817e8db3069c0ca4287850e09fc13d86dc850f1b6414386fc9bbf0e6c18b4ddd9b9204da0b2c2d5096205926edc29502ea02fc0898146824305d423981209bb305d414782ab05d1375e015800682431234263411f8242001408f4dd5911e22441744dd388ea0d426e8c0a301a9373e2fc82ca9b9b00ac02f4dcb8b8218726e4c4a90bb218cc30945e78c66179a30cc5bf0c3212a2302c61b0c0918f631f863c9b8f24f449d82e89b8b05dc6e084bf05d10a4e1498210929f25444a782e89b870aac13548cd919623341744dc182ee04026dfc5950a891dce165861f0c4217ea3b8c4a90c1e18fc308476d8b6e16d43b9876d09921dc2405c5b5097e12e41f183cf101536f61a983289b7716dc2d884fe9b73081c0bf4db7866e0bca6dac3c9075936ce12d81fc9b63276c1aa89b09b5f02c44704dad825202da6d5c20703f536a610481fa9b4f0cdc1934da58a5620ba6d1c355065136862da85b107f214fa6cfc029000d36761fe853e9b3716dc2d881cb0a01) (ReplayFast.packedGroup 6 0x7ce27884cb0a6107661d181f3013d06fe18c84bd0635052e1cd846f098d040e0bb816681bf05d40a540d9851215ea064c0df0006036203bc16b070a01dc25480c902b904060b8804108d204da068c16d050a00fc09b40bb840e082c5fe40b98466103c25480bb01ed008e2d885b309860b941738023014219dc25f82e10202208c35940238172008c01985b30b620b9c26184bf09620b8416a838d020602ac2e68007014a04040b1847d0d661d8c0688525037e0c7c40c41bf8b6616c42da8849081e08cc0b78023032602e4035807d0b4e1324012854f0f1a189c316863f0c3617b42e980f701c61f9c0c0879b03b20a9c0df40238046040c05c80290b6616c416e82d50b9a09ac402856d01890e36004810280470b9416e802303720e32011c4c3017212fc25c835100460dac2dcc31f0601008e2d885b309860b9417380a1004514560e481a487a700246fd41038b6616c417384bf09720b8416e821902060f4c1f187d90d6623840588832817316cc2d882e7097e0b8405c85148af306e42a6c35109d102e62d985b10b6a212403e82e709860b94170809f032202e228ac1010d6511f6434887b0b6616c425f84b910e60f641e488328047008c33b4433815e119431543d38b6616c42da8849097e12e417082dd04320f8c3ec851910650cfe31182838c36172a138c1e30722025a05cc67701721e32118c02b1bd1034e1e182f2804701f42d985b1098612fc17282e103220c743c68023103103462d985b10b6a212425f84b105c20b541ff822710721e8429580f11209033601585cc8197186c2ef409181221c4437f810d0da10246048874d02121fea062c0c50196097c1308950819725ac12d8980818b243c49b825d122d03063b9850c817b01f42da85b11006132c3bb40918216041c3ae408f84c2065a03ec0c10b6216dc03e889b1bca023c409407d85ba030425c82e70b6216dc03e8713029616cc42385b5108a145428b80d0811f16c42db84c305ca0b9c06080a10ce612e416e807d0e2605246f6814b10f6008404686af117e03146f0407d818216c42db84c305ce0b9417082dd05aa02846e286730d5e01f43bf804110a2007c6ff878680fb130c060807d09720d4203ec5b70b6201f42d885b50b6e211417282d505ba0b846e286af0466103c26182e701820284339816d097e02bc2f785b90b9e03ec010831f102501f617282d505ba0b846e286af09860b9c06080a10ce6023c03e883d089637944098021075a21ca03ec5b70b62024423e8835097e12c423f882d05aa0b9c241875f02ce0dac1fe83a50b66211c235808f020a0c8424f806b00fa19cc040879903ae02f42e1860f0866155c21280a70072049c09182dd04da0684061c4e5066502f614185b30b6216dc423828908d605b417282e105ba0b542e285d7013204cc07a8dc50d5d0246212808f0072041409385b70b6216cc42384b105ce0b5419a80bd0122028c08e816706d6034a048c0c10b6e16c425f82e705c203fc44280910d5d02f62db85b1097e0b9c17082dd015603fc35780ad04261f52049c5b30b6215aa047c5b70b6616c425882e705aa058c3af808f107a0424049856b126d024e2d985b10b6e211c16e82d50aae157440640918b6216d42db88450466103c2d98847051211ac0b680c10b4e130c17382e5026617642dc85cf0c2603ec25480911c0d023e2d985b10b6e211c144846b02da169c25f82e705c2023c04986af01fe02ac0668dea81270a0c2d885b705aa12c417381630ebe03942da8845081e023c21285b3108e0a24235816d018620c428a80af0266176c2dd83af0c160f42047c5b10b6e0b54258828305ce058c3af82dd02a6041c3ff80bd019620c43b086af015e024c2ab82710076023c00340cb8b6216dc17384bf05c2030c35780ff0b6216dc16a84b105060b9c0b1875f01861abc0a780cd019608c401a88be846302f400340c38b6216dc16a84b105060b9c0b1875f097e12e440e40bd8b6216dc16a84b105060b9c0b1875f020e1ffc0a985b3108e0a2423585b5108a169c25f82dd04de155c22480a90156024c41880c3017a1f5435785170462103c0728579106a18c41ff85b90a4a18a42a640938b6616c42db8847051211ac0b680c10b6a21142d384c305ce0b9428a84090af218c431a86390b7216ec2df86130c16177c25483d30c2a0cfc3bf832b105a0e24703408f8b6216dc16a84b105060b9c0b1875f02a605444038831011e16c42da85b7108a10242d98847051211ac0b680c10b4e130c17382e505c20b7416a80ab014237142f786730d5e16e411985cf0bf2184c07d82cb012612a2403c5b10b6e0b5425882e702c61d7c25f84b9100e032c357881d81ca20d41d883d8900f16c42db82d509620b9c0b1875f097e12e417080ff0d5e039441a83dd87620f6a047c5b10b6a16dc42282e705c212fc07f86af0466130c17280c1014219cc2d98847051205b42d385ef07ba16e444288590bf2023c165438d8b6e16cc27442838b6616c42db884708d60a0c2dc85a70b6a2114318838d1c0a1f5238ac03b000d17be2d885b70c6216cc423828908d616d442285a70a2a15f21eec5b70b6212fc17382e1015602bc08186ae850716c42db816d0b6a21142e782830faa1d84357840f046603dc05582e105ba0862141c5b10b6a16dc42285cf0506)) (q (ReplayFast.packedGroup 6 0xb544a28dc7061224fa449c2e505c20b7416a889711260c246ea4937805e0d2c198492d804606544aa86018c020bba492cdff0309248e0d6817a923f09740fe487b93aa063c43d419d8b6e16cc27482e505aa36ec198819d03a9246e27e85a4828b05140a4829501b5245e2368456921f07540f28186916322bc45884c6920b113405383be92070c1c18148fb9bde373a47bc21b030d23860078b3491a70034462c013146522ce0088a74914b29d40078c668a3b15242b985710b0a15d4297851d07ca0f0c1dc489b889a029c1e04885924a248c174486d8a92134a434c5490a3d217e54f800d13d521660d3819690a331941848c5c909b0e5c180478d88561e32424c3e50609211e1e18845884a0eb2421c3ab10830c1c1f28302907320e4526483d9a22005c61e48218022208241dcc3700262d6241cc00f186d01a6034800100c920de10f87828c6718cc19448358476154a419c00f18e520c60088a8e905f086c29840d3884a034c1df482d843e07f2413c21f1b65209605283d7077d1f5618387d4888310dc22084c6904702941df4821801a2d6a40ec017187d206600b80111445204e0068b2a902304740ba813d098d203e10f8762901b08cc2fb42fd86aa0bf2405c5e50595202666b8015169d201e10d88058316061a401c5490a411ffe66a801516951fee11b82268fcf10ac19347e1841207e22cbc59709fd1f7e0ff81fa8fb3345400b8c408fab18b418047a1831e05ea3cdc21b03111e660c5817a8f1b18743c5c3290f0f0f94319478583a606123c1c20503f11dfe10d877783121dce0dd81948edb086c0cc81bb03111d8e10381f88ec305ec0ca818b037606123afc3c9075501de15380768d5b0c1c180463f843614ca319c353060918b61a983248c4300ac05181390245187621583ae8c3714d41d78585084a15ca0b6c16d1bb90c661c78318817305bc05c461788be1ab2219c0ab1015102e20584328c03008c31640d98b56036209ac16d026904ce0b68132826f05b409b45918b5216422c9c5a90b2502560b88094813705c404d409782e2025a286c5af0a1903ee0b780fa81ef05bc07b40f982de03e22bec5ab0af915ee2d5857a8a1716bc28545f58c0217d22f5c6010bd5178630085e08bcb186c2f246098c421822301c6210c0517c631985f08c1f18fc30744a98c3a12a2309c6170951184630984a88bfb184425442cb8bfa0b2a2fdc5fb0595056e0b5815a813305c404c415d82d60572081c4970205037e02d80de85cf16c4173427182e209c2389c5af1be51c4620c8dde87370e6c6e940a182f2028204fc179013d051e0ba8146828b05d40a2414382ea050a0a4c1750291059e0b9816682c705cc0b145138b6e144a07ec17701f903fe0bb80fe8aab16d42aa45a58b6216922a9c5b50aa515462da855082c305cc0b045a38b62168a2d0c5b10b41167e2d8859e8b0716cc2c146ff805a1bfa0ecc17903b118562398dda8bff00ec19a45f98046256a2fbc2cb0952372c2ff45d3827a048a2e5c5f70595153e16586010bfd0e061b9830486f70e04257837a863b242400988c480fb37d410c40238b6a16cc2d8871300fa25cc2b6824900460a4e2dd85408047366c389802300fa16c42d9856b089225cc26184b106ee12fc4d882931166100418e407d9b361c4c4dc80230b6a16c426184b10ba60dfc459807d12e6150410d854f007618542e5454f8e22268203ec7130ba622cc25884c31b360dfc4d589b9135212fc4d88587127e01f42fc803b066a109418a81650316158c0bd83fb8492069c0d1407d80fa26a2011c5b50b6212fc2588d9d00461c4c2e988b30962130c6cd837f134a25cc25f89b107f60c7401d8335084a153c1d7431d8b6616c44d085f9063a086c0fe82490a5a15ba011c7130ba622cc25884c31b360dfc4d285b50b6226e4011875f00760cd421283af07ca14fa3afc9a10bf2012e214832880471c4c4d28d9b135626e42e988b30962130c1bf89b10b0e008c3af803b066a10944c2804b0759174e38986d1043625cc2e9851480970f2c02588d28ebf26e44d285b1097212c44d084510bf210a441547138e26005c00a88a48e270b9417081c903220612388c5f903fa0e14194451580661452359c5b50b62150410d86b28b9b10ac194452d884a0ca218ec52d0b6a16c42e6407d8b6a16c426184bf00fa20bc264831d10111bfe0d981a28da307240c446b383fa0e141d746af84d219ce2d985b10ad918c600989048c5b256c4b0830912a914b62da85b10a5a36943d0452d8a4e14b43f046298b6a16cc40a8559101d189e2a485328c2b112c19a460b8b6616c4224856a8b9b173441345c38b6a170c3b645f98c1617e44d5460b86ba0d7c4d045f986ae26fa2f7c5b50b6201f442084cb0f0517b62db85b300fa20ec2ad87f48bbf10941d745d98b0e158a2ebc42f0651174e12481fc8b97384448f45c389961fb22a7c54f0b9626c22a7c5c30a9d173e0d681968b9b1f7c29488248b9726941f688f68b870fa41f788fa8b7f06ec0cc438d8b6e16d42d9838c8a9f27341f5890482cb16d42d8807d02ca153c26688168b77086c0fe45a78ab20ca22a7c5b50b6205943c5447d8b0e13d21d1c24903310e364218785099e20421c2c55f0aba008a18dc26103310c6601081dd007e1ed206fc0cf052e037a173c48f0b49) (q (ReplayFast.packedGroup 6 0x2f44b0819d09a226f2062c023017a25840ce89bd09a206741a98dbb0ce902f6011899105de06744de85b70b660cdc19e84e90366225a049c33d05dd008e0628023033a046418e80931bfe02f44d84023818a067408c831d01260b7416a826f023216c42da85b70b660314492819b0a7e0f940ce84e9098612e41a880231b420334149897912de25f446c83aa85270a4c08c431d8046368425c84b108a21abc22940c582320cac06285bb1bf9031608c85b50b621504492821b03020cac08c82930ce6031421982e505ba02f44a6878311ca18840dc831c8867046419582930ce6067449285b50b6616c426184bf097212c42288da10a82060418a81650866146c4b5893910ca156c0c7877a8a3709744d844338b6e170c3f542938b6a16c4124829286570b7416a832b04da0b9417082dd05aa15344a7432b833a0b9417082dd05aa19cc4c089770656253a08cc4330232146c49283a50392008c0ce84c3097e12c44c2451b9b36046621981190a9a25944aa83c905e1134649281bb0b6e16cc4a28324823310cc08c89e313c21524269818b030e086c48483ed0c4d10ce08c851b13c2046428d89e3086624940dd85b70b6615242bc896b032a134c26881a7031613a419b832506a636ec4ee818709da20ba2bcc1190a3625344f1854905c20b744c08211040e16d42db87d30b621f5c0ce8925098612c46cd81c913ba0df427687bc8a3716d417282e105ba146c4e689cb0a9225041088979040e21cc0c8818f0ed5153649281bb0b6616c4420451b8866146c2d885b30ada0b7416a856b089a09aa28dc5b10b6615ac2128da71b9110ce0ce8987023227142d985b105ba0b5421989bb0ada15ac22682ef066e37241354433833a261c0ce82f1079227021c2c2690dfd0bb647b81f8817b0bb405e83850bdd0c760ce85b70b66130c25c854c8233379408c42ed8b6e16d42d982ed070a15643fe880109961dd2176c5b30bda0bb426587810ab61dba176c5b50b6620fc2ad87f6823321ec0ce89250b6e16d42d985b1063a04644c389c312be152440a88170ab61fb40cd8dc509d1046618e887b0b6a16c408c89551336152440b85871b36264a08cc31d10f6155c0ce85b50b6616c425c84b105ca0b8416e82d505da259c2bc8549102a205c219855b0c5223343f6845700120462176c87b124a16dc2da85b30b620b8416e85f90a92205440b855b0fda066c2748211066e1ecc28d82ec8bf316dc2d982ef066e0cf427481b311390c7618e819306020d4c42c85f88af306742bc45f990f6155c0ce85b50b6212e425889871386152440b84330c52235422b80cd0af10c76011831d12ca06744e0832b924a06ec4f5431d804606742db85b1063a270c4b3885906a613fc6d8431d8046155c2da85b30b620b7416a8549102a205c2ad826d0fd907560d3817e833b0c740ce8925037616dc2d9832b09d20cdc1a5860105de224c0ea893e865706740118925065625442fc432b834e1dca18ec19d004624940dd85b70b66255436c893d033a008c4aa892503760cdc1a5889103ab06b4496419d8d6607544c9831d133e0674195898d124a06ec2da85b10c62161c4cd853f07ca3352318c9910d66264c27a8353060a0f946ce860b8a9214ba195c6b303aa264c18e899f033a24940dd8da11336161c4c8854908fa1e1c297431d83aa067449e85b30b6215b41248dab12dd07560ea803b1182067418e81d500760cac0d384e5066610941d488be86571acc49284b9097e067418e83d903aa00ec2db85b309d2068c19b832b0492024c1a981bb0b6a16c4305854104360bcc1e48941135225e2305c2e105ba08442da89470c62182c4e889c713b626844bd46318b6a273c4eb89e313422602305c47d12e6273218ec925037625241b583530c1636843598631063a11f445d4947928e252c23e894c9293075401d88c083ab249435982e505aa075401a836b11830c0419883071b8922fe4a08db912f11ace2db85b106d213fa0cec8bf124a0674460836913b20d4c0dd847d13be36844be89cb10f60c1c18183e50d6521ee4a485b70b66372c27481a710f605ea460c999004626bc6d789648db31b64274419d9b76266449282e505aa23040ea819d00460cdc47f48c1933200d41988337118223fe4d28300918326644d7832d13a918c631888c0917722ec00988fe917f27842db85b11b8e25946d289d909fe0db41b488bf002a26ba6e5cdc51331371e01180931b920cac18083071b8d372649285b70b6616c4274819b0ad9371e49281c9133206746e2c33705dd36962758999124a0b9416a819303aa36944d78daf93aa0c2449281bb0b6e16cc4a282ee9b4b00d41b58335060a109422483e5075e272a6cec5b50b6616c44cd8da10a7e26341f283af084a15ac4cf8cd58d6625ba420c3a30ad90ea61e482f110820ea2633c1b3005a068208cc1191bad29d619e832493d727ac2db85b3064e25164a2819493d70e140cc4945834e2512308cdef0c2126fe389833f04e126e61e182f093632424007887e9357210426948598b6e16cc1928329066e0e1442c84e89353081c0fb48d987920f3c46c49a5860e0bba4d0c2070a920f243e2498587fe38324b9c3c905e5256e018816292a300444324761835a1d824a2c33709d115e62db85b3098612e417282dd0af124fe17282e105ba) (ReplayFast.packedGroup 6 0xf02448c36d066916fe12e85be90ff24ac4898dab121521c60f1850a901b103c406475d8b0e14d2386c25d032d19de017834b0665199e01f86f08ccb19942ae85590ccd1996332855f0ced196648c84c1098a1964337c31700351756453803301090b860e5818482b305642ae855b0eb905661708744826317542e08870825b05641c881e30bee0b2c0968131050619bc138814f01ed05660f181588173078c2078233051202e40acc15902ae054c16582830cde1c3205cc28908d60e440f1840f046617dc254815502a217041388129017110360b9874502ea0aa415280910a721f6a1c7c66f050610341c7487b8b2214942a9487782e605d414e82a30e7a14e4048487389820b7c2a9453989820b7c29c8552871f00841c7887181f604a404d486582e605d4086810b0aba1b3a37dc17302ea1d2408486fa8af305cc0ba85788e1f05e40b9865707220e243a384f70e811a260b9817502ee19fc08486888e1b09c409480f684a305e40b4817502ee1bdc387870d0ca61a14385825104b216ac11981e30722153c312850a8eb31c34083875890b3041c235875a8d1b05cc0ba81770d1a041c342480b81c608bc405815c8ffb05cc0ba855f0ab612fa3a5c17302ea15642bcc5790e951cee25984c5006600ec1be452b8412148429581f88e4b001422485f9077211d442082e88e37383c18246ed8dda2fac1e58d0a8ddb0f241e68be28dbf1aac3fe46d78392061211fc23f0aa91aae1818395060918a610283fb82fe0fec0fd4393872611bc1e08629077d1a9600180608d2b09240fd4691837611f2340c59509fd19b625d84c509661304458803d063e2154189801a8cd70f2c1d6466982f205cc1b580848cb32474185885c8ca3002403046478616006a1eec20503f501be4ac830b10c5006e0bc817302ea05dc00080030036002403786510c8e196434080af0cd219ac1ee811d0cda042443289188cd705e40b9865902ee191c0ba86510cd6039443288f08d03006c00488c700de1a020adc4890552056a340c17902e619640bb80e10c8d01be00d800900de02ce42b800f118d01be00d806f001202ca107c85d001e239a059c17702ea1a0426084bb041e02cc1f186aa8d17215400788a2841f0b7c16d8177041e1a6a037c06f0032219a037c00100de1a2c00f885a8d17006c004868b015a0b7c0b982db01c2083c396468b800201bc00f817302ea1b04070885a80df05cc0ba88650d821b5c03781810dda038c00c885a80df05d40b986c102f2020c36f807110aa03d4451401b82f205cc348865910e21cec00d868b0e3606043928001010601bc440469180360384443468b803e213a00dc17902e605dc323868b10e22164352869503021a4400d884e90e3221c0b9817701da039c3454865815e0bc242cc00102f205cc42c43dd898212ec1ee4859837601c40418880847b0c4c184886a846b08f411a8186803b02d400e82f0909b0c4c178477d8466103c07c877d0131126e24d8166908310642088302907f12ac25b837c906b0adc24a853d0b4920be01a836b06611e0e3c1884d0a25205e1808305102b104c18f41e983d219d43c1830090230db4198480788f6051a3fec31f06050d7e3fe880706ba0d7c6b448079aee0d5c6b748018472061a3fecb8516fa0d545bf47ed891e15a42d047eb856e16823ebc77b0bfe1f4e18083050297122c0a547bd8afe15aa3d9c42907591e2618982ee8f070e7c289478183a606223bdc03b0661090e12181908eeb0c241784773806607243b3c7670a291bf622483c0851b069414681a08297104c0a5426786ba0ca20d8c1b104ce068a25cc1850dfa0692032c1b30dfe019425c828f022a00240a3476b80760b543b3c1850dfb068415582370df91c8e0d286fd03411c7e15a849702cd1c0e24c849b0a091bf60f5828d04e91b6621785628da70f3c17846b382f205cc357c1c901051ab6136811a8ceb0e5c27d81e90a2519ce0e581888c63125c0b046298822124c17446018b2a14fa2fcc449066517be0308297028d17b611d85548b8714ec41a45b988220ec41ff45b784861552115c29d0456373a2d9c4950b6516d60448087092e0ad44ad45b3856e14f42d04423884603fa2d8c68f0ece02bc36945a78396319a237c46f08ea0efa0f6c06700c207b404f402380462042220c0230881052e011814a8243008c09044c780463762174c023098d09d601182e884e709741308bda842f09cc1668274842b085c16b8214897f12fc3ad457982121bf22a6c3cd0759150624482a90bed14be3818751020e1fba296c0a7089a047228dc6b70e46042c38f44d18e42038434944cd84d2068a09ac13504e216f42ee44c389a6201c29944bf8ff2041c38744b9805a018a258c42b075910ce18382f0871b002409c80a301b90cae01a808a863b0fb41d7430d837a0662172c03908960cca170c5590e990b7601d81a285ab00ec0d2429384361b420cec21f0a65066e2928590817b161c29740238046067405e89bd130e0c4c438416584ba066205ec2e505c2064405e816503360a4c1a980230b6616c416a887f0a5a15aa16ac31311e505960cd829306a6008c18381650b4e0c1c2da85b3071a1334264878885271ab4011419b861a008a08cc20b02f903160d686dc817b21dc00788fc8047130c25f80c500460d4c2dc40238046)))) (q (q (ReplayFast.packedGroup 6 0x175411985fb0b7a182404c8097004200f4380839b0e220c8417a8360811312fc0b9817500d61b240bc86530dee023425982d30aae09842ad85770136024438285a300e622f44b181cd011102be0ba806b0dee12fc13f85ab015a05cc36482a102ee1a140bc8653011a05a4057855b0122026c3828073090e202c40686ef0a72175204dc55709660b4c0b98175011a12fc03586f70ab602442d184eb09820b7c04d855504a102be0ba806b0dee09fc2d581730d920a840bb8685011a130416f81690af618bc31d863d0a9e08bc11986ef0baa14e4048848910f502b60ba806b0dee05cc36482a102ee1a140bc8653011a13040b484a709460e2c1c883890a5e17fc38284df09b612fc143809b0af618ec2a7822f0466032c377409b811a12cc0b9817505a6155c2ad8095812213dc2d1406b811a05e40b980ad0d1a041c32e80f7025a02bc160825910ee1754207806b097e216406c86350c6e17442de809b01f603e409480130129026e04680ad020e05cc0bc865d0d1a03dc09680af053e1c9c14e81370e7901ae04680ad0d1a041c07b812d015e21dc2ea840f02e605d41518091053e1c9c14e873d04ae05e432e827d096605a426284d50bfe0e4404d851b09ce1d440208469025e188c14186050c32025c1a0835b00d60c843a984fd06f904be0bc81730cba0e4428684cb025d026e1c8803f035e17a4141809b026f007c097c1810e3904b60bc8173011a02b4083865d02ea16bc2d585ff0eb6136c26e875100d2010442540f782f205cc04680ad020e1974259817505a607740eb81e30a361c9c2ff84dd01ee04ae27c811f8ae2168a07bc17902e6023405681070cba078c2ff817503ba146c26f87510082137425f856f02b2227c37f896904b625fa057c173011a02b4083868d02ea02bc11782330e7a175429c809101a212fc42c87fd01b218bc31e80f7090a1d5429d887281ef1644292887281a30b6c25d80b98ae6160a057c17902e6023405681070cba09f434684c102d21314165838f063e1d3a056c1770d5204042ea840f0b5a034409581790cc605cc3a2808d02d202b43fa81e3072204b40aa8151054e0a943be8797023e007c0c0876e815b05cc3a2808d02ea131417180ad05520a9c048879709f2144a056c1010baa16b406880af025605e4331816902ea13141718513015a153c05c863b0f2600fc44c806909b612fc235857c815b05dc35481010baa103c2d680af025605e433181730e8a02340b4817503ba075c3c98797015a137c27c84bf0fde0244235857d0716122430840d182ee1aa411985d5045e047c26085ec815f05dc35484c1015e08bc119811f019717b42ea40af897605dc35484c1019602ac05783e30fe5032e0bc866301ee1e4c0ee812b02ee1aa40468169025e1294250840f01a21754065840d059504be0bc866301ee1e4c0bb86a90982131418c831f0fd1040626082df0aa903de09581790cc605dc35481730e8a023426082df05b602b425f85ab08d602e416481e30fea155426f85d50fde145c207838b00821eac10c80ab026e05b42ed81530ba203da05cc0ad097e11ac0bc866302e61d1425984c501721fd426f87ef0716010408085bd0c06025c1a0806b00e201cc19087970fe213ec1be410182f2198c05684bf01721fd426f87ef008204ac0bb86a905be0b6c2ee8101041a02ac10987aa817316ac0bc866302ee1aa40b98745011a130416f8169017215542ea40ad825605e433181770d52137427387f50fde0104234812f0bba04dc055823f015a1eaa11fc2df05b6084a097c1790cc60e440f184b3098a16f4301861f04e20d04285806b06ba0c84275837d0fe104ae04682c5058e0a14097828102560a243c987ab0ff213743fa860b02f2198c1c881770d5213043da840f047e1752305c1790cc605dc00c86a88183078c1c880c08bff05cc0ba870b020e1d5a2eac08d0baa1fda25fc08d02e605d425f45f5820e1ba22eac17302ea1d6208fc08d02e605d43ed873902121baa046c17302ea047c2ff8889011a17542b887950aea182c16982db05be0b8c442892b1216244c10882070a4605d40bb83c3079a17d2305c8b1078117560b98175023e17fc444808d125624bc2ea85730ae216143ca83c107ca182c493479582f205d4002800300be139c03045d585a60b6c0b98175023e0b7c171888511ce24bc1f6892b123217541d54665805e0cca261c549098517fe0b98175023e1994490892b12320cf42ff466582e605d408f892b0cca0ccc01d890d1226242c103873b835a05fa338c4e10ae119960b98175023e246419b892b0bff175417945f5819223222eac2df05b60b8c16983c307920f3c44288231191030e2fa863a811b05cc0ba811f10fe243444b81cb02e605d408f887f121a12cc16989290b4602342ea873b034617fc06189208bff05cc0ba811f125212cc16985a3011a36f42eac17302ea047c43f890d0dfe222449981790bfe2484332835d0ba919960bc81750ce220ac3f887050ab600fc02088290f2a139c40d408d82e605d408f887f121a023428a88a6811b05cc0ba811f126612cc16985a310fe243437f888902f20b6c25d85830cca023442e48b187f2239c44ec0171239225e0b98175023e21fc48681a50066229c00988e690ff05cc0ba811f126605cc0ba811f1226097443f489387f2) (ReplayFast.packedGroup 6 0x246a00fc2b1003d02b601a866881370af424d4099883e16da04bc4150b85025601b84cc81230914211408d85621fb2044c47901bd01ce01d833280e30e4404b833f10e101ae5ce8bb506aa2e9a010c399013d007e2b4848f0b450066259817302ea0b4c04680210032042c0868071012201cc00f849d093e11fc362806b0d9e09fc2bd86370c3e047c0ba817902e6193427584f710e21b2a035c17302ea02340108019021a042c039801f084e127c24e806b02ee19e411981790c9a16b40b484e10d86138c28d8069008622541a082dd0c0e222c12b808880e70b6c25d85570b06219200fc17302ea0234038809100d6008400c810b02ee043433c840f02f219342d684b302d20b4c03982bf053e1ae404d801f0d9e15ec31c8619072204ac365401f80d616b404680210032042c086817302ee05d433c840f00e60afc14e86bd053e1ae404d80990bd6095c16181790c9a05a400f86130c3e02b436180af0a36137404a86ca815f010c0d740ad82e605d426d80ad0d95026e0b98175013502b60ba817902e6193404ac0ad03021ad2039c17302ea023403580210032042c0bb810d0cf2103c2d68073012a146c13d80990137117422d86cf09c21b0a04cc63b02e605a40ba84a90af6007c367409582ea05e40b9864d02d20254254838b07221b0c26f86ca812b05cc0ba809480e701ac04680210032042c0b9817702ea043433c823302f219342d681690112146c039809588ba116c36784e70d8501ce046817502e6008400c810d02d201ac2d6810b02f219340bb86790466022428d807309c61b3a044c27b03ba153a039c06b011a008400c810b02e605dc0ba810d0cf208cc20781790c9a16b40b4827f0af6153c31c81e303ba1864365851b0716137c361407180d602340108019021605cc0bb8175021a19e4119840f02f219342d681690abe120415180710d9e117413f857b0c7218ec30c854f07160e440ee86c30d96137c28d407180320a8c01084810abe01ac046810b02e605dc0ba810d0cf208cc0bc864d0b5a13040b484c500e2116c36184db09ce1b2c28d81e304f603042a784c90c821b042c9859109da149c18a86c505fe1b1a038c08d00420064085810d003e0a8c240855f00d605cc0bb81750cf2103c2d682df02d20b4c2fe863d0b22149429482270d79007e0ba817902e619341c583910d86136c36540198042023403981090d120064046802100e201cc084817508b21bd40bc864f003e1be4035868900da022200cc17502f20064327408982f205d4327839103c608cc20784c1097602642e385d11bf203ea038c17902ea008404680730212193c00f86f90722078c241806b0d1208cc20785ad02d212a42e0801900e2026200fc175004202340398109003e022436a401f811a008408480b902f205d4327848300d61a24119840f0b5a12cc0b9816905a602bc1c583890de21bcc26d8579003e155c2ac8094803f04240ba81790c9e05a43448483017202bc1c586f109b615e426f8287003e078404d857b02a218d42e880f8817305d422e845b0af2136c37840af803e078403884a90b82026204dc17902ea193c0b484a307161bc426f84db050e15e42a7863b0af501ce035808d00421a24119840f098205e40b981750976195c35f845f01121c6400f807301360e2c1c8873f0e8e137c28d8285007e102c3158df90e8501ce0b980890e3205e432b806b0042023425982d300e60e2c1c8870f0e7e1d1c2d184db0ae101ce344817302f2195c00f81e102ea1afc22f8233081e16b40b481310c4a12a423f8741015a01cc3a340ad89961c4a04dc08d004205cc0ba80910136120435f845f00d61a2420785ad02d20b6c25d86190c72036405c857881370b6c25d85570b061d2a044c2df05c60642039c4c505c613dc289406b811a0084035810b02e60424080874880d7008404684c105be15540b981750df604343664021811a05e40ba806b0dee194c01081dd03c61b6c26c85fe80e3053c0ab80c701f100860ba817900d6194c0b986c900da008416d84bb00e2155c2c1407182ea01ac0bb868502f2194c00c84c105be01c4039817502f201ac32980ad02e61b240bb868505be0b4c3be80e3044e1bba038c17502f201ac32980ad0132171431e82830dee05cc36482a102ee1a14046852500e217543be80e301ca054c37787090b2214f40484071804205d403586f702e61b24150816900e20224165827b09c61b6a044c17500d61bdc04685af09aa17fa038c17702ea01ac342822f0dde14e40684021815a05d403586f7011a05cc36482a102f2194c057849d011200840488071019602642e2809b0c7a066a065c17702ea1a140bc80190ca5026e0ba806b0dee12fc13f85ab02e61b2415081770d0a130416f816905060b2c11980738aa61752038c0210ade05cc0ba808d015e022403586c9029e241a010c17502e6023425f80af08ce14bc03586c902f2194c25982d300e61c1401080710dc213f433885a2804301ac0ba80730e0a12fc05784630e0e05cc04684670a5e127437b827f0b5602b436482a102ee1a140bc865302d2202c37785390baa08cc2fd82cb0b7a179404c815d00420394380870905fe1c42039c17500d612fc05784630e0e05cc04684670a5e127437b827f0b5602b436482a102ee1a140bc865302d201cc40586ef0a72)) (q (ReplayFast.packedGroup 6 0x2343dc80b7092a16642b2840104d61f1c201841304ee0a3c2d587af0dca0e1c30b40b789fe13542b5408d89260e3a038c3bf014e085c1f983f7071e01c41c585950f7901ae1c9810d0692016605b8b4e803f095c1228389054e007c02c837b00d602341da82c90832106c1ad80f101ea005c5cf8b150a562e8207acb37161a14ac59c40f196fa005c594408d86f60a9c3df87b905f60d82035c37b054e0ec424587b908020d84035841306121eba02cc2a70b4e055c07883b508da0b2425e84ad0832107420d8379038a016444d809f013603d4046811509fe135c26c80688137059c04d82b90a0903d601582a7023604ec2c1839101ea2ca4593825d167503d620680eb07be102c3cf87eb01e9102e17b82f087bf2df45b6891f174503d635087cf06921f4407a855b14150e463d487a50f460d0417b8b2c80b30de40e2846d0b4e0a9c48b828700b2023428284ff03a2135c26c826b051e027c034435f831605f202cc0590b3202460488b3716662ce41c985490f59024620680eb068202443cf872901ca1a5a048c22705ae08dc0a3835f01221c5c3968737099e0bdc5ce409181ca19f4351869b01221a3a1afc7b10e661f343b480910dcd0d063d4872b01ca1a62078c5a7077a102c0028003014e03c4046850509fe074426b84d904d60a3c03340f1850e1efc3d38393067e03c4068879d096a12b411c8457044e0adc02c428789220582068c7a707261efc19f80f101a1055e1d8848b0802104c3d78157050e2e72048c4cf020e2d2a02cc4ff09aa15b200fc257048a0e24153805901220ed423682c9097a13042568419083a106c1bc85430a7e089404d8341003e168c37f889b07be0c561c9840d06be0c5412d8390881b1eec39780e50d390f7e3d487a50e561a643d1806b01ca0c2459643418a86088c112860108ae071413a809f036e04ec161cdb700d1071628881c50a0502461de837f000a000c053809106f61ee411dc3df06bd0246205840d0122085c2ca86010d0236fc1a0823b09ae13646e182c300cd02460b087bf0f4e0e4c04880f1067e12d4068c0d10f391036256859b0a8a17b429f40918f7e058422b833f01221802205c48d071d016612b824507120a9c1d8837f00b20dec3dc815700d50f7e18a828307232d1c5a6835516890c565b78b6d06aa2dd20abc1bf0f5e0c2418989fe80b30fcc24583b1071e0164038838b087210dc10b4071869a143c27f86810b3a09b40db815680b30fcc1db848b07621e9c02c84b7087211cc18a81610dca1ebc398810716960c245a24059871e13ac1c5834d0a1e13fc34087c30136115c038802b0cbe046c02c813b0b0613a21c7c4eb06f2143c1cc87c300e2197a1bfc5a70dfe0dec12487b903f60d7a12bc24507120a9c1a589370cee112421f844b086a095c0b0821706fe0e3c1c883df01e210740758b3707c32ca41c98daa81d703ac39980e30d4103c63df87310f4e03c41c9438f842e058415384010762105c39887a70d3e03841c9437f848a0d2c33b8435126e095c224844b042e10fc1c482a7071e0e4425e837f07be086c2a284fd03110f7e153839b03f22df21cdc017002227ca1c9cb29164e096c59143918cee10d4225843f126e0d2c01782c907c60e2c00183990bde018a1c7c3b107e61e9c1c58399072e0e5432f87c30f5e26fc1848b7d16da096c5a2438b862a0ba43d7823d11710e265ad877516c10d865d08b9d10062e7a1adc7b10f9a1eec0358309173e15245d04349802e2c521a0c51109fd03ae07880eb0d0d0cfe34f80e50e610b261de82c907810c66318873085ff0d542eb42ed8572059a0a0c0a500120f5c0a080dc85bb05dc0ba80d4859702942e483050d560f041eb8841091a0484174817701a9079e0f3809e854f0a9c58e8205170d0b2623683e2858f003c42a42c587c60efa161c299098e15b2143c30b1409095e24685a700ca0e641bf424584ae0a1c0f08bb3048a03345a48b81058336ac124825b0dfe2dc2122cbb3048a2c6215fc1a704920b72097c12f069607a427442bd82fa05fc291818b034e15d40c282a98cea13a2153c20704162c4a152c20705010a1e1438b9b0513005c598428785120a941438b99019a12c45a242a5908a19da144c28905472e7c14fc017166d0a2612b8287162a082c00e89fe850f005c3ba8b32850b05f417884cf0a410a0e12d81fa850305f4138c18b05d90966402817c84af04b40f08b5e825b04b45ad425196ca0f245af4245841614841788119099e2ec211fc46d08ea0cca0aec3c3117a0f3c0ae422f86d20c12115c20716f908360528b0c83c7002406d41e19c1e066a0ebc7d30669073622485f907260cd20e3c46d05d1066e48182f083030f8425a83de82db05f428c84d282d3086c0fb415d82ee05d406488a082b3096c6d54157852213a20aac34905d1054e22a801882a3097c0fd414b86d204de18083050662052c19a413196320f3c5d94021805e0cc40108068825f0da449b412d802e2c92095c3c907962c7208fc4490ced04061d682f3084a0cdc19940b7879e082c1798337016e1b7409381a700cd03fe0b7880c81f716a42a040238056008a07cc27904550196016806481ef12e40c4407183c601c206fc1c7030903663b5818881a308e407f40cb8ee61e02063c48b0b71030601986b2817300cc35740af8576) (q (ReplayFast.packedGroup 6 0xebc1f283ed06062ef402d8b7701e3096c068c0f303f9016e0d980f100ce107c090405987920b045a4404d809a007c07e83c300b60ef41df83e507f21094068810b00b22cda085c3cf16362c5c19382eb0985016e00f80fd07860a9c02d810b17562cdc08683b907f2049c068410d884a0edc319410b803e0f3c1068059801e016207ec02f02960d2c49b8677089610d41b183670382000c0f6814705320a5c16c878309d1038e1e180fd01c60e341e9812d0546042c5a28b7d02b22db2085c01707c10426215832905f60eba071c0e3053e038c00b83cf161903f608480a501f9042600f80e302120f3c14f4109802e0832083c00f141103f607e829f07920a2207ecb9f07922e6a07acb8107922e1a071cb9f079e2c52068cbbd079e2c7a04fc34502a9026e0c487fb0309016e5c383cf162501664f883cf141101365b283cf1621007e0958130803b091400f801d0012029406682cb07a60fe4075804d009e0712026c0a500120b740a081d505960fd417483f907ca014c1d880a507a603340268bbd17122de40ac8b50809b0d3405283d3019a03d4178884d060e0c041cb8399009a01a40d3817b0316133c31f8186809b0d340528009000e04fc02684e90b0614745044053814a07540f180498092061c1208dc0809308e46e0401d803e091409781d9003a01640ea82c900920fe41fa805102ce014c16b81b70522089c0c4890f05e20bcc1838337060213ec274405380a20714136844d120a02340114051855604ea027c2cd05b20b5c113881e8093091400f812f03b2007402c81d5054e014c01582c907ca0fe431885510092013c1d8847900a22d045918b4f16962d4402ac5490339014602880550d76042c39a4055821a17d2028c6e30f560424395404f877e1e9c3e2873108e60142024c2c907f21544015863107ea0f8c1df87a70f8a1cc422b8049009e01463728107169e2d2c2a48b50809f00ac0278147059a0b5c2c082270ada13a40c484f905cd012602884d9009a01243db87c30dca197c13e8469020e04d2029c245003e04bc0ec801d00b208ac153809f0136014c21c85d280a70414003822b01fa0b241fc855107ea0f8c0e089050f4e1a7c3e2834d02de08cc2d687b700aa1e3c0298189030e1e740f280e303221cc4167816680a71e9c13d81050e3e16cc08d87310f92014c150815b0cbe178c0ee85ca80ab1364271805b00aa1f0c3e386e50cbe119c13f8134813f016415382c901fa18c404d809f011a0f8c40b846f0361027e34f80e10e61016615380050006029c02c819b01a207440e282d9051e019c02f834d013d034605380d10475066e1d9819a84771e9c1dc87c1021a0c6202cc059161d00765b28b1116ae082400e89f6845712d425e84ad0381076601685a703661bfc63381e903b2169c63381e90dfe06cc016823b045612f4256837d102d08ee25b883f102d08ae16483f503820f8c1a683bf09d205862b3816083b3000c0538db702af13a40338291100d04be00f8245005e0d2c49b867705ca17e41b18367086a04bc10b81c101a20a9c0ab41c1800e070417481d587e221041de41c18cda22e20d8c2bd01ea213450440d1850e0edc1da83030f7e03443d38421067e0e4a0abc15707f2066a097c1b30dfe319c09781618522160a0abcb6516222d5c5928b6702730824093c21f03f1040e592806b801e27da00fc24500d6007a07acbb716e62e0c0ac8b4a81d72d5c06ecb55167a024612d80718eda07f2035c06b012204b403885c907aa02941e0802b0272226c22180dd059e0b5c0b386ac81bb002409c8dc11ba1026e599884d13e5024605283d280d7029404883b100d604b41e9807185e2026c00b8b7d168a2db4038828281230294004838d01ba0efc093842507a60bc4048809b965a0c245994091802e2df45a28b6d04b6043a038c22b173d01ae004802b0272048c08e8dd1055e040a00fc2450712095c00f806b00e20f041dc80050006029c04881d101360f8c1a7847900cd026e0e8809b02c20a9c2608419083a106c075854301e2055c6e140f18a86089463381c1036103ae1bd835b01e203d407581f88363150c29f82230b4606c413a41d1836e06cc0e2cdc304d604ee15681888123026c0b0837b054e1bfc04883e30832107418a839081230a9c1a7847903aa019a038c2a700e20ecc208808d07c611bc23c84770122144c0ea84e8812306d403481d909d101c61bd83bf06fe1ee4053823a80d7007c12b824507120a9c2d3807107820ee40028003014e023404d837900d604ec048826b036e055e14780e59b6e019a048c09b02c2169c07283e30832107420d8090827707440c482b70a0903961a7847908ee019c2b884d9016f140c27f81d10b4101ae046809b06f2169c03582170b2a02da035c08d01360de40b085a7054e04ec1f18419083a106c1c885430c020e4c10d840d07be01ac17b872d01ca1a6a035c2a70e6601ac3e5413b869e11e40f6409b895612b41f1408d896e12f41f14071848a169c00f825707120a9c03883b308220f8c25584b7097611bc23c847708020de404d8023011a085c08ac5950ad502360e2808d0a7a167429b811504ea04ec120818682770d7c1234115836e0a6a046c4ff09b207640344071848a169c00f825707120a9c1df87c1000a000c05386310e6201ac3d3821700e2) (ReplayFast.packedGroup 6 0xf2c42181dc85f7004c035428980260a2217bc00502010b9e0098b5c85cb097c6a542d9801e2952150cca901462f9a11fc21f0eb9078e002823f10820f6a0ebc82f06d6075a026c017054201346348c6518ba078c16442a1802e013462e804d05410b5e16b8bc685170a2c65042d78146307a166cc63014e307a164cc63014a2f1a14dc0a517b5017661e80a71835013614d804d00b90a6e138829b009a005c1648c7902b2312a14dc04d05350b2e62880a517890b2661080a317910abe1a9808a8457300c0518ccc809b01341578309002e0b24369822b04ad0b2600b804d18850abe026881c84a3325c0528bd483bb0f2c178404d83ba01340ac810a809b01341288017040a08ec1e78287850a324c0538c2884a301340ee801704a2096c14380a51b56325a143c25104b636ac5ea425184a202941664109979a0294644404d809a0f2c3ba804d040a0f2c00b83a50156060410a8c990212153417983370646099615e87b88213005c132404d83ba013400b828702120f240adc20705090426647832d067a04240ad8ac4850f3264103828317a2028c6144265809a322a12bcbc3014a30f2122cd27014e32ba0f1c3090da5077600b81e30612077436982448477325c0538c2c83c720740ee82d9079e066c0f140c3818609920eec23b03ba08ec00b801505ae0aba128cbc1020a029c16641dd814a077211dc23b002e094462b423b8476005c11582448477005c00a823a82630f24258404d82620134123c017186904c609880a5014e013400a8017050e2f0c60d8c3304b636a46214131802e01340988c3c83bb005c164404d809a005c12381dd156e095c05380a5183e2f1c1058dad079e317212bc131002e318c0eec247002e0774026820704ae029c39d815915610a561e7828484af091c103801703ba04c4026873b157d091e00b8c69002e07740988247035a325c052825702fd091e00b804d1589077600b82470596005c16c801505ae0a5410383cf00c6077216cc017048b005412242d7814a2f1409a820c85930b2462842cd979e028c61342cb802e04c4628801702620b2600a813516610b0655f80a515550ade24c8162855f2fcc09a8b1885472ecc09a8d568263005c151813118b90a5614a8c4a854704c400b82a190a20bc414fc3c918d1091e00a8c49026a2ca2122c24718ad04c6098824500b904c61228017187e0c2409882f0852f005c55941a382521b920a1c143051e0a5c0d1429b802e0a5609a801516550a4600b8c32851704d459e4289826a2c42143c135164909f609a8b6484ef2b5409a8a9a848b091413e80a3002e09dc0d68db902ba30b213bc04d04ee2ae41158ac484fb09143b0804d000a09c45568aaf07920402138c20504e2076213bc0171581095e1028bd4848b091400b8c57189609461158c52848f04d459b4245802a005c11d8135166e08ac595423b826a2cca11cc207040a2fda119c135163902a608280a884570f243ba4211802a2c8a0f6c0171839078e00b81dd8eea314a085c0110215055e0018005069624dc0d986ff18ce19d40ab41d9840a05f20e8cc5d0383003c535413b802204ea0dfc017189106c600b8c5a83370814031417b8a8e15c42a18d84826b001409a416d831208dc0c2416b83de01f20b3c58509e9013617a80150099057612d819682b72f540668c2c82ab088c0c44135818207243b386d08217005c51a404d8696013203ec185031208dc0c8404d80fa042c09a8011009a029453e404d800a0cc4026807f150229345358c6714fa296c0538dab04b628f209ac011026905060e48c66827f063c0b64135837e04d405280e4826b20640028331009a085403f8c67027604d45478a91143a299405385f906120814522821704b61e8a09dc017144d04d6103879b03f101f603e8017002228a203ec017026a0bc41e4807c826b005c1858309146104c61e48c428227003c4ff410b873600f40854063800a0fea026c003000a044c0318061052e0132097c01718a1042e0858b8a825b0f2c179411380060014332811300c1048661c80fd801e293a07dc017002228b207ac4ab096e0dda075cc73001e29f2072c011002e28ba071c3cf05e502fe0088a0c80fb004451a40678572058a02ec017186d01360a3805d08e6199200fc4ab096a0ff200ec01d03fe042c11a801f009a03ec10a80cd00ce0fe410882cd044e061c0c5817d01d5019e18183bd060e26e202cc34f05d10086597800f1401007e0718021003e00ac02c80e303fe07845d982851761007e07a80e300ce007c02d80cd05b603f2033c003042a016c05f81b701c9008611a802f00ce008403e40678cee0d2c01780030c2a016c0db806681c708d407181ff042a033409040e381c61bfa095c7d505dd027e017809f05d20d8c198412794060f24504412196aa2cf41418b56821b0d9c04f410b803a07fc096839b02fa062c0c387e316f903ee1e9821480bf05d40bc805e81eb37d410a402186960b6414a81b7004103ce20883e281c70a2c108405b846a0842029c16b01f501360528214803b00741e1815d01c6013402983c302ba038c026838d04a2016c079815d01c601341e1838d04a20f245a482c101e903f602d805981ea0164079cbb317562d3c215878b0c3a2eca02dc009005e052c1a589370cee0d8c1b3842501ea01645d98b4f166e))))) (q (q (q (ReplayFast.packedGroup 6 0x41e00980f717560a945ae40ef820e0fb4077824904b60c740098154863b0c746a443ed820e01ac6c5801317320fb44138d42820f004c083841501de096c1da4415820e01ac205c0911a85041e035810701de09240aac51508560c9c37f833d153d041e5cc810180660552077c42b022203bc1d7406b8202004c08381d700d5041e00982a503ae041a080c40d006a003c08083c9150905560e480c102aa102a207c2a5177903de0e480c1006603da206c0130225102e36b81c907c21c8a0ebc03503ad0bf61aa83ab05fa0bac1924403801a28fa065c0c101950fee0488c5687db1454124882c87c308940e7818887bf003c51f43db884a19da1dcc01114490ed60078a5c85270a4c0fe43b394da003c62f43a996b6004c61c4393801a285a17cc2f907550e4600b8c608647003c53d41678646059c2b9438f87420c7a1c5c00d14a10e260078a0a870f141c284858b0b1217da1c0c4b309820ffc36f437f944a003459342658026099218ec42b06390dc60078a6686cb003c523414f829e04421adc23315cd0a2e103828a81db07f40768110869f0f2442642f78792078216bc4ef0ac5054e16984bb05b609bc0a942c9812230ca15fca23001a2c92158c00d146d0a7e12e8070852b0d3c630428b82fe0afc0fd428986d62124216428784c21762142c0c9118d0a0e1a9869084fb0f1c1e285f684ef004c620425796aa004c6194251801a28ca122c00f10dd08ee0e580f6842b0f2c38d41e3801e2a520d1cc1d123e30c20cdc2b10b4904c661e801316bd02a612e8ce88133096c12f8cfc80bb013404c805d0152066c5e580a3184632141e482f7026231f20cdcc7f014a2f2a0abc2091a2d050e542800d173d02a602e8099009a3204055805d0132013461c8c8501760a5202ec09900ba02a416b805d013202a4164829f02860bdc630414380ba026405482c9026231a205ac00d14dd02a602e809918d231941e783650132017461a4063801a28b202ec09900c6017405482a5185a028c5ea40a98132018c02e8bc30146306a02ec1dd00ba081405483cf00c6026414340a980c6026411d405d83ba018c04c805c80c702a40a1806308560ea2031c157028602d404c815900c60b2a0abc143015204c405a809904ad050e05a80a90f1a026412840b58286096c6d480b50287055c152814282af026462b819b028702640a183cf041236b46198ab30d2a1bfa0a1c099188502a6054814307920bdc0a180991876018c1038283189d050e04c8c8f06c204d459b40a98152026412882a504ad02a6054825b1b5202a405ac25b01320f7462140a9816a02ac1d280a8816b026405a8c57079e0824619828518a502d6122827704120f3c0558105000a066c0ab8215028602d40f181a315b509de04c819b1885091604c8c4f033630ea09ac00d146903c60068a2281cf32540528bd2816b0bcc1788337060e0dfc0394099813203c41b880a5016a2f7c67c8ced079e039a05ac371014a03c414480f1016a04d41ad40b581320dc405380f1016a004c14540b5813203c405a83cf041236b40098277026a007205ac0f1002609f204cc09901e20dc405280a717b202445f0409986e2029c078804d0132329c0488d00813303c404c80b5048a02441c0409987020dc405380f1041207ec0fc825b0436087c0c38cb107f20c0c04c8542870303c40078a4a86ff0edc181437780262db21b8c0f1016a0d360078a5080b30d3402c42a184160a8219fc00f151103c619f80f106ee003c1b88a7286ef0ddc052833f001e284a1bcc00f14d90dde05a833f001e29c21b8c3cf06cb082c142433f854a03c2150c3cf1b59099600789f881e303c41324233867a04aa078c27101e20a8411980a501222fda119c2a1002602941388232857b063c0ec42a38bc21832150c0b51af603c405a801301220a8a0c0c37106ca0ba20adc3050d560d9c39240fd889e19da078c181016a029c0518c1304e235ea068c013169d02d607e80b501e203441e481311956213451c40fd81a203c409880b501a20a940078a3a81a3004c15e82a1016a03c438d835301fa056c06885cd198d0af6026837285430ddc1e480b501e2004c07e815b01a209960078a7681a303440c0c00f1489056e3c68cba81fb04d45a787e7067a03a600e8aa481a3096c068861c816b028c05a80e901fa056c0ee8be082b7028c376800f01ce028c50740fd816a013407e40e9814602d40268d1703ba2faa05ac15b001e02d438d80e9054a060419b826504160af2132c0a31425060619f80f081d3028c0ee8a1c816b03c40ad80a3074a060405a82f3066e01341d6832304c902d6051804d181635c410280b501d20eaa132c215017609920adc0a307920f2c0078a1c824f113c19940f182b6004c093837916ba34841e48d03026a33cc1d581dd01e20a821bcc15b0026049c1bc81e107920f2c6a88d791822028c0488cda86f70a945d54379826a2dfc5d58063840e018a073c209016a039c0fc412785ee0d841d2800f024d056e02683791a1e35a40268d890792056c6c3437985ee0dde02683c906e7003c5424361800a075a1adc01316ad0d3e0098b7e8693003c5374345801e27ea0b5c38106e6074c3c0878502d616d219fc3ab07ca18b4182410d866a04341994331801e281218cc0131695075e05681d6862b0dac05687d683bb) (ReplayFast.packedGroup 6 0x2bc035802b015e01ac09483eb12e104a603685df0665046e00c806d01de02bc03980c10892106c45b88a7017301ac456406f817201ba01fc17502ee1a0c0bc81770d2600fc32440b982f205cc0ba80b90d8600fc32d40b982f205cc0ba804500861932036c24502f205d420e80c1003601a4057800f109e218c430833d035a01b2058c0351021023e007886680df05e40b981750e421adc020865480db02bc0b9817709a101860578017037221aa017c0af015a10ca015c0ad1159006605c84c105be05d416d84bb05c60b4c136802b005e084c1f1801900c201b40478969121a23344b1825f00dd023e0ba817704d6023c49588df02521bd433f80b10dc5023e135808f08862322047c175058e238c037c129079e1bd2036c175132e254c48c88d1041209ac09486e280c30064015817902ea0184447895305ba2462030c0190832130425d802f07c60b6c16f821300560b4c136811b00da00d40568061029e2262030c17902ea01a40308317034e1964037808f0615046e0bc81751192220c47188cb00d2069c047406d815e05e40ba838100d2069c007830b10c6023c42e4019898212ec01783e305b60b7c109802b02a601b4169826d003212cc0b981750236086418f82ab083e220c44c888f029f227c223888a805f00ac0a9806d05b60b4c1368019096605cc0ba84bb005e046c10c831f0556107c1c0402f80560b6c169826d0832083c017889f1116222412e814f003100be0bc8175005e1942107c20f005505760d6815c841f106405782db05a609b416180af04d6083c00982c7118602b414242c7815e00642128177011e043c08880e1008a1a9a015c15305b60b4c13680af12da00ac1638418805700642128219005625d46f3888c82a7017416d82df02a6029410982d304da00641db80a7015e05cc0bb896d132e254c468826b04120d020a9c2db05a609b426082df0976054c1ec84210146084c02e899712a626744c588d104ba0f3421e444784ba110e1e7843d84121e9a219c0171305109e00b89a28847004c457442180ba25b220fc01b015e107c00988aa883f02bc20f80131185107e0bc817504ba106c45788b5067a1e443338660870302bc009888085bb01a40d3815c829f06640dd8425015e05e40b9814f110200d404142c7802622b4056801712e10b0e00988ab015a005c4ac4285802e26d2135c25b04ba24ca057c0af120103260d6819480bf05e40ba805e815f02bc45180c903fe23bc13588e7050a07ea135c26b019202bc45188ef01460b7412487de850b096c06088ec84d70b6c06482df042508660b9817500720b1c08e40c9884209ac06488f110b60bcc19e821911f109ae478817502ee0f0c1e78284819305e40ba88870052032405688f504d6017e03084e500bd09ae478826b10b5032606488c711e20f3c0bc81750182006c16142dd82e605d4018811a843302b410c40c9898205d425d8177019200241ec80a505b90c5e01e84c1098a19ba163c44b089e01b2015c42502f205cc0ba82db05a600ac08d826d089e006c4ba8da700d109ae26084c505ea0c5c323402585b60b4c224801904d60b1c012431f80620092163c2db05a600e401d826a80db054c0b9817505b60b4c036826d0072046a0a9c4b302a508f61ae81bd08f9086600888f48373003c47a40af801a216a036c4b305b612ec169826d08a20062012c17302ea0b6c16980a70a5a1ab200dc2db05c606e4272801b02f205d400286a480370b1c27282e305b606e401e84c105be05e40ba84c5097605dc2aa806d00c200240c8831f07c6086400d80af1286274c43a88db04160f3c34f80250b6102be16f82db043205d40bb831310c221e442b838104161f1426785b080db069c17182db03720b1c0008029084605d40bb80af117201b420f80d680db274c26082df02f205cc16d84bb07c6086446d820b079e1cc4036865e815f0b8c16d81b9058e00040148423098205d42628177015e0f0c06b823d063e0b7c16d82190982155417181910702003443c4381879e215c0c783130eca14643bc423d917a0f3c45040af858e0b8c16d81b9005600a4219841909c612cc26284bb047a0c041be80af0702114c08a40af8832138c25982e306020c0c03e835307f202bc2b584250652091612288f8847b08f417844239152004c47442c789ca0b8c16d81b9058e00a421188ae883f130425d817f083e0f8a211c01311e10b1e0bc817500c200241634419896612ec22b8418858f2344433893b09820b7c0ba82db09760b8c0bb899707c608640c8898f0416063c2d840b982f205cc05c82c70843216c00688a2858f05e40b980b900260b1a20fc1ff05b91076345841b801a004c42d441980320b6c169826c861721f40078906847b08f443a830b134d105e20d83bc83cb061c0f28188882b07bc05043ed84c2097465142b3882211dc17442ab805600bc22b41a585660aac0d241498292262446b83cf139105260a488cf079a26520a4c3c90796237206dc0d501b611e40a4436f8076068215bc083056e021a0c6c47b0291056e1b78596824f06340be410d88da104424582e8803b00f400e4077890e01da04fc02b013d041e0ad86fc81df00e409340658696019433b409f813e111c086409f821a10f404f406b802e01ac077878d020e0244679831d854a35420aac09116dd)) (q (ReplayFast.packedGroup 6 0x37da131ccbd197632d41a3820706bd06ae3ae853319d224c449a8cbd0a9614d4095858f0b1a0ce430c85fd0be6183c218832909de06640ca81ab04c508f6664823d16810e66521800f184d0e5e1ae847d030206ec6338aca85670acc6534395802e30b21c0c3c9195d00fe26a8397007e15aa0f6c1ed196d0dfe19e82f286d333041b0c017183d0d4619e832c868730c448f8c1e81a70cf4069832686070d0c1814347830a061c0dd821b08fa1e1c3ae43458012367a0f9c18b030a061c0dd821b03e50d0e1328300868329040078c2485cb28e40078c1a8567005c60d42ad967a004c60d4299802e301a139c35514e909961f8806c8487097c59f422f84c209cc1058cc6831b27f40098a2881430a640c6405783de0e7402b80a08337066c69782e5196d066e117819b04c235d2117ccc104ba33620cdc25f04b6352a05bc571033615aa039c77b00e60d8c15640af84ca0dfa022c0b7015e0da412182b3008a0cd401c822f07ca0d04610801316850d062168b97002631ea159c0b7045e0f941d78369084a0acc197433380260ac2159c33706d223fa05bc369008a0c041978307066e0bbc1594045815e011401c80b7045e122c22a84b706d2205418042b3816e0aca0adc3f507e2056a156c43f05590ace6398243056602de0578369060208bc20983f907ea056c1978435016e00ba0adc347068600ba05bc39f016d02be1b48301045e104c0ad8449088a10ec01780af07fd0cc66818ca91a3a01ac61d4297852e2adc00789e682c7086c0b1413f862604fc426431f8146009218bc29705d90c2e14b8aed05db005c55b4297852e27bc0078ac4852f0a5c3b18297040e0b7e10d8258852f0a5c56b8adf01462b6416f802505ee2b6a16fc3e505be2b5c56c8adf05ee2acc56d82e900aa2b82174c0a303410b8e1e482f885bf0b441528adc85a32a440078c98811700c404542b785a20ada16eca83001a2e6a169c2471a010b3e00682ce856f07bc15b42cf868a2ca2163c331166509061208800858706240b6807d05a2089a0c8c2cf032108ae5b6820980263132051c20901460b8c02e801318f1082616f80a305c601740098c3682f7003451440eb802631ba051c2e9014e017407582c705d20b0c11582dd01460b4c02e8d0b04121f841e6854d03f6200c10d83ab0f66148c290842504920f942ba817a85d303dc163805d19de329404882dc858f0b7413882c704e20b4c051805d041f083c610422b85ba0ba41b0805d04560bb4666422b80ba0ba41b081051ac208ac138805d1a0d0ba602e804d1a0a017402682e91996028c169827105b90ba617482dc858f017416382e906c20bb607b80911a6d0ba602e804d012203dc69a42c780ba013416380f71a6a05646bf42c78f1a0b1c052805d01ee024469c42e380ba2d6402e8b9305bf0a9416ec05d18ba01740e042db801e27f2169c05d17f60b1e02e82c317c630141558a148587017463a800f14fd0ace0098b8e855b10d401742ab840e09a20b1c5491356189a070c2b502c5036607080d915c6097c5754285954606b45af40c38aba030c2bd4269831e05f2112c0a30449058623881608427084c4ab40ad84d202b213cc00503a6022a0abc413074200ba05dc1571ae202ec68040f9853a03e20abc157040a081c605415782ae2f920cdc4950335089621c83d70775088e11282230055090e01a8044810b01740034067810a019c0434089806e022400341f183e2090a13ac13b1ad509ae103851e84d312bc25e83fc812f18046df8097082e17b2122c03500bd08d611a802a847727e40098a248433126404082ec8427005c475407f873201fa108ca0313e627ec03589f4841f003c51e41e7802e08420e6c3df1845071e0098b8a8373000c0d0c3f9004903e613c81f501f217c4131407f80fe079a0c0c35d14e905e601d805e811300dc482844d012a09a40448122828b34441038d8e81af051406b4025804a0f020a3c449077d0306060814708e615ba0bbc1f1046e00aa0bac5950a0105ce1378217055a068206ccacd01b22b4a0adc369065e0d1c1a184d7060a0c040ad8413005d023e01b808e82a7113c1348570829f0e6420a414b84b609746754137802e3162094c6ed1a12349c1e78be882372f741028cc6821b30441028d78820f041c102820b1af9041e60a820717fd038e60082071831038606c8aef04b62b4a06cc26104ba2b3a060c47b0532051a05cc0b3149629541048a0e816702cc53b820b142502ce1038205143902be1ca839f0d01006600c82b2815b0064086409f8032027a02cc01900b1023e00c823a80df006409b406d80320602030c019020d017e00c81cc808b00640a5404380321f5a020c01901b100fe00c8440805f0064174402b803209d2012c019060a123435583bd03aa071a00dc0351121006600c8061015a107200cc01b0056006419b80e3004a02ca015c0af001e21e2012c4bb098a00641a8800900be00a420e401b811e02ba00cc0af0032108c00c802f003202bc0bc817502ee106c45780c1003601a4012888f01c200fc0158041008a1912015c17902ea05dc01f867b0086190a012c01902f205d4034806f111d00660578013003201b407780af004a229c056889c804b046c00c806d015e00ac01a8025017222da015c0af003201b42fc802b116e02b4213402b80da) (q (ReplayFast.packedGroup 6 0x1f9406b829f164d035e5bd80a18ec22aa203ac0210142310405180a10042001c00c81a10e2a1f7410b80d71836097c186807519f5035e6598cfd01320c32050c02104a2008400380190146068438a87dd0fca085c05080d7185e097c62c81fd04361ddc0d68ac681af01d40b08c1c80eb161c12f81fd043606240dd890f08fa0ae415d80750e9902860508cbd0ec22b4a050cc5b04b60c32010c0070032004c0108b690146068438a87dd01422d9a010c013000e0064051802081ab09c4590402183421c543ee87e5004202845538b79018f06b438640a1843e0a7c12181fc80432efc5bd882716a5001e003801d00b5001e00e8007052a029400e83a5004209c40844021802609c458b40078042007400c8007052a00dc00a80a1003a0a9464740a1834200740098baf175a018612f882c80b70b9c61d4021803a008402d8c3b003a064455e405b803a0b9c00e801301422a82010c0a30032001c0168021003a3244627829f18c1008600e801316fe2ebc14f8b6e8033028c0108449028e1bf444980188053112417480a300c2051c00cc3f5016e00640148363065d0086051801d00b60082050c76116dd016e00e811f03ca04cc00a8013157a31846388c3b00b62f341028dad079e323a02dc133004a0fc40d080f90092035c06380b70142160402d80d483cb047c00e8013157a30ec0c8c761189d061e1f18477016d047e051811e82ab07940c38191121d047e003802d023e08c400a801d044e004c0aa8b7e844f31840488c4e80ab34ec69f80551a81083e0078c3483cf03340e6c233052d06961198ab481d3081c401401d85d207340a081a503ce0c7c1f280e900aa2e5400e8233154d03a60518b9301a603a20dec1bd019107ce1fd82a5059107c62a48587017a07cc1f2890310d9079e59281d5854a2cda0e6c2c7036705040d2c00d002606920d5cc9d054a311a0d2ca23054a28d20d1cd99101e34aa093c57b024e23ea0cec01305b503fe2d680fe815b0ec4056417b814607520bbc3050d560df425686de81e3004c078417387122cea0b6c01302f5059e217828682c70b6c595416184ba0c320adc2fb057d038e4098a28808f04141d28281040e08140718d83008e033458540e3840a038a0a9cb57002630d20a0c2cf13f6004c5134133814e022208dc00f14b1045602e8d3881df10946d140d9801208c2061c38d108e1882023c1ad067a379c0bf804705e60bbc22c8207040604cc20382a307a102a6077809509ce054a04ecb5b008a2d8a019c677069624dc37f8c670366159c154402982b61bf200fc6d70da200cc11b81a5044d005610780290682007c00a809d03ce02a43c0821b06c2005c0d140298052027408081e6803f0274014801503ce0bd41d283e1018616543c081d30f0a1414280837502ee160408a845303e2007c30040c3868202a606c82e319c9027600a82e5013a02a415280c281530bdc6634029802a00a411780a90022291a06cc35505fa0be41d3832881530fa43af8394805300a40e680a902d903461e5884c80970d7402540c3948a003c61640a9802a030c1a082f702560cf402e8cc715a20a0408d80091b3e03446164029802a3294653838103c100561cc8015005202a400b8011144102a6174809d99820a9466b402985d20aca00ac399035600a41a08161002a32fc668880f184100561a0802902c20274054834101b2005415280f710110056660832d002a0cf45a08141159d036607b87fe81530da40548017183a30c40b281bb058502a6611819b10590276014809d014602a41a040d1901e0342054c0d3052e00b40d986ff009e05ca04ec0a3068200a40b08163004a034c1f2809d056e0a5c00e8167043606240dd80d9198e04fc51d409d804a0f941a0816b015202720b4c2f1060e0c0a0b1ccc319c6058c0b48cb901ee06720b1c20719bd05866528cab19660acc0b08ca101ee2cf41cb8cad05c219cc657818b02c5058665183ed105a306a014c0290355030e6698ce10186339a07cc4371049030e09f8a4680530d04014819301ee058465f8ca5199e33445a18549040e03e46d581f9100609ac665829d08c609fc1ab80c3065107a61af82e082c303dc051816101a60c2c00e801508050586051802503aa0fd406982970b4e06cc63386ff07a601640f484e90afe0584162419d863230a2014c029041d05b666882a5197d03e6051802518420f9402a8cbe805300a415980f9054a0da207cc39519ad00a61a080a3004a0f940ce82b7005205ac16181bb0146155c0698199052e065400e81a902ce086c07c825882cf004c11e4029814600941fa83e502da06ec0f48029013b33746158cc500aa3392014c0a303aa034c0cc812b052e09240ca8337034e13a42bf802f005210940b340298652099c1a9801d0052027403340f983ea245448880f882db028c01283e5031205b410d8835044e098c028857301a6109414b82670536007215bccb91976307402a8cb48537061401482b700f9098e66e862719c908f66148627185906766558caf183615240ce8ca2845f005c610416984ba05a412c41ab86ca30ba06cc19904ba33a44078c308153036413183430356203c054882c83570364095833b1992331c0d5834707ca062c01281190535036613187610436061c0c4818b037605f40cc80d903ea332411e822f0052) (ReplayFast.packedGroup 6 0xf4c06d409581ae007c05a80d906421e3400a800d011e2e443d08177034e0f9404a8e09172d03661528a8081af035c06c81cc81af036406b80f300e701cc155876115e503ce06b800f1895036605a80d901ae0c84079878d002a033415281dd000e0a7c0388281182e0924125825303ea07840958201078e0f1419c82eb020e063c3d084d3035216b460c81490bee0f9c30d40f3816a0c843c68015019a007206cc0b506421e3400a80cd054a09c460240d781ae036415280db82560cf44f740d994b61d844f440d7816a0c843c68015019a035606a81dd054a287206ac271142903261528bb2816b032405e8193000e02d402e88328193001c05e80f71406001c0098a2e817b001c05e8c3d000e0d3405ec0c9017a035400382a50ec22c2206ac0cd000e0a941388c128193001c08a80b4817b02f419080c58122005205ec00714be003c62840b5816a02f406280c901aa03dc003800f1661035600380f7140503260068007046627b2062c007018a032407b8b5e8193001c1c540c587a60314138800701ee2c62062c00d07a6001c060c271143502f60038a5f06b6001c67a800d16e20d141388bf2816b001c53e8d39001a03dc5c740938efe1d8a03ac33d05e60c9c192845908fe024c218830f06221dc2039c76115e101b61528b9280cf0cc4683400785d2001a017c02f188d017e524800f186501560cc832903760aba010c2d91885001e003801f0041013e12e825b18610126298851703ed011e079857f016d00ae053889b089a241409180cf08f203ca010c00703ae001c0b5802b00422292015c00702d6008401581e3193500ae0108047000e05ac0158c8d18ee08cc56180cd188209c45e9402b8042011c003816b0056012410f891f03450126003816b020a087c0fe824900cd011e003816b0042011c62a80911855011e010802b000e05ac00a825b105a078a015c00702d6356c1528cf6804b311c0648ac880430084012802b18d631b463281f118d100ae0158021004a0a7c0d5402b8042009462c8c5b18a607c462b40299496284c08c8a768043008402a8021004a017c01481c1000e13ac161804f0376070c0e7859f005608a412083230b0e11f41a983050602205c27883e507e20c1c1c78383017a1d7417882ef0442102423083490b5e0d640ca819904f6077c07f85f702e2192a014c11b004300940108029008e009414f800f1531011e02f804680530dc4012802102f600a2023c21f123e011c69282a51b2d011e023802f801e295a014c007043e00bc014875d07ca0c14112806c805335743b18cfc8043008400381d70029009602484eb004200a41d2807318c231741668c1f004a113448283f103ce061a039c04909d60084014800700ea00c4053889b089a24146f183f1030e03640678123049201cc03881a5189501ce0398c3a8093008402484eb00ea226c1f880071bc6241422680a7006213ac0c380cf0586048c0dd83a280eb00a400a40678052001c00a8031014e226c22689051bc6048c1f880cf030d01260108049196a34b469989050786213452c404986e2087c2758029004207f41248007002a00c4053844d120a378c09183c3019e11e40b4804880c7161c36c402180be0084031809118ba31946348c35027e289a031c05f004207cc624405f83ae001a017c21f03f208e45ef87e119f10086031802f00c6209c02f802100c6209c191406386e2008408d8061001e29a202fc167069101560078a788043028c010404999de2fb41388d2c80430124010802f801e024453c402180920084003802507ea0414275802f0586013c0e781c50b4a0304413857300aa109414b8de7069100be0108007004a0fd41f2810509d600bc161804f039e07142d280c100a901261b880210092046a02ac3f507e2001c02c856d0afe138c181815700d1012610f81f9001e02e2017c02f009234346b3815d15e9012614b882719fe35940628bfa8043041400380a501f20d14012826506060fc41fa815700ce00040248020805f015469640218586013c0e181cf046a036a00ec2390501001e00e8007008a00845bf80450169008600e8007008a00841748bad165e087c022801d16ba1d8c5d540218026001c006801d008a28b2003c1410042018c59a8007037200840318003000200745d4805f1772087c5dd802f123e2dd2017c01d005e2ea2031c8d30043001c0318021164a06e45b3821f0006000400e8b5d00be2da4416891f0492097c5aa8b3d0082010c2258219024900860318007004201d406a81b91671035606a8347031605f41038b3681ab000c000805f167501d600e8b2e804301d40318007004206e42074021843e0084001800100be00bc06b800901a901d60318007003a06e45d6880f1755018e0038063002601d408f81b91889047e0a38161023e30ca0a3c0030002017c62340758026007461d4063800e000c0318013037201d40a38151005f010c1b18367005d05460b08c58828f0d1c0c5817d040e058462b811f80820a0c0214075800e018c00980030002017c1584063802600740314073989e09c43b08bcd00122af2017c02507e201cc237802e8043000c3ae83e5004900661028150800f001c00c815301461c543f28021153a1d845b54021802631243b08ab68033008403a8b2500ea00840038019023e09c4106411f8e2a)))) (q (q (ReplayFast.packedGroup 6 0xc46f180b7082215fc05683e2806b006c010800701fa006c0108035014e005401c80f7014a001c1d2804904b607ec1028299021101266aa8d5300c2313a01cc0210036001c02840358042006c01a800701f900d600d80210072032c3c087850436062c02481d903f2081c6a88c11068a00d2024c0071a42343c6918d1f10da0c24683403981ee006c01080070072350c6aa8d5300fe353a01cc01b0042001c0288049068a001c01c825d07ba28640088c068073001c01c40498036008400380510072031c55e8b0115ee0364582403981ba363201acd97018e2c0a00dc021006e012401a80210036029c03b805e8037013c0248021000e03dc01c80770202001c08a8007003603fc02e80c30416021c13085cf017a0d1417640c382fa062c0c281bb06360d8205ec0110165021e5ed83450ec22b3a03bc04f054a0122027c049006a008403b80a7009e017e02f81c905aa0dbc14681a704de1e6406f405f800e006c0808007022a001c05380ff027601766b7819b0bb2173c212867715d9013e01080770092006c07b80a7014a001c02780f9029607ec102805e809f013c053805c809f029c0528007074a013c12e85cf105a07ec10280e7010e0b02027c04f016b20b40fd820517ad01de010800700ee04746b8407781ee01240108039000e01dc0918d4680ef02441388bdd0ec20d145684039889600e2024c01b0042001c40c82d31a2a346401780a5048a346c03b804901ee33c2024c58704ba05942b081bb0f36012203fc0d9189d01de40c8d1680a32064687401b8036014202ec0a5000e0e9402e81ed0032097c41682ca80bb2fe441b8c5a804301dc0eb80b500ee03dc0eb802100fe017403982f714ee003c634405d817a075c02e82f71af1017602e82a503ba30441a28761160501fe010807700fe01cc0e840bd863a34c203fc07703ae358403b81d700420a94545800f191d008603b81d702d620e403f805d00420a5c1a280bc80430dfc1e48020817b00bc06a407781ee028c03b4081906e313203bc07704ea01dc41e80810179022e0d381b5036e088c3bb408181ca01de03b83b3027601de040808b002a030c2158107023e01dc6a38db51a6901de215825b021e1f9c2e6861d075a1194202825b022205640cc89ad01da01da08fc42b1a2e36d468240c38102022c00a81070815022e083811f01160a946a3408b823e01c4140808b049207fc06180ba820f041c40c40c19b56173c5814081824209d409080c1028a020441e40c1824220f40608345025e20c4103817f035a2c1c13489ec81830044060412182421ac409281291a5e357c3b08aed14da00245fe83cb109a35b2094c6b10116002405d8280824b04ec08381208247004453241219032047e5278d051a260d3c68b411d802229da08dc01704e22f5a027c19b002e013a08bcd95104e321a079c01701e503e609b8d4881c3005c62a401b83a61e0400d836d0656045c38180e0816b02d407c40e381ee038a08cc09119e104560df8d2e80a30144358410b94ba1e246a24107854a042a041c18901360ad4041408b854a351c3b08afa810700c40458083029e061202fc05f181904066b9801718d503fe0358d7481fb0e446b440f9867e322205ac0b514e2003c63140f384e22f12071c017077103760088a8c81b7074c16140bd854a363a058c017002228da043c3db0bb1015e00b8011146500e601a803900ae0cd2028c03506da074c02880b081030a046b5406b802229ea02fc011143d016e0c2807d03de021a02bc15f0102026a028c08700ae061201cc125023a0a3c028826c806f028c122402f80d6017c0a9805f01c600bc01c805b016a0c8405e835d0b9a005401b838501f102f606d89f680b700e402f802f00b600ec01980f88073038c01c805f0179036e5888b5901a22d8205ec0b500ce027e00680bc80cf2d6417b8b648073017c017805b00ce00e407e80f880cf019c51c80911491019e00680dc80bf017c07181d700ce027c05eca4d05ee295204fc1d700ce04a400781e1186d01fe17b8d20805f2064017806f800e0482035c00701c5012e16b85d6805f012c0a9804b0262012c01780f116b201960358b24805f00bc156804b80be012c071802f00ca0c5400a825f0525019e05a8d1c80cb038c0328067017a3472033c02f00ca038c00a878d00cd01960258065053e33d2032c0e3009600bc1448ca501b62f62025cd29005e32cc071878d03ae3492017c05f01c6019401780b500de03dc03f804b13ed01fe214800d16b219ac588406f94ae03dc0068b6880cb03cc0328be71a3a07746834065805e00dc07b804100de01fc07c809f096a019207cc00b010a20ea079c02f1032293c07b8820805f00bc02fc20f149500be02f829f005d038e40c812081b70dac10a40cf8612033a06cc3ef047d033e6d1842501b1011e1e08047077d02b61df83c1019e0f5405640d993720efa06aca53001e3102056c0ad0802125c08e4095918a281a039c0d5016a02540ee82a500e6003c5ea409581aa01cc0078271179101ce05a832100e61e340f3801480e7035405a8095001e0c843c68015019a01cc07181011895035605a80d5064202d43c68015019a0a9406d8a8081af0f241bf4095816a025415281dd00ba035c00f80d9001a2c741e9812b067a2a9206cc0b5012a0a9402e80d701aa) (ReplayFast.packedGroup 6 0xa7c0048005000602441388b53164203340504009800a000c14f8332800b000c0028009008a002c503804511c1002e036800b054a2dda005c0070192010c1a9804103760a940b9800b176e0034189818f02e205bc013400b90a600345024005801600640018004801b0a040f0820104060f1c1e284f309ea16bc1c34005801e00340228095000a0a2c168400580860d4c02081bb054a0a04100820309e613d42d785090a0e2a5c2c4858b031a07841e383c504fa014c0b880788007050400180050037044c59640058026000e05180050006040c004c07306f5000e00280030036001c5af8bb3003a1f940048271163100760038b5f050a024a00dc00500ce0014001801b0fca0024153828080370a943b08aa4800b03c4001800500170034039801a800b001c00580050715003e00382a5001a2a3a005c09f000b003400287e5001202e41404005808a064c002821b0ec62a4c0de89ee800b05540c440038282002c0028003010a058c0028003010a05b2005c00b04ae0ea400780f116220f4c54d801d16ba2d640038b5f01ae2d9200ec00716be2d6405480651679003e00380ab005e003c5af8b59013a2d745b1808f002a10ac6da8b64801f003c0e5867305c2086c0fe8249033e07ac03e400f815600bc13b400b8016003c00e4019801a08ea005c019001e1c54019800a8033003c00c801f00460a9458e4023800e01cc5008b8d174a03445d3401f801e0a0400680b280370a945454019801e006401280288033006400780290036217c01686288027004c011401b8052007c00d833d025a0b7200fc01f0542050a014c3931629009601d8628803303ac5c5400f815e00640128029033a00c40548013001e0842018c01306f500a60ea82a502690096039840d165a008e0068a2a803f04cc0bc801480330064003822b000e05e400dcb99002631f200cc019000e008c00d801f000e07a41038c8480472db40038208803f001c00d8b2d19060604637401b800e034c0e340198032001c626800707a62aea00cc0070032004c54f401987a6001c1bb40118276028c0718019004200dc06280210022006400f8819006e02240118025068a03ec00b801a804b008404480f2804700846f180190062008c1a2802b049220640cb81ad062d008e01080110032226c1fb83f300621134482801f006e001c01283e3011a016407a813d0046016c03d808b00d10096010800b1bc5007e0e981750b2a0134282809707e600fa00dcc4b18aa09cc55a401981c60a7c0584011814603dc0108007003e00445368021000e007c0088d2f007a35b2008c01f037e007c12380190f0a062c4918297068a004401440198042007c00d8019048e00941a2804701de22ca012c8b305da09cc4918a6b031e358a00fc021003e1e140c587810436009400d8321000e00d400a811902fa081c6d98d46803f009401080190036001c024803900360c8400c801f018901261908021000e33c402480c4804b00943c2818b00360c8401a8015009605f410380910245012e0488290806b007c00c402580ae006c19080210032007c00a881906aa00441948425008e0d140128a61019e296a012c15904b6065c0d689ee803f01440104019803e008400c80070766006c1908021006a029c00a8019004a074c3c0809b056a09e41a985d700d500d600c8021000e00d46978d6d14da00f601080071a02063c134892315da0d1405d4025804a01aa01ac019027500962178da31165006600f803500360c840108007004a02940538015003200f46a4808117dd00f601e81d30f021e1404d818b056a09e41a985d703b22fe201ec1b105fe038200cc02500360c8401080a7002a0014003801904b6045c2178111029a015200cc03500360c8401080a7002a096c05283a5003216ec3c0401984b6005c01e82ff0032039a01ec0b5193d009606d801b006a0084012803d000e00e66a2803915ca012c69a4039800e0d1401c404b800e0cf4085403980722fba01ec01b0042001c0128321006a013c01e8015033606642e781fb040a0174217804a80bb001c02e404f800e364c12e80c707ba017a01ec03500360084003803d04ba031c1ee804f068a30344168bca809f00840038afd105a2aea01ec105000e0e946c889b71366360403a8aff068a2a1c15e8c0e804b006c01a8025036200f46ac8d3d06a22ba41a28a63057a2fd201ec021000e084c1aa8061007a0d14027820507ba07640bf81f9049e09540c5822d03b606bc10d85e70306373c0dd85af09e5018600b8c5318960d4455a402580360c840628035002e009412e80c707ba01841a280be80c300444f2405f98120d1457c405d95fe0d14607404f80222842012c017006a046c1a280830376009201cc2bd14b900d600d83210042001c01a80a5014e00bc00a87d901961e0404c85ba806b03dc06d801b0642008400388190fb2346468d8cf1007200d400a403984ba018a01ac021005e0d140038d1b0b7e020a00dc021000e006c07e80f70072008400d8035014e0054052804f1aa635445f88139189d013e12d80a51b5604340fd40358042006c01a803900ba013c00a405d804200d4028c0db0091013e0038557009e354c4ae82131a9a3544103876301d236ac434829d043a118c1268126809f096c6d581fb040a03041a28c108093001c44d8905089a)) (q (ReplayFast.packedGroup 2 0xed4002400b802e00160058007074a00140018019157600446378a2b1796320442683cf19090066003800d0ec23132009c0a31bc100460518344800b002c002400f98c6001c62f4001800200aa006c0f70005002e0088002801300840014005987a001c61c400383660e6c0ad80030036004c001c141000a) (q (ReplayFast.packedGroup 1 0x343b0800d002e097412d8249000a08140018011006e005400080128023001c57f8011181d005e038800c800b001c002837305be1d8a006c007001a) (ReplayFast.packedGroup 0 0x90016001c00083a506f2003a000c00b00de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20168 : (runProg 6 (evenMask 217) (s20168,get4 s20168 0) p20168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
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
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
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
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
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
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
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
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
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
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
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
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h53 h57 h68 h75 h83 h89 h114 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u118 (R u114 (R u113 Z2549 113) 114) 118)
  have u122 := (R u118 (R u114 (R u113 Z2553 113) 114) 118)
  have u98 := (R u118 (R u114 (R u113 Z2554 113) 114) 118)
  have u82 := (R u118 (R u114 (R u113 Z2555 113) 114) 118)
  have u54 := (R u118 Z2734 118)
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
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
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
  have good : Claims4 f s20168 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5750,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1309,(R Z6740 u68 68),Z1309,Z1309⟩,⟨(R Z2240 u75 75),(R Z7247 u89 89),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3620⟩,⟨⟨Z346,Z6030,Z346,Z346⟩,⟨(R u32 Z1531 32),(R (R (R Z6845 u68 68) u98 98) u122 122),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2404 48),(R (R Z7364 u75 75) u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z4911⟩,⟨⟨(R (R Z616 u68 68) u75 75),(R (R Z6282 u75 75) u122 122),(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z7012,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z7513 u82 82) u89 89),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z5152⟩,⟨⟨(R u83 Z967 83),(R Z6532 u89 89),(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z2029,(R Z7121 u89 89),Z2029,Z2029⟩,⟨(R u118 Z3193 118),(R Z7740 u98 98),(R u118 Z3193 118),(R u118 Z3193 118)⟩,Z5410⟩⟩,⟨⟨⟨Z159,Z5815,Z159,Z159⟩,⟨Z1379,(R (R Z6764 u68 68) u75 75),Z1379,Z1379⟩,⟨(R u112 Z2286 112),(R (R Z7297 u75 75) u98 98),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3830⟩,⟨⟨(R Z405 u68 68),Z6102,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u32 Z1575 32),Z6893,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2461 48),(R Z7399 u82 82),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z4985⟩,⟨⟨Z668,Z6318,Z668,Z668⟩,⟨Z1871,Z7052,Z1871,Z1871⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R Z7543 u82 82) u122 122),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,Z5213⟩,⟨⟨(R (R Z1091 u81 81) u117 117),Z6572,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R u112 Z2074 112),Z7143,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3260,Z5597⟩⟩,⟨⟨⟨Z262,Z5867,Z262,Z262⟩,⟨(R u96 Z1456 96),(R Z6785 u68 68),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2333,(R (R Z7316 u75 75) u82 82),Z2333,Z2333⟩,Z3886⟩,⟨⟨Z492,Z6164,Z492,Z492⟩,⟨(R u32 Z1628 32),(R (R Z6926 u75 75) u116 116),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2483 112),(R Z7435 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z5063⟩,⟨⟨Z715,(R Z6376 u82 82),Z715,Z715⟩,⟨(R Z1948 u54 54),(R Z7071 u89 89),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7650 u98 98),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,Z5260⟩,⟨⟨(R u83 Z1175 83),(R Z6620 u122 122),(R u83 Z1175 83),(R u83 Z1175 83)⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z7173 u75 75),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3339,Z5633⟩⟩,⟨⟨⟨Z295,(R (R Z5974 u68 68) u82 82),Z295,Z295⟩,⟨Z1486,(R (R Z6823 u68 68) u116 116),Z1486,Z1486⟩,⟨(R u48 Z2359 48),(R (R Z7345 u75 75) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z4850⟩,⟨⟨(R u3 Z517 3),(R Z6224 u122 122),(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u96 Z1654 96),(R Z6957 u82 82),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u118 (R u114 Z2777 114) 118),(R Z7477 u116 116),(R u118 (R u114 Z2777 114) 118),(R u118 (R u114 Z2777 114) 118)⟩,Z5110⟩,⟨⟨(R Z772 u75 75),(R Z6472 u116 116),(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1999,(R (R Z7089 u82 82) u116 116),Z1999,Z1999⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R Z7689 u89 89) u98 98),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩,Z5311⟩,⟨⟨(R u32 Z1218 32),(R Z6708 u122 122),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2187 u98 98) u122 122),(R (R Z7204 u82 82) u89 89),(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,Z3458,Z5684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5767,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1317,(R (R Z6745 u68 68) u122 122),Z1317,Z1317⟩,⟨(R u48 Z2254 48),Z7261,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3684⟩,⟨⟨(R Z351 u67 67),Z6042,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1535 32),(R Z6856 u68 68),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2411 48),(R Z7370 u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z4926⟩,⟨⟨Z622,(R Z6292 u75 75),Z622,Z622⟩,⟨Z1821,(R Z7019 u122 122),Z1821,Z1821⟩,⟨Z2847,(R (R Z7524 u82 82) u98 98),Z2847,Z2847⟩,Z5178⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R Z6541 u98 98),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R u48 Z2039 48),(R Z7126 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3225,(R Z7773 u122 122),Z3225,Z3225⟩,Z5415⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5830,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1413,(R (R (R Z6769 u68 68) u75 75) u98 98),Z1413,Z1413⟩,⟨Z2312,(R (R Z7301 u75 75) u116 116),Z2312,Z2312⟩,Z3859⟩,⟨⟨(R (R Z455 u75 75) u89 89),(R Z6114 u82 82),(R (R Z455 u75 75) u89 89),(R (R Z455 u75 75) u89 89)⟩,⟨(R u32 Z1582 32),Z6900,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2471 48),(R Z7403 u82 82),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z5007⟩,⟨⟨Z676,Z6334,Z676,Z676⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R Z7057 u75 75) u89 89),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z3006,(R Z7551 u82 82),Z3006,Z3006⟩,Z5235⟩,⟨⟨Z1096,(R Z6580 u116 116),Z1096,Z1096⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z7148,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,(R u48 (R u32 Z3274 32) 48),Z5602⟩⟩,⟨⟨⟨Z276,Z5872,Z276,Z276⟩,⟨Z1466,(R (R Z6794 u68 68) u82 82),Z1466,Z1466⟩,⟨Z2338,(R (R Z7332 u75 75) u89 89),Z2338,Z2338⟩,Z4742⟩,⟨⟨Z499,Z6174,Z499,Z499⟩,⟨(R u32 Z1636 32),(R Z6931 u75 75),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2645,(R Z7443 u89 89),Z2645,Z2645⟩,Z5068⟩,⟨⟨Z721,(R (R Z6392 u82 82) u122 122),Z721,Z721⟩,⟨Z1959,Z7075,Z1959,Z1959⟩,⟨Z3054,Z7658,Z3054,Z3054⟩,Z5265⟩,⟨⟨(R u83 Z1186 83),(R Z6641 u122 122),(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨Z2144,(R (R Z7178 u75 75) u98 98),Z2144,Z2144⟩,Z3395,Z5637⟩⟩,⟨⟨⟨Z299,(R (R Z5992 u68 68) u98 98),Z299,Z299⟩,⟨Z1512,(R Z6828 u68 68),Z1512,Z1512⟩,⟨(R u48 Z2363 48),(R (R (R Z7350 u75 75) u89 89) u122 122),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z4861⟩,⟨⟨(R u3 Z521 3),(R (R Z6238 u75 75) u82 82),(R u3 Z521 3),(R u3 Z521 3)⟩,⟨(R u96 Z1658 96),Z6978,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z7487 u122 122),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z5122⟩,⟨⟨Z777,Z6490,Z777,Z777⟩,⟨Z2015,(R Z7094 u82 82),Z2015,Z2015⟩,⟨Z3147,(R Z7697 u89 89),Z3147,Z3147⟩,Z5346⟩,⟨⟨(R u96 Z1236 96),(R (R Z6721 u68 68) u98 98),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2203,(R Z7208 u82 82),Z2203,Z2203⟩,Z3533,Z5712⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z5784,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨(R (R (R Z1355 u82 82) u89 89) u122 122),(R Z6752 u68 68),(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122)⟩,⟨(R u112 Z2269 112),(R Z7269 u122 122),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3758⟩,⟨⟨Z366,(R Z6064 u98 98),Z366,Z366⟩,⟨(R u96 Z1549 96),(R (R (R Z6871 u68 68) u116 116) u122 122),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2431 112),(R Z7376 u75 75),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z4942⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),(R Z6305 u89 89),(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1832,(R Z7039 u82 82),Z1832,Z1832⟩,⟨(R u118 Z2870 118),(R Z7532 u82 82),(R u118 Z2870 118),(R u118 Z2870 118)⟩,Z5186⟩,⟨⟨(R (R (R Z1041 u68 68) u82 82) u116 116),(R (R Z6548 u98 98) u116 116),(R (R (R Z1041 u68 68) u82 82) u116 116),(R (R (R Z1041 u68 68) u82 82) u116 116)⟩,⟨(R u48 Z2050 48),(R (R Z7131 u98 98) u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3234,(R Z7786 u116 116),Z3234,Z3234⟩,Z5455⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5849,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1426 32),(R (R (R Z6773 u68 68) u75 75) u116 116),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2318,(R Z7306 u75 75),Z2318,Z2318⟩,Z3874⟩,⟨⟨Z475,(R Z6132 u98 98),Z475,Z475⟩,⟨(R u96 Z1602 96),(R Z6917 u75 75),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2475 112),(R Z7409 u82 82),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z5055⟩,⟨⟨Z680,Z6345,Z680,Z680⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z7061 u75 75),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7635 u89 89),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,Z5240⟩,⟨⟨(R u118 Z1130 118),Z6596,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z2110,(R Z7152 u116 116),Z2110,Z2110⟩,(R u112 (R u96 Z3300 96) 112),Z5611⟩⟩,⟨⟨⟨Z283,(R Z5956 u68 68),Z283,Z283⟩,⟨Z1476,(R (R Z6799 u68 68) u82 82),Z1476,Z1476⟩,⟨Z2342,(R Z7336 u75 75),Z2342,Z2342⟩,Z4758⟩,⟨⟨Z504,(R Z6194 u98 98),Z504,Z504⟩,⟨(R u96 Z1645 96),(R Z6943 u122 122),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R Z7450 u98 98) u122 122),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z5072⟩,⟨⟨Z736,(R Z6452 u89 89),Z736,Z736⟩,⟨(R Z1972 u98 98),Z7080,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z3099 u116 116) u122 122),(R Z7664 u122 122),(R (R Z3099 u116 116) u122 122),(R (R Z3099 u116 116) u122 122)⟩,Z5280⟩,⟨⟨(R u83 Z1192 83),(R Z6660 u116 116),(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z2159,(R (R Z7182 u75 75) u116 116),Z2159,Z2159⟩,Z3434,Z5642⟩⟩,⟨⟨⟨Z308,(R Z6000 u68 68),Z308,Z308⟩,⟨Z1516,(R (R Z6832 u68 68) u89 89),Z1516,Z1516⟩,⟨(R u112 Z2377 112),(R (R Z7354 u75 75) u98 98),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z4878⟩,⟨⟨Z531,(R (R Z6254 u75 75) u98 98),Z531,Z531⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R Z6995 u98 98) u116 116),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z7503 u82 82),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,Z5139⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6498 u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2021,Z7111,Z2021,Z2021⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z7702 u89 89) u122 122),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩,Z5369⟩,⟨⟨(R u96 Z1245 96),(R Z6731 u68 68),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2217,Z7230,Z2217,Z2217⟩,Z3591,Z5727⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z5788,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨(R (R Z1359 u82 82) u122 122),(R Z6756 u68 68),(R (R Z1359 u82 82) u122 122),(R (R Z1359 u82 82) u122 122)⟩,⟨(R u112 Z2279 112),(R Z7291 u122 122),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3762⟩,⟨⟨Z378,(R Z6090 u122 122),Z378,Z378⟩,⟨(R u96 Z1561 96),(R Z6883 u68 68),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2436 112),(R (R (R Z7385 u75 75) u116 116) u122 122),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z4980⟩,⟨⟨Z663,(R Z6310 u98 98),Z663,Z663⟩,⟨(R (R (R Z1867 u68 68) u98 98) u116 116),Z7046,(R (R (R Z1867 u68 68) u98 98) u116 116),(R (R (R Z1867 u68 68) u98 98) u116 116)⟩,⟨Z2962,(R Z7537 u82 82),Z2962,Z2962⟩,Z5197⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R Z6560 u98 98) u122 122),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u112 Z2065 112),Z7137,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3252,(R Z7850 u122 122),Z3252,Z3252⟩,Z5583⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5862,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1445 96),(R (R Z6779 u68 68) u82 82),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2328,(R (R Z7311 u75 75) u82 82),Z2328,Z2328⟩,Z3878⟩,⟨⟨Z486,(R Z6146 u116 116),Z486,Z486⟩,⟨(R u96 Z1606 96),(R (R Z6922 u75 75) u98 98),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2479 112),(R Z7428 u116 116),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z5059⟩,⟨⟨Z702,(R Z6356 u82 82),Z702,Z702⟩,⟨Z1925,(R Z7066 u75 75),Z1925,Z1925⟩,⟨Z3032,(R Z7645 u98 98),Z3032,Z3032⟩,Z5247⟩,⟨⟨(R Z1142 u82 82),Z6600,(R Z1142 u82 82),(R Z1142 u82 82)⟩,⟨(R (R Z2130 u97 97) u121 121),Z7168,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3331,Z5625⟩⟩,⟨⟨⟨Z287,(R Z5964 u68 68),Z287,Z287⟩,⟨Z1482,(R (R Z6818 u68 68) u89 89),Z1482,Z1482⟩,⟨(R u48 Z2349 48),(R Z7341 u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z4774⟩,⟨⟨Z508,Z6208,Z508,Z508⟩,⟨(R u96 Z1649 96),(R Z6950 u82 82),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u118 (R u114 Z2773 114) 118),Z7460,(R u118 (R u114 Z2773 114) 118),(R u118 (R u114 Z2773 114) 118)⟩,Z5091⟩,⟨⟨Z740,Z6458,Z740,Z740⟩,⟨Z1991,(R (R Z7085 u82 82) u98 98),Z1991,Z1991⟩,⟨Z3108,(R Z7674 u116 116),Z3108,Z3108⟩,Z5304⟩,⟨⟨(R u32 Z1210 32),(R Z6692 u122 122),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2183 u98 98) u122 122),(R Z7188 u82 82),(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,Z3452,Z5652⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u135 135),(R (R Z6018 u68 68) u122 122),(R (R Z324 u5 5) u135 135),(R (R Z324 u5 5) u135 135)⟩,⟨(R u32 Z1520 32),(R (R Z6837 u68 68) u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2387 112),(R (R (R Z7359 u75 75) u98 98) u122 122),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z4904⟩,⟨⟨Z590,(R Z6262 u75 75),Z590,Z590⟩,⟨(R u3 Z1774 3),Z7005,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨Z2822,(R (R Z7509 u82 82) u122 122),Z2822,Z2822⟩,Z5144⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6508 u89 89),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2025,Z7116,Z2025,Z2025⟩,⟨Z3181,(R (R Z7709 u89 89) u122 122),Z3181,Z3181⟩,Z5379⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R Z6736 u68 68),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2229,Z7237,Z2229,Z2229⟩,Z3615,Z5745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5751,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1312,(R Z6741 u68 68),Z1312,Z1312⟩,⟨Z2242,(R Z7249 u98 98),Z2242,Z2242⟩,Z3675⟩,⟨⟨(R Z347 u67 67),Z6034,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1532 32),(R Z6849 u68 68),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2405 48),(R Z7366 u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z4912⟩,⟨⟨(R Z617 u68 68),(R (R Z6284 u75 75) u122 122),(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z7013 u122 122),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R Z7514 u82 82) u89 89),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z5160⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),(R Z6534 u98 98),(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z2030,(R (R Z7122 u89 89) u116 116),Z2030,Z2030⟩,⟨(R Z3207 u122 122),(R (R Z7767 u98 98) u122 122),(R Z3207 u122 122),(R Z3207 u122 122)⟩,Z5411⟩⟩,⟨⟨⟨Z160,Z5816,Z160,Z160⟩,⟨(R u83 Z1395 83),(R (R (R Z6765 u68 68) u75 75) u82 82),(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R u112 Z2287 112),(R Z7298 u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3831⟩,⟨⟨(R u65 Z437 65),(R Z6106 u75 75),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1576 32),Z6894,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2462 48),(R (R Z7400 u82 82) u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z4988⟩,⟨⟨Z669,Z6322,Z669,Z669⟩,⟨Z1873,(R Z7053 u75 75),Z1873,Z1873⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z7544 u82 82),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,Z5217⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z6574,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R u112 Z2076 112),Z7144,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3261,Z5598⟩⟩,⟨⟨⟨Z263,Z5869,Z263,Z263⟩,⟨(R u96 Z1457 96),(R Z6786 u68 68),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2334,(R (R (R Z7317 u75 75) u82 82) u122 122),Z2334,Z2334⟩,Z4733⟩,⟨⟨Z495,Z6166,Z495,Z495⟩,⟨(R u32 Z1629 32),(R Z6928 u75 75),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2484 112),(R (R Z7438 u89 89) u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z5064⟩,⟨⟨Z718,(R (R Z6378 u82 82) u116 116),Z718,Z718⟩,⟨(R u118 Z1953 118),(R Z7072 u98 98),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R (R Z3049 u115 115) u121 121),Z7652,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,Z5261⟩,⟨⟨(R u83 Z1180 83),Z6624,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z2136,(R (R Z7174 u75 75) u82 82),Z2136,Z2136⟩,Z3341,Z5634⟩⟩,⟨⟨⟨Z296,(R Z5982 u68 68),Z296,Z296⟩,⟨Z1489,(R Z6825 u68 68),Z1489,Z1489⟩,⟨(R u48 Z2360 48),(R (R Z7346 u75 75) u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z4854⟩,⟨⟨Z518,Z6230,Z518,Z518⟩,⟨(R u96 Z1655 96),(R Z6971 u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u118 (R u114 Z2778 114) 118),(R Z7478 u116 116),(R u118 (R u114 Z2778 114) 118),(R u118 (R u114 Z2778 114) 118)⟩,Z5116⟩,⟨⟨(R Z773 u75 75),(R Z6482 u122 122),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z2004,(R Z7091 u82 82),Z2004,Z2004⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z7691 u89 89) u98 98) u116 116),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,Z5312⟩,⟨⟨(R u32 Z1221 32),Z6712,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2188 u98 98) u122 122),(R (R Z7205 u82 82) u98 98),(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,Z3460,Z5704⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z87 u68 68) u82 82) u98 98),Z5771,(R (R (R Z87 u68 68) u82 82) u98 98),(R (R (R Z87 u68 68) u82 82) u98 98)⟩,⟨Z1327,(R Z6747 u68 68),Z1327,Z1327⟩,⟨(R u48 Z2255 48),(R Z7262 u122 122),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3710⟩,⟨⟨(R Z352 u67 67),Z6054,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1546 96),(R (R Z6860 u68 68) u122 122),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2428 112),(R (R Z7371 u75 75) u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z4927⟩,⟨⟨Z628,(R Z6294 u82 82),Z628,Z628⟩,⟨Z1822,(R Z7035 u122 122),Z1822,Z1822⟩,⟨(R Z2864 u54 54),(R (R (R Z7528 u82 82) u98 98) u122 122),(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z5183⟩,⟨⟨Z989,(R Z6542 u98 98),Z989,Z989⟩,⟨(R u48 Z2045 48),(R Z7128 u98 98),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3226,Z7774,Z3226,Z3226⟩,Z5416⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5831,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1414 32),(R (R Z6770 u68 68) u75 75),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2313,(R Z7303 u75 75),Z2313,Z2313⟩,Z3861⟩,⟨⟨Z459,Z6122,Z459,Z459⟩,⟨(R u96 Z1599 96),(R Z6901 u75 75),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2472 112),(R (R Z7405 u82 82) u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z5014⟩,⟨⟨Z677,(R Z6338 u122 122),Z677,Z677⟩,⟨Z1899,(R (R Z7058 u75 75) u98 98),Z1899,Z1899⟩,⟨Z3009,(R Z7563 u82 82),Z3009,Z3009⟩,Z5236⟩,⟨⟨Z1100,Z6588,Z1100,Z1100⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z7149 u122 122),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,(R u48 (R u32 Z3280 32) 48),Z5603⟩⟩,⟨⟨⟨Z277,Z5879,Z277,Z277⟩,⟨Z1471,(R (R (R Z6795 u68 68) u82 82) u89 89),Z1471,Z1471⟩,⟨Z2339,(R (R Z7333 u75 75) u98 98),Z2339,Z2339⟩,Z4750⟩,⟨⟨Z500,Z6186,Z500,Z500⟩,⟨(R u32 Z1642 32),(R Z6932 u82 82),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2646,(R Z7444 u98 98),Z2646,Z2646⟩,Z5069⟩,⟨⟨Z723,(R Z6396 u82 82),Z723,Z723⟩,⟨(R u118 Z1960 118),(R Z7076 u116 116),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z3055,Z7659,Z3055,Z3055⟩,Z5266⟩,⟨⟨(R u83 Z1187 83),(R Z6644 u122 122),(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨Z2145,(R Z7179 u75 75),Z2145,Z2145⟩,Z3397,Z5638⟩⟩,⟨⟨⟨Z300,(R Z5994 u68 68),Z300,Z300⟩,⟨(R Z1513 u89 89),(R (R (R Z6829 u68 68) u89 89) u98 98),(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u48 Z2364 48),(R (R Z7351 u75 75) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z4862⟩,⟨⟨Z522,(R Z6245 u75 75),Z522,Z522⟩,⟨Z1723,Z6981,Z1723,Z1723⟩,⟨Z2787,Z7488,Z2787,Z2787⟩,Z5127⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6492,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2016,(R Z7107 u89 89),Z2016,Z2016⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7698 u89 89),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩,Z5349⟩,⟨⟨(R u96 Z1238 96),(R Z6722 u68 68),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2204,(R (R Z7212 u82 82) u122 122),Z2204,Z2204⟩,Z3534,Z5713⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5785,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R (R Z1356 u89 89) u122 122),(R (R Z6753 u68 68) u89 89),(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨(R u112 Z2273 112),(R Z7275 u122 122),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3759⟩,⟨⟨Z372,Z6068,Z372,Z372⟩,⟨(R u96 Z1556 96),(R (R Z6878 u68 68) u122 122),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2432 112),(R (R Z7377 u75 75) u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z4957⟩,⟨⟨Z651,(R Z6306 u89 89),Z651,Z651⟩,⟨Z1834,(R Z7042 u89 89),Z1834,Z1834⟩,⟨(R Z2891 u116 116),(R (R Z7533 u82 82) u116 116),(R Z2891 u116 116),(R Z2891 u116 116)⟩,Z5189⟩,⟨⟨Z1042,(R Z6556 u98 98),Z1042,Z1042⟩,⟨(R u112 Z2058 112),(R (R Z7134 u98 98) u122 122),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3235,Z7793,Z3235,Z3235⟩,Z5459⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5852,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 Z1432 32),(R (R Z6775 u68 68) u75 75),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2320,(R (R Z7308 u75 75) u82 82),Z2320,Z2320⟩,Z3875⟩,⟨⟨Z478,Z6136,Z478,Z478⟩,⟨(R u96 Z1603 96),(R (R Z6918 u75 75) u82 82),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2476 112),(R Z7410 u82 82),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z5056⟩,⟨⟨Z694,Z6346,Z694,Z694⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R Z7062 u75 75) u116 116),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R Z7637 u89 89) u116 116),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,Z5241⟩,⟨⟨(R u118 Z1131 118),Z6597,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2113,(R Z7155 u122 122),Z2113,Z2113⟩,(R u112 (R u96 Z3306 96) 112),Z5614⟩⟩,⟨⟨⟨Z284,(R Z5957 u68 68),Z284,Z284⟩,⟨Z1477,(R (R Z6802 u68 68) u82 82),Z1477,Z1477⟩,⟨Z2343,(R (R Z7337 u75 75) u116 116),Z2343,Z2343⟩,Z4763⟩,⟨⟨Z505,Z6200,Z505,Z505⟩,⟨(R u96 Z1646 96),Z6945,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z7451 u98 98),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z5075⟩,⟨⟨Z737,(R Z6454 u98 98),Z737,Z737⟩,⟨Z1977,Z7081,Z1977,Z1977⟩,⟨(R Z3101 u122 122),Z7665,(R Z3101 u122 122),(R Z3101 u122 122)⟩,Z5287⟩,⟨⟨(R u83 Z1193 83),(R (R Z6662 u116 116) u122 122),(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z2162,(R Z7184 u75 75),Z2162,Z2162⟩,Z3437,Z5647⟩⟩,⟨⟨⟨Z309,(R Z6004 u68 68),Z309,Z309⟩,⟨(R Z1517 u89 89),(R (R (R Z6833 u68 68) u89 89) u116 116),(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u112 Z2378 112),(R (R Z7355 u75 75) u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z4900⟩,⟨⟨(R u3 Z532 3),(R (R Z6256 u75 75) u98 98),(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R Z6998 u98 98) u122 122),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7504 u82 82),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z5140⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6500 u89 89),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2022,(R Z7112 u116 116),Z2022,Z2022⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7703 u89 89),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩,Z5370⟩,⟨⟨(R u96 Z1247 96),(R (R Z6732 u68 68) u75 75),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2218,Z7231,Z2218,Z2218⟩,Z3595,Z5733⟩⟩⟩,⟨⟨⟨⟨(R u3 Z147 3),Z5791,(R u3 Z147 3),(R u3 Z147 3)⟩,⟨Z1360,(R Z6757 u68 68),Z1360,Z1360⟩,⟨(R u112 Z2280 112),(R (R Z7293 u75 75) u82 82),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3763⟩,⟨⟨Z379,(R Z6092 u122 122),Z379,Z379⟩,⟨Z1570,(R Z6887 u82 82),Z1570,Z1570⟩,⟨(R u112 Z2437 112),(R Z7393 u75 75),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z4981⟩,⟨⟨Z665,(R Z6312 u98 98),Z665,Z665⟩,⟨(R (R (R Z1868 u68 68) u98 98) u116 116),(R Z7047 u116 116),(R (R (R Z1868 u68 68) u98 98) u116 116),(R (R (R Z1868 u68 68) u98 98) u116 116)⟩,⟨Z2965,(R Z7538 u82 82),Z2965,Z2965⟩,Z5198⟩,⟨⟨Z1070,(R Z6564 u98 98),Z1070,Z1070⟩,⟨(R u112 Z2067 112),Z7138,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3254,Z5586⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5864,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 Z1446 96),(R (R Z6782 u68 68) u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2329,(R (R Z7312 u75 75) u82 82),Z2329,Z2329⟩,Z3879⟩,⟨⟨Z488,Z6156,Z488,Z488⟩,⟨(R u96 Z1607 96),(R Z6923 u75 75),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2480 112),(R Z7431 u122 122),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z5060⟩,⟨⟨Z705,(R (R Z6362 u82 82) u98 98),Z705,Z705⟩,⟨Z1929,(R Z7067 u75 75),Z1929,Z1929⟩,⟨Z3035,(R (R Z7646 u98 98) u116 116),Z3035,Z3035⟩,Z5248⟩,⟨⟨Z1148,Z6604,Z1148,Z1148⟩,⟨(R Z2131 u97 97),Z7169,(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3333,Z5626⟩⟩,⟨⟨⟨Z290,(R (R Z5966 u68 68) u75 75),Z290,Z290⟩,⟨Z1483,(R (R Z6819 u68 68) u98 98),Z1483,Z1483⟩,⟨(R u48 Z2350 48),(R Z7342 u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z4775⟩,⟨⟨Z509,(R Z6210 u116 116),Z509,Z509⟩,⟨(R u96 Z1650 96),(R Z6952 u82 82),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u118 Z2774 118),(R Z7465 u122 122),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z5097⟩,⟨⟨Z748,Z6460,Z748,Z748⟩,⟨Z1992,(R Z7086 u82 82),Z1992,Z1992⟩,⟨Z3109,(R Z7682 u122 122),Z3109,Z3109⟩,Z5305⟩,⟨⟨(R u32 Z1212 32),Z6696,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2184 u98 98),(R Z7191 u89 89),(R Z2184 u98 98),(R Z2184 u98 98)⟩,Z3454,Z5658⟩⟩,⟨⟨⟨Z334,(R (R Z6020 u68 68) u122 122),Z334,Z334⟩,⟨(R u32 Z1521 32),(R (R Z6838 u68 68) u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2390 112),(R (R Z7361 u75 75) u98 98),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z4906⟩,⟨⟨Z591,(R Z6268 u75 75),Z591,Z591⟩,⟨(R u3 Z1783 3),(R Z7006 u122 122),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨Z2823,(R Z7510 u82 82),Z2823,Z2823⟩,Z5145⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R Z6520 u89 89),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z2026,Z7117,Z2026,Z2026⟩,⟨(R Z3182 u54 54),(R (R Z7715 u89 89) u122 122),(R Z3182 u54 54),(R Z3182 u54 54)⟩,Z5380⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R Z6737 u68 68) u89 89),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2236,(R (R Z7238 u89 89) u98 98),Z2236,Z2236⟩,Z3617,Z5746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5752,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1315,(R (R Z6742 u68 68) u116 116),Z1315,Z1315⟩,⟨(R u48 Z2243 48),(R (R Z7254 u98 98) u122 122),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3677⟩,⟨⟨(R Z348 u67 67),Z6036,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1533 32),(R (R Z6853 u68 68) u122 122),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2407 48),(R (R Z7367 u75 75) u122 122),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z4916⟩,⟨⟨Z618,(R Z6288 u75 75),Z618,Z618⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z7014,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R Z7522 u82 82) u98 98),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z5167⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R Z6536 u98 98),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R u48 Z2032 48),(R Z7124 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3211,(R Z7768 u98 98),Z3211,Z3211⟩,Z5413⟩⟩,⟨⟨⟨Z161,Z5825,Z161,Z161⟩,⟨(R u83 Z1404 83),(R (R Z6767 u68 68) u75 75),(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2295,(R Z7299 u75 75),Z2295,Z2295⟩,Z3832⟩,⟨⟨(R u65 Z441 65),(R Z6108 u75 75),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1578 32),(R Z6898 u122 122),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2466 48),(R (R Z7401 u82 82) u98 98),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z4992⟩,⟨⟨Z670,Z6324,Z670,Z670⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R Z7054 u75 75) u82 82),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2999,(R Z7545 u82 82),Z2999,Z2999⟩,Z5225⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z6576,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z2083,Z7145,Z2083,Z2083⟩,Z3262,Z5600⟩⟩,⟨⟨⟨Z267,Z5870,Z267,Z267⟩,⟨(R u96 Z1458 96),(R (R Z6790 u68 68) u122 122),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2335,(R (R Z7318 u75 75) u82 82),Z2335,Z2335⟩,Z4736⟩,⟨⟨Z496,Z6168,Z496,Z496⟩,⟨(R u32 Z1632 32),(R (R Z6929 u75 75) u122 122),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2485 112),(R Z7440 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z5065⟩,⟨⟨Z719,(R (R Z6380 u82 82) u116 116),Z719,Z719⟩,⟨Z1954,Z7073,Z1954,Z1954⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7654 u116 116),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,Z5263⟩,⟨⟨(R u83 Z1181 83),Z6628,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨Z2138,(R Z7176 u75 75),Z2138,Z2138⟩,Z3392,Z5635⟩⟩,⟨⟨⟨Z297,(R Z5984 u68 68),Z297,Z297⟩,⟨Z1490,(R (R Z6826 u68 68) u122 122),Z1490,Z1490⟩,⟨(R u48 Z2361 48),(R (R (R Z7347 u75 75) u89 89) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z4857⟩,⟨⟨Z519,Z6232,Z519,Z519⟩,⟨(R u96 Z1656 96),Z6973,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u118 (R u114 Z2779 114) 118),(R Z7483 u122 122),(R u118 (R u114 Z2779 114) 118),(R u118 (R u114 Z2779 114) 118)⟩,Z5120⟩,⟨⟨Z774,(R Z6484 u122 122),Z774,Z774⟩,⟨Z2010,(R (R Z7092 u82 82) u122 122),Z2010,Z2010⟩,⟨Z3135,(R (R (R Z7694 u89 89) u98 98) u122 122),Z3135,Z3135⟩,Z5342⟩,⟨⟨(R u96 Z1232 96),(R (R Z6715 u68 68) u75 75),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2189,(R Z7206 u82 82),Z2189,Z2189⟩,Z3465,Z5706⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5773,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1330,(R (R Z6748 u68 68) u75 75),Z1330,Z1330⟩,⟨(R u48 Z2260 48),Z7263,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3715⟩,⟨⟨Z354,(R Z6058 u89 89),Z354,Z354⟩,⟨(R u96 Z1547 96),(R Z6862 u68 68),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2429 112),(R Z7373 u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z4932⟩,⟨⟨Z634,Z6302,Z634,Z634⟩,⟨Z1828,(R Z7037 u75 75),Z1828,Z1828⟩,⟨(R Z2866 u54 54),(R (R Z7529 u82 82) u98 98),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z5184⟩,⟨⟨Z1002,(R Z6544 u98 98),Z1002,Z1002⟩,⟨(R u48 Z2047 48),(R Z7129 u98 98),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3228,Z7775,Z3228,Z3228⟩,Z5417⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5834,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u32 Z1418 32),(R (R Z6771 u68 68) u75 75),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2314,(R (R Z7304 u75 75) u122 122),Z2314,Z2314⟩,Z3863⟩,⟨⟨Z471,(R Z6126 u89 89),Z471,Z471⟩,⟨(R u96 Z1600 96),(R Z6907 u98 98),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2473 112),(R Z7407 u82 82),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z5020⟩,⟨⟨Z678,(R Z6340 u122 122),Z678,Z678⟩,⟨Z1906,(R Z7059 u75 75),Z1906,Z1906⟩,⟨Z3018,(R (R Z7633 u89 89) u98 98),Z3018,Z3018⟩,Z5237⟩,⟨⟨Z1101,(R Z6591 u122 122),Z1101,Z1101⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z7150,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,(R u48 (R u32 Z3283 32) 48),Z5605⟩⟩,⟨⟨⟨Z281,(R Z5942 u122 122),Z281,Z281⟩,⟨Z1472,(R (R (R Z6796 u68 68) u82 82) u98 98),Z1472,Z1472⟩,⟨Z2340,(R Z7334 u75 75),Z2340,Z2340⟩,Z4751⟩,⟨⟨Z501,Z6188,Z501,Z501⟩,⟨(R u96 Z1643 96),Z6934,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2647,(R Z7445 u98 98),Z2647,Z2647⟩,Z5070⟩,⟨⟨Z724,(R Z6400 u82 82),Z724,Z724⟩,⟨(R u118 Z1966 118),Z7078,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z3075,(R Z7661 u116 116),Z3075,Z3075⟩,Z5267⟩,⟨⟨Z1190,Z6648,Z1190,Z1190⟩,⟨Z2146,(R Z7180 u75 75),Z2146,Z2146⟩,Z3399,Z5640⟩⟩,⟨⟨⟨(R u3 Z305 3),(R Z5996 u68 68),(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R Z1514 u89 89),(R (R Z6830 u68 68) u89 89),(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u112 Z2375 112),(R (R Z7352 u75 75) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z4863⟩,⟨⟨(R u3 Z529 3),(R Z6246 u75 75),(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R Z6983 u89 89),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨Z2795,(R (R Z7501 u82 82) u89 89),Z2795,Z2795⟩,Z5128⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6494 u89 89) u98 98),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2019,Z7109,Z2019,Z2019⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R Z7699 u89 89) u116 116),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩,Z5363⟩,⟨⟨(R u96 Z1241 96),(R Z6724 u68 68),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2205,(R Z7228 u98 98),Z2205,Z2205⟩,Z3536,Z5714⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5786,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R (R (R Z1357 u82 82) u89 89) u122 122),(R (R Z6754 u68 68) u98 98),(R (R (R Z1357 u82 82) u89 89) u122 122),(R (R (R Z1357 u82 82) u89 89) u122 122)⟩,⟨(R u112 Z2274 112),(R (R Z7280 u116 116) u122 122),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3760⟩,⟨⟨Z374,Z6070,Z374,Z374⟩,⟨(R u96 Z1557 96),(R Z6879 u68 68),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2433 112),(R Z7379 u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z4969⟩,⟨⟨Z654,(R Z6307 u89 89),Z654,Z654⟩,⟨(R (R Z1865 u98 98) u116 116),Z7044,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨Z2958,(R Z7535 u82 82),Z2958,Z2958⟩,Z5191⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R Z6557 u98 98) u122 122),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u112 Z2061 112),(R Z7135 u98 98),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3248,Z7796,Z3248,Z3248⟩,Z5483⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5859,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1440 96),(R (R (R Z6776 u68 68) u75 75) u122 122),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2326,(R (R (R Z7309 u75 75) u82 82) u89 89),Z2326,Z2326⟩,Z3876⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z6138,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1604 96),(R Z6920 u75 75),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2477 112),(R Z7423 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z5057⟩,⟨⟨Z695,Z6347,Z695,Z695⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z7064 u75 75),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z7643 u98 98),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,Z5242⟩,⟨⟨(R u118 Z1137 118),Z6598,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2116,(R Z7159 u116 116),Z2116,Z2116⟩,(R u112 (R u96 Z3309 96) 112),Z5616⟩⟩,⟨⟨⟨Z285,(R Z5958 u68 68),Z285,Z285⟩,⟨Z1479,(R (R (R Z6803 u68 68) u82 82) u122 122),Z1479,Z1479⟩,⟨Z2344,(R Z7339 u75 75),Z2344,Z2344⟩,Z4769⟩,⟨⟨Z506,Z6204,Z506,Z506⟩,⟨(R u96 Z1647 96),(R Z6947 u82 82),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u118 (R u114 Z2771 114) 118),(R Z7455 u116 116),(R u118 (R u114 Z2771 114) 118),(R u118 (R u114 Z2771 114) 118)⟩,Z5077⟩,⟨⟨Z738,(R Z6456 u98 98),Z738,Z738⟩,⟨Z1989,(R Z7083 u82 82),Z1989,Z1989⟩,⟨(R (R Z3104 u116 116) u122 122),Z7666,(R (R Z3104 u116 116) u122 122),(R (R Z3104 u116 116) u122 122)⟩,Z5298⟩,⟨⟨Z1198,(R (R Z6664 u116 116) u122 122),Z1198,Z1198⟩,⟨Z2166,(R (R Z7185 u75 75) u122 122),Z2166,Z2166⟩,Z3439,Z5649⟩⟩,⟨⟨⟨(R u3 Z318 3),(R (R Z6006 u68 68) u116 116),(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R Z1518 u89 89),(R (R Z6835 u68 68) u89 89),(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R u112 Z2385 112),(R (R (R Z7356 u75 75) u98 98) u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z4902⟩,⟨⟨Z567,(R Z6258 u75 75),Z567,Z567⟩,⟨Z1765,(R Z6999 u98 98),Z1765,Z1765⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z7505 u82 82),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,Z5141⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6502 u89 89),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z2023,Z7114,Z2023,Z2023⟩,⟨Z3158,(R Z7704 u89 89),Z3158,Z3158⟩,Z5371⟩,⟨⟨Z1255,(R Z6733 u68 68),Z1255,Z1255⟩,⟨Z2226,Z7234,Z2226,Z2226⟩,Z3596,Z5743⟩⟩⟩,⟨⟨⟨⟨(R u3 Z150 3),Z5801,(R u3 Z150 3),(R u3 Z150 3)⟩,⟨Z1364,(R (R Z6761 u68 68) u122 122),Z1364,Z1364⟩,⟨(R u112 Z2281 112),(R Z7295 u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3764⟩,⟨⟨Z383,Z6096,Z383,Z383⟩,⟨(R u32 Z1573 32),(R Z6890 u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2456 48),(R (R Z7396 u75 75) u122 122),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z4983⟩,⟨⟨Z666,Z6314,Z666,Z666⟩,⟨(R (R Z1869 u68 68) u116 116),(R Z7050 u122 122),(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z7539 u82 82),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,Z5203⟩,⟨⟨Z1071,(R Z6566 u98 98),Z1071,Z1071⟩,⟨(R u112 Z2071 112),(R Z7139 u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3255,Z5591⟩⟩,⟨⟨⟨Z247,Z5865,Z247,Z247⟩,⟨(R u96 Z1450 96),(R (R Z6783 u68 68) u98 98),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2330,(R (R Z7313 u75 75) u82 82),Z2330,Z2330⟩,Z3880⟩,⟨⟨Z489,(R Z6158 u122 122),Z489,Z489⟩,⟨(R u96 Z1608 96),(R Z6924 u75 75),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2481 112),Z7433,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z5061⟩,⟨⟨Z706,(R (R Z6364 u82 82) u98 98),Z706,Z706⟩,⟨Z1931,(R Z7068 u82 82),Z1931,Z1931⟩,⟨Z3044,(R Z7648 u98 98),Z3044,Z3044⟩,Z5253⟩,⟨⟨Z1164,(R Z6608 u116 116),Z1164,Z1164⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z7170 u122 122),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3335,Z5629⟩⟩,⟨⟨⟨Z293,(R Z5970 u68 68),Z293,Z293⟩,⟨Z1484,(R Z6820 u68 68),Z1484,Z1484⟩,⟨(R u48 Z2351 48),(R (R (R Z7343 u75 75) u89 89) u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z4779⟩,⟨⟨Z510,(R Z6221 u122 122),Z510,Z510⟩,⟨(R u96 Z1651 96),(R (R Z6953 u82 82) u116 116),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u118 Z2775 118),(R Z7475 u116 116),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z5100⟩,⟨⟨Z749,Z6463,Z749,Z749⟩,⟨Z1993,(R Z7087 u82 82),Z1993,Z1993⟩,⟨Z3115,(R Z7686 u122 122),Z3115,Z3115⟩,Z5306⟩,⟨⟨(R u32 Z1215 32),Z6700,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2185 u122 122),(R Z7199 u122 122),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3455,Z5671⟩⟩,⟨⟨⟨Z335,(R Z6026 u68 68),Z335,Z335⟩,⟨(R u32 Z1522 32),(R (R Z6841 u68 68) u98 98),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2402 48),(R Z7362 u75 75),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z4908⟩,⟨⟨(R (R Z613 u68 68) u75 75),(R (R Z6272 u75 75) u116 116),(R (R Z613 u68 68) u75 75),(R (R Z613 u68 68) u75 75)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z7007,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨Z2833,(R Z7511 u82 82),Z2833,Z2833⟩,Z5146⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R Z6524 u89 89) u122 122),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z2027,(R Z7119 u89 89),Z2027,Z2027⟩,⟨(R Z3184 u54 54),(R (R (R Z7720 u89 89) u116 116) u122 122),(R Z3184 u54 54),(R Z3184 u54 54)⟩,Z5381⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R Z6738 u68 68) u98 98),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R Z2237 u75 75),(R Z7239 u89 89),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3618,Z5748⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z5760,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨Z1316,(R Z6744 u68 68),Z1316,Z1316⟩,⟨(R u48 Z2253 48),Z7257,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3679⟩,⟨⟨(R Z349 u67 67),(R Z6038 u75 75),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1534 32),(R Z6855 u68 68),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2410 48),(R Z7369 u75 75),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z4924⟩,⟨⟨Z621,(R Z6290 u75 75),Z621,Z621⟩,⟨Z1818,(R Z7016 u116 116),Z1818,Z1818⟩,⟨Z2846,(R (R Z7523 u82 82) u98 98),Z2846,Z2846⟩,Z5173⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R Z6540 u98 98),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R u48 Z2035 48),(R (R Z7125 u89 89) u122 122),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3222,(R Z7770 u116 116),Z3222,Z3222⟩,Z5414⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u132 132),Z5827,(R (R Z167 u2 2) u132 132),(R (R Z167 u2 2) u132 132)⟩,⟨(R (R Z1409 u75 75) u89 89),(R (R (R Z6768 u68 68) u75 75) u89 89),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2310,(R Z7300 u75 75),Z2310,Z2310⟩,Z3858⟩,⟨⟨(R u65 Z450 65),Z6110,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1580 32),Z6899,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2468 48),(R Z7402 u82 82),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z5003⟩,⟨⟨Z671,(R Z6326 u116 116),Z671,Z671⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z7056 u75 75),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z3005,(R (R Z7549 u82 82) u122 122),Z3005,Z3005⟩,Z5230⟩,⟨⟨Z1095,(R Z6578 u116 116),Z1095,Z1095⟩,⟨Z2084,(R Z7146 u116 116),Z2084,Z2084⟩,Z3264,Z5601⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5871,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1463,(R Z6791 u68 68),Z1463,Z1463⟩,⟨Z2336,(R (R Z7319 u75 75) u82 82),Z2336,Z2336⟩,Z4741⟩,⟨⟨Z497,(R Z6170 u75 75),Z497,Z497⟩,⟨(R u32 Z1633 32),(R Z6930 u75 75),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2487 112),(R (R Z7441 u89 89) u122 122),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z5067⟩,⟨⟨Z720,(R Z6388 u82 82),Z720,Z720⟩,⟨(R u118 Z1958 118),Z7074,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z3052,(R Z7657 u122 122),Z3052,Z3052⟩,Z5264⟩,⟨⟨(R u83 Z1185 83),Z6640,(R u83 Z1185 83),(R u83 Z1185 83)⟩,⟨Z2141,(R (R Z7177 u75 75) u89 89),Z2141,Z2141⟩,Z3394,Z5636⟩⟩,⟨⟨⟨Z298,(R (R Z5990 u68 68) u98 98),Z298,Z298⟩,⟨Z1501,(R Z6827 u68 68),Z1501,Z1501⟩,⟨(R u48 Z2362 48),(R (R Z7349 u75 75) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z4858⟩,⟨⟨(R u3 Z520 3),(R Z6234 u75 75),(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u96 Z1657 96),Z6975,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u118 Z2780 118),(R Z7486 u122 122),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z5121⟩,⟨⟨(R Z775 u75 75),Z6488,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z2014,(R Z7093 u82 82),Z2014,Z2014⟩,⟨Z3141,(R (R Z7695 u89 89) u98 98),Z3141,Z3141⟩,Z5345⟩,⟨⟨(R u96 Z1235 96),(R (R Z6720 u68 68) u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2201,(R Z7207 u82 82),Z2201,Z2201⟩,Z3528,Z5707⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z5780,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨(R (R Z1354 u82 82) u89 89),(R (R Z6750 u68 68) u82 82),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u48 Z2261 48),Z7264,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3733⟩,⟨⟨Z365,(R Z6062 u98 98),Z365,Z365⟩,⟨(R u96 Z1548 96),(R (R Z6866 u68 68) u122 122),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2430 112),(R (R Z7374 u75 75) u122 122),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z4939⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z6304,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1830,Z7038,Z1830,Z1830⟩,⟨(R u118 Z2869 118),(R Z7531 u82 82),(R u118 Z2869 118),(R u118 Z2869 118)⟩,Z5185⟩,⟨⟨Z1005,(R (R Z6546 u98 98) u116 116),Z1005,Z1005⟩,⟨(R u48 Z2048 48),(R Z7130 u98 98),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3229,(R Z7779 u122 122),Z3229,Z3229⟩,Z5436⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5836,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1419 32),(R (R Z6772 u68 68) u75 75),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2315,(R Z7305 u75 75),Z2315,Z2315⟩,Z3873⟩,⟨⟨Z472,(R Z6130 u98 98),Z472,Z472⟩,⟨(R u96 Z1601 96),(R Z6914 u122 122),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2474 112),(R (R Z7408 u82 82) u122 122),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z5053⟩,⟨⟨Z679,Z6342,Z679,Z679⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z7060 u75 75),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z7634 u89 89),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,Z5239⟩,⟨⟨(R Z1119 u54 54),(R Z6592 u122 122),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z7151,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,(R u48 (R u32 Z3284 32) 48),Z5610⟩⟩,⟨⟨⟨Z282,(R Z5954 u68 68),Z282,Z282⟩,⟨Z1473,(R (R Z6797 u68 68) u82 82),Z1473,Z1473⟩,⟨Z2341,(R Z7335 u75 75),Z2341,Z2341⟩,Z4757⟩,⟨⟨Z503,(R Z6193 u98 98),Z503,Z503⟩,⟨(R u96 Z1644 96),(R Z6935 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2648,(R (R Z7447 u98 98) u116 116),Z2648,Z2648⟩,Z5071⟩,⟨⟨Z735,(R Z6450 u89 89),Z735,Z735⟩,⟨(R u118 Z1970 118),(R Z7079 u122 122),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z3077,Z7663,Z3077,Z3077⟩,Z5272⟩,⟨⟨(R u83 Z1191 83),Z6652,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z2156,(R Z7181 u75 75),Z2156,Z2156⟩,Z3433,Z5641⟩⟩,⟨⟨⟨(R u3 Z306 3),(R Z5998 u68 68),(R u3 Z306 3),(R u3 Z306 3)⟩,⟨(R Z1515 u89 89),(R (R Z6831 u68 68) u89 89),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2376 112),(R (R Z7353 u75 75) u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z4867⟩,⟨⟨(R u3 Z530 3),(R (R Z6250 u75 75) u89 89),(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z6991 u89 89),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2807,(R (R Z7502 u82 82) u98 98),Z2807,Z2807⟩,Z5133⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6496 u89 89) u98 98),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2020,Z7110,Z2020,Z2020⟩,⟨(R Z3155 u117 117),(R Z7701 u89 89),(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z5368⟩,⟨⟨(R u96 Z1244 96),(R (R Z6728 u68 68) u122 122),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2209,Z7229,Z2209,Z2209⟩,Z3564,Z5720⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z5787,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R (R (R Z1358 u82 82) u89 89) u122 122),(R Z6755 u68 68),(R (R (R Z1358 u82 82) u89 89) u122 122),(R (R (R Z1358 u82 82) u89 89) u122 122)⟩,⟨(R u112 Z2275 112),(R Z7290 u122 122),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3761⟩,⟨⟨Z377,(R Z6080 u116 116),Z377,Z377⟩,⟨(R u96 Z1559 96),(R (R Z6882 u68 68) u122 122),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2434 112),(R (R Z7380 u75 75) u122 122),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z4979⟩,⟨⟨Z657,(R Z6308 u89 89),Z657,Z657⟩,⟨(R (R Z1866 u68 68) u98 98),Z7045,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨Z2959,(R (R Z7536 u82 82) u122 122),Z2959,Z2959⟩,Z5195⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R Z6558 u98 98) u122 122),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u112 Z2064 112),(R Z7136 u98 98),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3251,(R Z7816 u122 122),Z3251,Z3251⟩,Z5537⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5861,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u96 Z1444 96),(R (R Z6778 u68 68) u75 75),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2327,(R (R (R Z7310 u75 75) u82 82) u98 98),Z2327,Z2327⟩,Z3877⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z6142,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1605 96),(R (R Z6921 u75 75) u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2478 112),Z7425,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z5058⟩,⟨⟨Z697,Z6348,Z697,Z697⟩,⟨Z1924,(R (R Z7065 u75 75) u122 122),Z1924,Z1924⟩,⟨Z3031,(R Z7644 u98 98),Z3031,Z3031⟩,Z5244⟩,⟨⟨(R u118 Z1141 118),Z6599,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2122,(R (R Z7160 u116 116) u122 122),Z2122,Z2122⟩,(R u112 (R u96 Z3310 96) 112),Z5618⟩⟩,⟨⟨⟨Z286,(R Z5962 u68 68),Z286,Z286⟩,⟨Z1480,(R (R Z6805 u68 68) u82 82),Z1480,Z1480⟩,⟨Z2345,(R (R Z7340 u75 75) u122 122),Z2345,Z2345⟩,Z4773⟩,⟨⟨Z507,Z6205,Z507,Z507⟩,⟨(R u96 Z1648 96),(R (R Z6949 u82 82) u98 98),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u118 (R u114 Z2772 114) 118),(R Z7458 u122 122),(R u118 (R u114 Z2772 114) 118),(R u118 (R u114 Z2772 114) 118)⟩,Z5078⟩,⟨⟨Z739,Z6457,Z739,Z739⟩,⟨Z1990,(R (R Z7084 u82 82) u89 89),Z1990,Z1990⟩,⟨Z3105,(R Z7670 u122 122),Z3105,Z3105⟩,Z5303⟩,⟨⟨(R u32 Z1209 32),(R Z6672 u116 116),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2169,(R Z7187 u75 75),Z2169,Z2169⟩,Z3451,Z5651⟩⟩,⟨⟨⟨Z320,(R (R Z6008 u68 68) u116 116),Z320,Z320⟩,⟨Z1519,(R (R (R Z6836 u68 68) u89 89) u122 122),Z1519,Z1519⟩,⟨(R u112 Z2386 112),(R (R Z7358 u75 75) u98 98),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z4903⟩,⟨⟨Z588,(R Z6260 u75 75),Z588,Z588⟩,⟨Z1770,Z7001,Z1770,Z1770⟩,⟨Z2821,(R Z7508 u82 82),Z2821,Z2821⟩,Z5143⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6504 u89 89),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2024,(R Z7115 u122 122),Z2024,Z2024⟩,⟨Z3164,(R Z7708 u89 89),Z3164,Z3164⟩,Z5372⟩,⟨⟨(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R Z6734 u68 68) u82 82),(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z2227,(R Z7235 u122 122),Z2227,Z2227⟩,Z3614,Z5744⟩⟩⟩,⟨⟨⟨⟨Z158,Z5813,Z158,Z158⟩,⟨Z1376,(R Z6762 u68 68),Z1376,Z1376⟩,⟨(R u112 Z2285 112),(R (R Z7296 u75 75) u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3829⟩,⟨⟨(R Z404 u68 68),Z6098,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u32 Z1574 32),Z6892,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2458 48),(R Z7397 u75 75),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z4984⟩,⟨⟨Z667,Z6316,Z667,Z667⟩,⟨(R (R (R Z1870 u68 68) u98 98) u116 116),Z7051,(R (R (R Z1870 u68 68) u98 98) u116 116),(R (R (R Z1870 u68 68) u98 98) u116 116)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R Z7540 u82 82) u116 116),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,Z5211⟩,⟨⟨(R (R Z1090 u81 81) u117 117),(R Z6568 u98 98),(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u112 Z2073 112),(R Z7142 u122 122),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3259,Z5592⟩⟩,⟨⟨⟨Z261,Z5866,Z261,Z261⟩,⟨(R u96 Z1452 96),(R Z6784 u68 68),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2332,(R (R (R Z7314 u75 75) u82 82) u116 116),Z2332,Z2332⟩,Z3881⟩,⟨⟨Z491,(R Z6160 u122 122),Z491,Z491⟩,⟨(R u32 Z1627 32),(R Z6925 u75 75),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2482 112),(R (R Z7434 u89 89) u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z5062⟩,⟨⟨Z714,(R Z6368 u82 82),Z714,Z714⟩,⟨Z1937,Z7070,Z1937,Z1937⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R Z7649 u98 98) u122 122),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,Z5259⟩,⟨⟨(R Z1169 u19 19),Z6616,(R Z1169 u19 19),(R Z1169 u19 19)⟩,⟨(R (R Z2134 u97 97) u121 121),Z7172,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3337,Z5632⟩⟩,⟨⟨⟨Z294,(R Z5972 u68 68),Z294,Z294⟩,⟨Z1485,(R Z6822 u68 68),Z1485,Z1485⟩,⟨(R u48 Z2352 48),(R (R Z7344 u75 75) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z4831⟩,⟨⟨Z511,(R Z6222 u122 122),Z511,Z511⟩,⟨(R u96 Z1653 96),(R (R Z6956 u82 82) u122 122),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u118 Z2776 118),(R (R Z7476 u116 116) u122 122),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z5105⟩,⟨⟨Z764,Z6464,Z764,Z764⟩,⟨Z1996,(R Z7088 u82 82),Z1996,Z1996⟩,⟨Z3121,(R (R Z7688 u89 89) u98 98),Z3121,Z3121⟩,Z5309⟩,⟨⟨(R u32 Z1216 32),(R Z6704 u122 122),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2186 u98 98) u122 122),(R Z7203 u82 82),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,Z3456,Z5681⟩⟩,⟨⟨⟨Z336,(R Z6028 u68 68),Z336,Z336⟩,⟨(R u32 Z1523 32),(R (R (R Z6842 u68 68) u98 98) u116 116),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2403 48),(R Z7363 u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z4910⟩,⟨⟨(R Z614 u75 75),(R Z6280 u75 75),(R Z614 u75 75),(R Z614 u75 75)⟩,⟨Z1796,Z7008,Z1796,Z1796⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R (R Z7512 u82 82) u89 89) u98 98),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z5147⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R Z6530 u89 89),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z2028,(R Z7120 u89 89),Z2028,Z2028⟩,⟨(R u118 Z3192 118),(R (R Z7738 u98 98) u122 122),(R u118 Z3192 118),(R u118 Z3192 118)⟩,Z5389⟩,⟨⟨Z1307,(R Z6739 u68 68),Z1307,Z1307⟩,⟨(R Z2238 u75 75),(R (R Z7242 u89 89) u116 116),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3619,Z5749⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20168 ok20168)
