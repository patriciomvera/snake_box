import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s27015 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810737553325326360) (lf 57349) (lf 57349)) (node (lf 11879653541) (lf 6198817663272125448220) (lf 11879653541) (lf 11879653541)) (node (lf 113813078204559) (lf 945833992576712718) (lf 113813078204559) (lf 113813078204559)) (lf 1144050661371822262)) (node (node (lf 5033385995) (lf 1116999920575774750) (lf 5033385995) (lf 5033385995)) (node (lf 169328817668149) (lf 90170759233558) (lf 169328817668149) (lf 169328817668149)) (node (lf 119311441748119) (lf 16375906330) (lf 119311441748119) (lf 119311441748119)) (lf 3318163)) (node (node (lf 114908697059465) (lf 918841538581725238) (lf 114908697059465) (lf 114908697059465)) (node (lf 12685107373) (lf 135256306098294) (lf 12685107373) (lf 12685107373)) (node (lf 14832853149) (lf 1107994367903711270) (lf 14832853149) (lf 14832853149)) (lf 3277107)) (node (node (lf 101715094462601) (lf 1144030864524427348) (lf 101715094462601) (lf 101715094462601)) (node (lf 696325) (lf 1098956383799328780) (lf 696325) (lf 696325)) (lf 16980517037) (lf 3482023))) (node (node (node (lf 1089541) (lf 756694358065217564) (lf 1089541) (lf 1089541)) (node (lf 11879686285) (lf 7600833264370896437278) (lf 11879686285) (lf 11879686285)) (node (lf 7583965263) (lf 1108019658282156046) (lf 7583965263) (lf 7583965263)) (lf 17114833083)) (node (node (lf 95118293049483) (lf 981877088682983464) (lf 95118293049483) (lf 95118293049483)) (node (lf 135802102669463) (lf 115459526115354) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061472918) (lf 134153706717210) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3375377)) (node (node (lf 1237139) (lf 981886984287633466) (lf 1237139) (lf 1237139)) (node (lf 8523341879) (lf 675614712641273864) (lf 8523341879) (lf 8523341879)) (node (lf 8523603999) (lf 134153975185458) (lf 8523603999) (lf 8523603999)) (lf 3162439)) (node (node (lf 85232590957989897410068490) (lf 1135043456478969976) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14027399367) (lf 891789696731234316) (lf 14027399367) (lf 14027399367)) (lf 140203907735727) (lf 3375485))) (node (node (node (lf 4764852231) (lf 963859940924637212) (lf 4764852231) (lf 4764852231)) (node (lf 104465417232526) (lf 88519813251080) (lf 104465417232526) (lf 104465417232526)) (node (lf 16174948497) (lf 1107975678353915926) (lf 16174948497) (lf 16174948497)) (lf 16980549821)) (node (node (lf 43432789811215) (lf 1144008874291871788) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639513) (lf 130852890878062) (lf 8120639513) (lf 8120639513)) (node (lf 14564384921) (lf 16375906342) (lf 14564384921) (lf 14564384921)) (lf 3293467)) (node (node (lf 954862087519273092) (lf 1117002669690388552) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 499745) (lf 909817293809729544) (lf 499745) (lf 499745)) (node (lf 729169) (lf 1098993771355979850) (lf 729169) (lf 729169)) (lf 3391821)) (node (node (lf 122606218043535) (lf 6862900443329807499280) (lf 122606218043535) (lf 122606218043535)) (node (lf 8043708269824413548682) (lf 675618012786769934) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16175194289) (lf 734172510832263184))) (node (node (node (lf 110512261177481) (lf 837759151492251678) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702673) (lf 675618011645919246) (lf 11879702673) (lf 11879702673)) (node (lf 16443449557) (lf 1098987170796453910) (lf 16443449557) (lf 16443449557)) (lf 140204310388927)) (node (node (lf 783713206245908618) (lf 1116988376039227438) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4228341787) (lf 130849266090017) (lf 4228341787) (lf 4228341787)) (node (lf 14967070931) (lf 1107996570014367818) (lf 14967070931) (lf 14967070931)) (lf 3260711)) (node (node (lf 118208171548823) (lf 963883580894396494) (lf 118208171548823) (lf 118208171548823)) (node (lf 1450145) (lf 7453376393276635529224) (lf 1450145) (lf 1450145)) (lf 2105553) (lf 3391835)) (node (node (lf 1319057) (lf 6346391613663047041048) (lf 1319057) (lf 1319057)) (node (lf 1695823) (lf 90169483345934) (lf 1695823) (lf 1695823)) (lf 1135041812513849524) (lf 963877532305375248)))) (node (node (node (node (lf 155655) (lf 900809545872900120) (lf 155655) (lf 155655)) (node (lf 11879653513) (lf 7526983236581629083676) (lf 11879653513) (lf 11879653513)) (node (lf 122609439662223) (lf 7748524301755060109326) (lf 122609439662223) (lf 122609439662223)) (lf 13872528070710259286072)) (node (node (lf 13624270987) (lf 783718705078321192) (lf 13624270987) (lf 13624270987)) (node (lf 134702859460773) (lf 909809593067249686) (lf 134702859460773) (lf 134702859460773)) (node (lf 122609976631495) (lf 111055640772634) (lf 122609976631495) (lf 122609976631495)) (lf 3482023)) (node (node (lf 114910844559497) (lf 963870386754863158) (lf 114910844559497) (lf 114910844559497)) (node (lf 12685058205) (lf 738667313829609480) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 134154512121894) (lf 14832738461) (lf 14832738461)) (lf 3424565)) (node (node (lf 14563877001) (lf 1117010366271782998) (lf 14563877001) (lf 14563877001)) (node (lf 43435608825863) (lf 7453160222693544607756) (lf 43435608825863) (lf 43435608825863)) (lf 16913399980) (lf 3252619))) (node (node (node (lf 9463472261) (lf 810737553593761820) (lf 9463472261) (lf 9463472261)) (node (lf 12684992653) (lf 7896107270340352737310) (lf 12684992653) (lf 12684992653)) (node (lf 7583965257) (lf 909809593067192342) (lf 7583965257) (lf 7583965257)) (lf 139654890143962)) (node (node (lf 95118293082253) (lf 1144006675268616232) (lf 95118293082253) (lf 95118293082253)) (node (lf 1107989974287310998) (lf 17248976922) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 5973401673) (lf 134153975185434) (lf 5973401673) (lf 5973401673)) (lf 3211543)) (node (node (lf 12147957907) (lf 1116994973108994106) (lf 12147957907) (lf 12147957907)) (node (lf 12819325111) (lf 7305586267904576503816) (lf 12819325111) (lf 12819325111)) (node (lf 14967070879) (lf 1108000964973576242) (lf 14967070879) (lf 14967070879)) (lf 3293511)) (node (node (lf 10478164998020239958028) (lf 5829855753602429288464) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 14027399305) (lf 891789696731332620) (lf 14027399305) (lf 14027399305)) (lf 139654084812974) (lf 3473789))) (node (node (node (lf 1122313) (lf 1080953531236483100) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 675616912134291468) (lf 1450033) (lf 1450033)) (node (lf 1522263958689046546) (lf 945838390623125526) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 16980549821)) (node (node (lf 81605370651179753903570950) (lf 837765199141748782) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 16711622839) (lf 108856349081633) (lf 16711622839) (lf 16711622839)) (node (lf 16711885001) (lf 115459727441970) (lf 16711885001) (lf 16711885001)) (lf 3473693)) (node (node (lf 47832447000599) (lf 1144024269602144328) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564861) (lf 74770146443272) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 1108019662308687946) (lf 1827037) (lf 1827037)) (lf 3457359)) (node (node (lf 999887088878010510) (lf 9297870661063897497616) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1679437) (lf 8781325797102559870990) (lf 1679437) (lf 1679437)) (lf 16577896691) (lf 774708755769425936))) (node (node (node (lf 900812294115631236) (lf 918823944785068062) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 16174686381) (lf 90170759168014) (lf 16174686381) (lf 16174686381)) (node (lf 65426915254343) (lf 8781596017478249103382) (lf 65426915254343) (lf 65426915254343)) (lf 1056889)) (node (node (lf 927837191354310794) (lf 900818892459933748) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1548349) (lf 909835981346619425) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 134156391841902) (lf 1810525) (lf 1810525)) (lf 3424553)) (node (node (lf 819742003801809042) (lf 1080977171206242382) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1630403) (lf 9076707886164538376200) (lf 1630403) (lf 1630403)) (lf 1990819) (lf 3440993)) (node (node (lf 6641602578041397330052) (lf 7379409281792660979736) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 61028197556239) (lf 1071946880798015502) (lf 61028197556239) (lf 61028197556239)) (lf 69827109511223) (lf 1134996725959720976)))) (node (node (node (node (lf 1335429) (lf 963859940656201752) (lf 1335429) (lf 1335429)) (node (lf 3959808011) (lf 8043492070646436053020) (lf 3959808011) (lf 3959808011)) (node (lf 8191291231262545068174) (lf 7748542316153569624078) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16712130777)) (node (node (lf 42333143965709) (lf 900812295390167080) (lf 42333143965709) (lf 42333143965709)) (node (lf 1499191) (lf 11006124058) (lf 1499191) (lf 1499191)) (node (lf 135804116164759) (lf 108856349179930) (lf 135804116164759) (lf 135804116164759)) (lf 3178765)) (node (node (lf 7674638256168252833928) (lf 1116992774085738550) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16980091037) (lf 9076428662987640897544) (lf 16980091037) (lf 16980091037)) (node (lf 6376087639) (lf 135256305745958) (lf 6376087639) (lf 6376087639)) (lf 3375425)) (node (node (lf 32437673615379) (lf 1144031966183538774) (lf 32437673615379) (lf 32437673615379)) (node (lf 118211393167559) (lf 134149814042636) (lf 118211393167559) (lf 118211393167559)) (lf 1957999) (lf 3375481))) (node (node (node (lf 11074117765) (lf 900809546141335580) (lf 11074117765) (lf 11074117765)) (node (lf 3288719375) (lf 8043618185729653817398) (lf 3288719375) (lf 3288719375)) (node (lf 14027448521) (lf 1107967979624284182) (lf 14027448521) (lf 14027448521)) (lf 139654218858682)) (node (node (lf 6346382602072256233604) (lf 918828892922937388) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3825655861) (lf 11006263329) (lf 3825655861) (lf 3825655861)) (node (lf 8120901717) (lf 134156391399450) (lf 8120901717) (lf 8120901717)) (lf 3375385)) (node (node (lf 14295474329) (lf 918844286085726280) (lf 14295474329) (lf 14295474329)) (node (lf 12819292335) (lf 90169080496136) (lf 12819292335) (lf 12819292335)) (node (lf 17114587343) (lf 1098989373040967750) (lf 17114587343) (lf 17114587343)) (lf 3490121)) (node (node (lf 990895282853224588) (lf 7526956208386795044880) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 50033081294923) (lf 7453376395475658784780) (lf 50033081294923) (lf 50033081294923)) (lf 1657395039200723024) (lf 3383707))) (node (node (node (lf 40134926082057) (lf 1135014318951071772) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288703017) (lf 90170759151628) (lf 3288703017) (lf 3288703017)) (node (lf 133605361377491) (lf 891795194289471510) (lf 133605361377491) (lf 133605361377491)) (lf 115457138711701987074490430)) (node (node (lf 96216999387275) (lf 918841538044854318) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416524441) (lf 130849265991713) (lf 12416524441) (lf 12416524441)) (node (lf 51133398278219) (lf 909835987386449990) (lf 51133398278219) (lf 51133398278219)) (lf 3408159)) (node (node (lf 30238650327047) (lf 981896879892283468) (lf 30238650327047) (lf 30238650327047)) (node (lf 2105535) (lf 1071931485487153160) (lf 2105535) (lf 2105535)) (node (lf 1826977) (lf 1108019664724607086) (lf 1826977) (lf 1826977)) (lf 3293523)) (node (node (lf 1318945) (lf 6420169582758764707864) (lf 1318945) (lf 1318945)) (node (lf 14027432139) (lf 78067875921934) (lf 14027432139) (lf 14027432139)) (lf 16577880275) (lf 837759150552727568))) (node (node (node (lf 1006739467) (lf 954852741804097566) (lf 1006739467) (lf 1006739467)) (node (lf 32439284441139) (lf 88520215904270) (lf 32439284441139) (lf 32439284441139)) (node (lf 47834326425623) (lf 9076870023447705403414) (lf 47834326425623) (lf 47834326425623)) (lf 2105593)) (node (node (lf 82209907356971112272592904) (lf 981883685752750132) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8389107771) (lf 134153707462726) (lf 8389107771) (lf 8389107771)) (node (lf 6241820749) (lf 111055640870950) (lf 6241820749) (lf 6241820749)) (lf 3195179)) (node (node (lf 963870386419851410) (lf 1144027565989544014) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 630857) (lf 9076870015751124008968) (lf 630857) (lf 630857)) (lf 16712081577) (lf 3539297)) (node (node (lf 30239724216359) (lf 8043492068447412797464) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929432590) (lf 891790796242862094) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1684412239320891446) (lf 878287699444989976)))) (node (node (node (node (lf 1597579) (lf 1134996726496591896) (lf 1597579) (lf 1597579)) (node (lf 163831125229578) (lf 6863008536317934354460) (lf 163831125229578) (lf 163831125229578)) (node (lf 8781650092016033906830) (lf 1098993767329447950) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16711884985)) (node (node (lf 81000834017446539126980612) (lf 927833893154439208) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 65424633258023) (lf 108862456250394) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061571270) (lf 16374972442) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3211535)) (node (node (lf 5570224147) (lf 900822190994817082) (lf 5570224147) (lf 5570224147)) (node (lf 4228341791) (lf 639585917232857096) (lf 4228341791) (lf 4228341791)) (node (lf 8523604055) (lf 134153706717234) (lf 8523604055) (lf 8523604055)) (lf 3506497)) (node (node (lf 50031738707979) (lf 1117024659922944112) (lf 50031738707979) (lf 50031738707979)) (node (lf 117661570228418) (lf 909817294078165004) (lf 117661570228418) (lf 117661570228418)) (lf 69826438094895) (lf 3473785))) (node (node (node (lf 2617319431) (lf 927831143905607708) (lf 2617319431) (lf 2617319431)) (node (lf 61026049777679) (lf 725156514947497992) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948557) (lf 909817294749253654) (lf 16174948557) (lf 16174948557)) (lf 1711438235534327868)) (node (node (lf 7527046286980775231620) (lf 963877534184423468) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3825639465) (lf 141300533067846) (lf 3825639465) (lf 3825639465)) (node (lf 8120901657) (lf 108862657576998) (lf 8120901657) (lf 8120901657)) (lf 3490073)) (node (node (lf 954848893111255172) (lf 963880282359513160) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 17114325167) (lf 134149545607176) (lf 17114325167) (lf 17114325167)) (node (lf 778321) (lf 9076743949046417866822) (lf 778321) (lf 778321)) (lf 3244363)) (node (node (lf 86441664369572614550798358) (lf 7895909104260166680592) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1486237360290619402) (lf 1098989369148653580) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 1974511) (lf 3506559))) (node (node (node (lf 92918464454789) (lf 878296495940796446) (lf 92918464454789) (lf 92918464454789)) (node (lf 7583703081) (lf 891801246301208588) (lf 7583703081) (lf 7583703081)) (node (lf 1744981) (lf 134150485327894) (lf 1744981) (lf 1744981)) (lf 17114718431)) (node (node (lf 113811198713999) (lf 963865988708352046) (lf 113811198713999) (lf 113811198713999)) (node (lf 1531963) (lf 108856349179937) (lf 1531963) (lf 1531963)) (node (lf 12765570287955625001034) (lf 1107994370991112262) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3522847)) (node (node (lf 84023517546408279848181766) (lf 1135019269370642508) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 2105533) (lf 945830694041829384) (lf 2105533) (lf 2105533)) (lf 1810593) (lf 3359063)) (node (node (lf 270353) (lf 7600761203478323494936) (lf 270353) (lf 270353)) (node (lf 13758980237) (lf 945833992576516110) (lf 13758980237) (lf 13758980237)) (lf 136905641074869) (lf 927831143100301328))) (node (node (node (lf 1812062219) (lf 981874339568369694) (lf 1812062219) (lf 1812062219)) (node (lf 1378133375302656018) (lf 945844441963970574) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 103366625961301253300994070) (lf 108862657576986) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3227907)) (node (node (lf 79724190736521) (lf 837769597188259894) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094009373) (lf 134153975185441) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 135247849472038) (lf 6241755165) (lf 6241755165)) (lf 3326251)) (node (node (lf 84628054252200188107210760) (lf 1080980469741125716) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 598021) (lf 639588115450806284) (lf 598021) (lf 598021)) (lf 16644964520) (lf 3342703)) (node (node (lf 1384489) (lf 7600842268271616311320) (lf 1384489) (lf 1384489)) (node (lf 114912858267791) (lf 134149948358670) (lf 114912858267791) (lf 114912858267791)) (lf 140204444672183) (lf 774708756306296856))))) (node (node (node (node (node (lf 90117) (lf 819744752580083736) (lf 90117) (lf 90117)) (node (lf 101716168319113) (lf 6346391615862070296604) (lf 101716168319113) (lf 101716168319113)) (node (lf 122609439694991) (lf 1071934784022134798) (lf 122609439694991) (lf 122609439694991)) (lf 1117028513516011702)) (node (node (lf 614411) (lf 1134996726899245086) (lf 614411) (lf 614411)) (node (lf 12416622757) (lf 82465922490390) (lf 12416622757) (lf 12416622757)) (node (lf 135804250415303) (lf 135250937036826) (lf 135804250415303) (lf 135804250415303)) (lf 3326211)) (node (node (lf 114910844559503) (lf 927841589735833654) (lf 114910844559503) (lf 114910844559503)) (node (lf 12685107357) (lf 5239505895649074839560) (lf 12685107357) (lf 12685107357)) (node (lf 14832804045) (lf 945866977925742630) (lf 14832804045) (lf 14832804045)) (lf 3309875)) (node (node (lf 119307280507017) (lf 981902377450422358) (lf 119307280507017) (lf 119307280507017)) (node (lf 1459212463857270788) (lf 9076437672385918910476) (lf 1459212463857270788) (lf 1459212463857270788)) (lf 16174915757) (lf 3506545))) (node (node (node (lf 872488965) (lf 774708756574732316) (lf 872488965) (lf 872488965)) (node (lf 103915460010125) (lf 7822194193255813709854) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465169) (lf 90170020020246) (lf 5436465169) (lf 5436465169)) (lf 16980336827)) (node (node (lf 112710479093899) (lf 1080956280485314600) (lf 112710479093899) (lf 112710479093899)) (node (lf 135802505322647) (lf 141301337702426) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798001593970114710) (lf 1107994367903711258) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3440913)) (node (node (lf 1728659) (lf 981891933633462330) (lf 1728659) (lf 1728659)) (node (lf 4228243487) (lf 738672811387830280) (lf 4228243487) (lf 4228243487)) (node (lf 14967070935) (lf 1107996566926999602) (lf 14967070935) (lf 14967070935)) (lf 3211591)) (node (node (lf 1286173) (lf 1144050655733727352) (lf 1286173) (lf 1286173)) (node (lf 114912455614601) (lf 945832893064986636) (lf 114912455614601) (lf 114912455614601)) (lf 132507191861423) (lf 3391869))) (node (node (node (lf 2617434119) (lf 963877533110681628) (lf 2617434119) (lf 2617434119)) (node (lf 130854635831471) (lf 945844441561317384) (lf 130854635831471) (lf 130854635831471)) (node (lf 8855378520966094717072) (lf 82466727837718) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 2072797)) (node (node (lf 43433863553039) (lf 810743601377476654) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639157) (lf 141303217422446) (lf 12416639157) (lf 12416639157)) (node (lf 14564368585) (lf 135250937036838) (lf 14564368585) (lf 14564368585)) (lf 3326235)) (node (node (lf 1237015) (lf 1135017068199903304) (lf 1237015) (lf 1237015)) (node (lf 466977) (lf 945846090828759048) (lf 466977) (lf 466977)) (node (lf 729121) (lf 9076743951245441122378) (lf 729121) (lf 729121)) (lf 3457357)) (node (node (lf 122608365592727) (lf 7379409277394614468624) (lf 122608365592727) (lf 122608365592727)) (node (lf 927853687049044106) (lf 7305586271203111387150) (lf 927853687049044106) (lf 927853687049044106)) (lf 1974481) (lf 734173610343907344))) (node (node (node (lf 110512261243017) (lf 878304192522305566) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174686383) (lf 78067540377614) (lf 16174686383) (lf 16174686383)) (node (lf 16443482325) (lf 9076689879462610255894) (lf 16443482325) (lf 16443482325)) (lf 9445881518900173848766)) (node (node (lf 927828394321764490) (lf 1135002774548742190) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3959840795) (lf 16375881778) (lf 3959840795) (lf 3959840795)) (node (lf 14967070923) (lf 1071972171041849426) (lf 14967070923) (lf 14967070923)) (lf 3309863)) (node (node (lf 118209782161559) (lf 963883583041880142) (lf 118209782161559) (lf 118209782161559)) (node (lf 2105521) (lf 9076689871766028861448) (lf 2105521) (lf 2105521)) (lf 1712289) (lf 3318163)) (node (node (lf 1351843) (lf 6420178589958019465240) (lf 1351843) (lf 1351843)) (node (lf 61028331806735) (lf 891802895702867982) (lf 61028331806735) (lf 61028331806735)) (lf 1135043461982617780) (lf 981874338628845584)))) (node (node (node (node (lf 1161938600137375748) (lf 918823944382414872) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 12416524425) (lf 7600770212876601507868) (lf 12416524425) (lf 12416524425)) (node (lf 131405532684431) (lf 8781541969884674048014) (lf 131405532684431) (lf 131405532684431)) (lf 13872528070710259286072)) (node (node (lf 1155085) (lf 810740302842593320) (lf 1155085) (lf 1155085)) (node (lf 16443220149) (lf 945838390623084566) (lf 16443220149) (lf 16443220149)) (node (lf 135804653068499) (lf 115454224154650) (lf 135804653068499) (lf 135804653068499)) (lf 3514795)) (node (node (lf 7674566190327676371080) (lf 963877534855512118) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16980091061) (lf 630578717172793352) (lf 16980091061) (lf 16980091061)) (node (lf 16980353181) (lf 1108000964973576230) (lf 16980353181) (lf 16980353181)) (lf 3522871)) (node (node (lf 7969822190145161576584) (lf 1135024764781297750) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1468216364308684806) (lf 90169348931596) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 16107798700) (lf 3277175))) (node (node (node (lf 1122437) (lf 819744752848519196) (lf 1122437) (lf 1122437)) (node (lf 846773498580074636) (lf 7600896323561772761134) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436416017) (lf 945838390623027222) (lf 5436416017) (lf 5436416017)) (lf 139654890143930)) (node (node (lf 112710479126669) (lf 783720904101576748) (lf 112710479126669) (lf 112710479126669)) (node (lf 135252279746710) (lf 135250735710234) (lf 135252279746710) (lf 135252279746710)) (node (lf 8120901719) (lf 1107996566926999578) (lf 8120901719) (lf 8120901719)) (lf 3227927)) (node (node (lf 14295441555) (lf 1135009371618508858) (lf 14295441555) (lf 14295441555)) (node (lf 12819325103) (lf 7453160220494521352200) (lf 12819325103) (lf 12819325103)) (node (lf 14967038159) (lf 134156391399474) (lf 14967038159) (lf 14967038159)) (lf 3342663)) (node (node (lf 12684861581) (lf 6346364587667236257808) (lf 12684861581) (lf 12684861581)) (node (lf 14564270217) (lf 909804095509250060) (lf 14564270217) (lf 14564270217)) (lf 131957436039342) (lf 3506557))) (node (node (node (lf 22541666230281) (lf 1080971123422527516) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288719401) (lf 725162012774154252) (lf 3288719401) (lf 3288719401)) (node (lf 1522266157712302098) (lf 1071939182068547606) (lf 1522266157712302098) (lf 1522266157712302098)) (lf 2089087)) (node (node (lf 81605370723237347941498886) (lf 900815593925050414) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12416622761) (lf 108862456250406) (lf 12416622761) (lf 12416622761)) (node (lf 14564270233) (lf 130852890460210) (lf 14564270233) (lf 14564270233)) (lf 3490077)) (node (node (lf 30238650327059) (lf 927853684363739212) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564857) (lf 891787497707978760) (lf 1564857) (lf 1564857)) (node (lf 1827033) (lf 1099009165055869010) (lf 1827033) (lf 1827033)) (lf 3195219)) (node (node (lf 999903581619609750) (lf 5829873772398985314328) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 5167996941) (lf 1098960781980123150) (lf 5167996941) (lf 5167996941)) (lf 2007283) (lf 783715955024183312))) (node (node (node (lf 900812294652502148) (lf 918841536971112478) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11879653521) (lf 90169483993102) (lf 11879653521) (lf 11879653521)) (node (lf 48934106488855) (lf 1098993767866318870) (lf 48934106488855) (lf 48934106488855)) (lf 1056881)) (node (node (lf 1187857) (lf 927840490224205876) (lf 1187857) (lf 1187857)) (node (lf 4094124085) (lf 1157536168196784198) (lf 4094124085) (lf 4094124085)) (node (lf 6241869909) (lf 1108016361223667822) (lf 6241869909) (lf 6241869909)) (lf 3457321)) (node (node (lf 963857191877664914) (lf 1117005968225271886) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1663171) (lf 1098993766926794760) (lf 1663171) (lf 1663171)) (lf 1597603) (lf 3473761)) (node (node (lf 774711505958748292) (lf 7526983234382605828120) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 61028197523471) (lf 134151425605646) (lf 61028197523471) (lf 61028197523471)) (lf 66528440148023) (lf 1135014318145765392)))) (node (node (node (node (lf 1597573) (lf 981874339165716504) (lf 1597573) (lf 1597573)) (node (lf 163831125229612) (lf 8855148809891132719132) (lf 163831125229612) (lf 163831125229612)) (node (lf 8781587041621250719886) (lf 8781559984283183562766) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16712130745)) (node (node (lf 42334217707533) (lf 900827139132686376) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339772796967) (lf 10804838426) (lf 31339772796967) (lf 31339772796967)) (node (lf 122609976533143) (lf 111055640870938) (lf 122609976533143) (lf 122609976533143)) (lf 3195149)) (node (node (lf 1204243) (lf 1135007172595253302) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 5534662808028219293704) (lf 1564735) (lf 1564735)) (node (lf 6376087631) (lf 909835981346619442) (lf 6376087631) (lf 6376087631)) (lf 3408193)) (node (node (lf 32437673615371) (lf 1080983768276009050) (lf 32437673615371) (lf 32437673615371)) (node (lf 963883583378350274) (lf 90169349029900) (lf 963883583378350274) (lf 963883583378350274)) (lf 69826572574799) (lf 3408249))) (node (node (node (lf 1351813) (lf 900827138327379996) (lf 1351813) (lf 1351813)) (node (lf 3154436111) (lf 7527172402059630149686) (lf 3154436111) (lf 3154436111)) (node (lf 16174948559) (lf 90170020118550) (lf 16174948559) (lf 16174948559)) (lf 208915800236124)) (node (node (lf 7526974222789667537028) (lf 927836092177694764) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3825655849) (lf 11007172658) (lf 3825655849) (lf 3825655849)) (node (lf 5973385241) (lf 1108016358136594458) (lf 5973385241) (lf 5973385241)) (lf 3408153)) (node (node (lf 14295670937) (lf 927851485340483656) (lf 14295670937) (lf 14295670937)) (node (lf 12819292319) (lf 74769341038600) (lf 12819292319) (lf 12819292319)) (node (lf 14966972575) (lf 9076707920249398837318) (lf 14966972575) (lf 14966972575)) (lf 3539273)) (node (node (lf 1302559) (lf 7600743184681767469072) (lf 1302559) (lf 1302559)) (node (lf 50032947060747) (lf 1098987170125365260) (lf 50032947060747) (lf 50032947060747)) (lf 1657395039200722992) (lf 3408255))) (node (node (node (lf 79791760605864921497911300) (lf 1144003926019784732) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288702993) (lf 141298251169804) (lf 3288702993) (lf 3288702993)) (node (lf 8929188018558074372242) (lf 909809593067388950) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 17114783983)) (node (node (lf 113809185431691) (lf 927837191689322542) (lf 113809185431691) (lf 113809185431691)) (node (lf 16711622825) (lf 141303216980006) (lf 16711622825) (lf 16711622825)) (node (lf 51133398278171) (lf 945864784405479494) (lf 51133398278171) (lf 51133398278171)) (lf 3440927)) (node (node (lf 47832447049751) (lf 1080976071694614604) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548473) (lf 134149545705480) (lf 1548473) (lf 1548473)) (lf 1810649) (lf 3342675)) (node (node (lf 270367) (lf 6862891440528599253016) (lf 270367) (lf 270367)) (node (lf 114912724082829) (lf 78068681228302) (lf 114912724082829) (lf 114912724082829)) (lf 1990867) (lf 878304191582781456))) (node (node (node (lf 1812045835) (lf 954870333990141982) (lf 1812045835) (lf 1812045835)) (node (lf 11289668611578937106450) (lf 891790796242821134) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 65426781003799) (lf 1108019658819026966) (lf 65426781003799) (lf 65426781003799)) (lf 2105585)) (node (node (lf 82209907429036952849072140) (lf 1080962877555081268) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094074925) (lf 1107994370789785670) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 115454224252966) (lf 8389369941) (lf 8389369941)) (lf 3244331)) (node (node (lf 1253401) (lf 963886879429279828) (lf 1253401) (lf 1253401)) (node (lf 5167980549) (lf 1108019657879502856) (lf 5167980549) (lf 5167980549)) (lf 16174882985) (lf 3211631)) (node (node (lf 1324083581899038726) (lf 9297870665461944008728) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 131405666967755) (lf 909805195020779534) (lf 131405666967755) (lf 131405666967755)) (lf 1684415537855774774) (lf 734173610880778264)))) (node (node (node (node (lf 1335443) (lf 1144003925751349272) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 7896107269240841109532) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 9076743918260092289038) (lf 1712209) (lf 1712209)) (lf 9445854497302812229816)) (node (node (lf 86321394720907) (lf 927848736896958504) (lf 86321394720907) (lf 86321394720907)) (node (lf 65424633258007) (lf 108860308766746) (lf 65424633258007) (lf 65424633258007)) (node (lf 8191327264458147414166) (lf 135247849472026) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3244303)) (node (node (lf 3422773267) (lf 918836589504331834) (lf 3422773267) (lf 3422773267)) (node (lf 8523341883) (lf 7305550239107557474312) (lf 8523341883) (lf 8523341883)) (node (lf 6376054815) (lf 1107994367903711282) (lf 6376054815) (lf 6376054815)) (lf 3522881)) (node (node (lf 85231410240267290920763402) (lf 1135039058432458864) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1646665) (lf 945846091097194508) (lf 1646665) (lf 1646665)) (lf 1648379043718479918) (lf 3506553))) (node (node (node (lf 4764803079) (lf 927848736091652124) (lf 4764803079) (lf 4764803079)) (node (lf 91277957943850287122137102) (lf 725157614459142152) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027432081) (lf 945846091768283158) (lf 14027432081) (lf 14027432081)) (lf 1711438235534327868)) (node (node (lf 7527046286980976582788) (lf 981879287706239020) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3825639449) (lf 111061680865313) (lf 3825639449) (lf 3825639449)) (node (lf 14564384981) (lf 111061680865318) (lf 14564384981) (lf 14564384981)) (lf 3522841)) (node (node (lf 954862087519273106) (lf 963880284506996808) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 17114325151) (lf 90169080594440) (lf 17114325151) (lf 17114325151)) (node (lf 778273) (lf 1099009164250562630) (lf 778273) (lf 778273)) (lf 3260747)) (node (node (lf 86441664369572614550798350) (lf 6346391609265000529936) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 120410416455883) (lf 1108019658147938316) (lf 120410416455883) (lf 120410416455883)) (lf 16175194321) (lf 3539327))) (node (node (node (lf 110510650499205) (lf 783715955963707422) (lf 110510650499205) (lf 110510650499205)) (node (lf 7583703057) (lf 945832893064945676) (lf 7583703057) (lf 7583703057)) (node (lf 1531274456747122770) (lf 1107967979624480790) (lf 1531274456747122770) (lf 1531274456747122770)) (lf 17114718399)) (node (node (lf 96217938911371) (lf 963877534318641198) (lf 96217938911371) (lf 96217938911371)) (node (lf 4094124083) (lf 108862456250418) (lf 4094124083) (lf 4094124083)) (node (lf 12765570287955624935450) (lf 945866983428735050) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3162407)) (node (node (lf 84023517546408279781031942) (lf 1144026466477916236) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1515697) (lf 1071931485487251464) (lf 1515697) (lf 1515697)) (lf 1777873) (lf 3408215)) (node (node (lf 1319071) (lf 7895909108658213191704) (lf 1319071) (lf 1319071)) (node (lf 14027432077) (lf 1071934784021938190) (lf 14027432077) (lf 14027432077)) (lf 1135043461982863572) (lf 927848735286345744))) (node (node (node (lf 122891) (lf 981891931754414110) (lf 122891) (lf 122891)) (node (lf 1378133375436873746) (lf 1071934784021995534) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 103367511432038939215151126) (lf 111061680865306) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3252619)) (node (node (lf 97316511015053) (lf 900819991971561526) (lf 97316511015053) (lf 97316511015053)) (node (lf 8389107757) (lf 134153975898186) (lf 8389107757) (lf 8389107757)) (node (lf 8389369885) (lf 909835981346619430) (lf 8389369885) (lf 8389369885)) (lf 3359023)) (node (node (lf 10330573028833030774792) (lf 1117009266760155220) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 696397) (lf 639588116256112652) (lf 696397) (lf 696397)) (lf 16107765928) (lf 3375473)) (node (node (lf 10920724719606218145800) (lf 7379517368183718068248) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 131405666967695) (lf 1107963581577871374) (lf 131405666967695) (lf 131405666967695)) (lf 136905775308983) (lf 878296495538143256))))) (node (node (node (node (node (lf 155653) (lf 837759151089598488) (lf 155653) (lf 155653)) (node (lf 12416524453) (lf 6420178592157042720796) (lf 12416524453) (lf 12416524453)) (node (lf 131405532717199) (lf 134149948456974) (lf 131405532717199) (lf 131405532717199)) (lf 1144050111280234678)) (node (node (lf 9597722763) (lf 1135014319085289502) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025317) (lf 891795194289332246) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441649815) (lf 3355754522) (lf 119311441649815) (lf 119311441649815)) (lf 3350935)) (node (node (lf 97316510998665) (lf 927848737836482614) (lf 97316510998665) (lf 97316510998665)) (node (lf 16980091067) (lf 5534653800828964536328) (lf 16980091067) (lf 16980091067)) (node (lf 16980353237) (lf 134153975185446) (lf 16980353237) (lf 16980353237)) (lf 3326259)) (node (node (lf 119309428007063) (lf 1080981569252753494) (lf 119309428007063) (lf 119309428007063)) (node (lf 1630279) (lf 738672811656265740) (lf 1630279) (lf 1630279)) (lf 16980222125) (lf 3539313))) (node (node (node (lf 73733) (lf 783715955829489692) (lf 73733) (lf 73733)) (node (lf 12684992677) (lf 6863008537417445982238) (lf 12684992677) (lf 12684992677)) (node (lf 5436448841) (lf 82465922433046) (lf 5436448841) (lf 5436448841)) (lf 17114751195)) (node (node (lf 112711552835723) (lf 1116985077504344104) (lf 112711552835723) (lf 112711552835723)) (node (lf 104465954168982) (lf 130852689133594) (lf 104465954168982) (lf 104465954168982)) (node (lf 1777753) (lf 945866977925742618) (lf 1777753) (lf 1777753)) (lf 3457297)) (node (node (lf 14161207443) (lf 1080966176089964602) (lf 14161207443) (lf 14161207443)) (node (lf 8523341871) (lf 675614713446580232) (lf 8523341871) (lf 8523341871)) (node (lf 14967070927) (lf 1071972167417741362) (lf 14967070927) (lf 14967070927)) (lf 3227975)) (node (node (lf 10478164998020239958042) (lf 1144052854756982908) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 14564270279) (lf 134149814140940) (lf 14564270279) (lf 14564270279)) (lf 140203773255855) (lf 3416479))) (node (node (node (lf 4764917767) (lf 981874339434151964) (lf 4764917767) (lf 4764917767)) (node (lf 130853696299150) (lf 1107974028146950152) (lf 130853696299150) (lf 130853696299150)) (node (lf 1728595) (lf 891795194289373206) (lf 1728595) (lf 1728595)) (lf 2072765)) (node (node (lf 43433863667727) (lf 819750800632234030) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639145) (lf 16375906465) (lf 12416639145) (lf 12416639145)) (node (lf 16711885013) (lf 108862657577010) (lf 16711885013) (lf 16711885013)) (lf 3375389)) (node (node (lf 30238650343447) (lf 1135017070347386952) (lf 30238650343447) (lf 30238650343447)) (node (lf 401441) (lf 1071946880395362312) (lf 401441) (lf 401441)) (node (lf 663585) (lf 1099009164518998090) (lf 663585) (lf 663585)) (lf 3359055)) (node (node (lf 122608365592719) (lf 7526983229984559317008) (lf 122608365592719) (lf 122608365592719)) (node (lf 981896882577490058) (lf 7453160223793056235534) (lf 981896882577490058) (lf 981896882577490058)) (lf 1974449) (lf 878288798419763216))) (node (node (node (lf 756688309946753156) (lf 900809546275553310) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11879686313) (lf 88520215707662) (lf 11879686313) (lf 11879686313)) (node (lf 1098999269854716114) (lf 1098989369819742230) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 1056895)) (node (node (lf 927837190414786698) (lf 1144009973803499566) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 11584834534455804051482) (lf 17248976946) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14698569931) (lf 134154512793682) (lf 14698569931) (lf 14698569931)) (lf 3326247)) (node (node (lf 100615985488019) (lf 981897979403911246) (lf 100615985488019) (lf 100615985488019)) (node (lf 2105505) (lf 7748542312855034740744) (lf 2105505) (lf 2105505)) (lf 9445732885817342951584) (lf 3375457)) (node (node (lf 99517413531813) (lf 6641539518842936737816) (lf 99517413531813) (lf 99517413531813)) (node (lf 61028197556295) (lf 909817294212382734) (lf 61028197556295) (lf 61028197556295)) (lf 2023543) (lf 1080953530431176720)))) (node (node (node (node (lf 1138821) (lf 927831143637172248) (lf 1138821) (lf 1138821)) (node (lf 828759099802157192) (lf 7822131141761518780444) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 131406606491791) (lf 1098987170259582990) (lf 131406606491791) (lf 131406606491791)) (lf 1693423836756377656)) (node (node (lf 24740152582155) (lf 819747502097350696) (lf 24740152582155) (lf 24740152582155)) (node (lf 16443154597) (lf 945844442500841494) (lf 16443154597) (lf 16443154597)) (node (lf 122609976631447) (lf 16374874138) (lf 122609976631447) (lf 122609976631447)) (lf 3547567)) (node (node (lf 7674638256168252850316) (lf 981884785264377910) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12684992669) (lf 7305541231908302716936) (lf 12684992669) (lf 12684992669)) (node (lf 9298154428528259072156) (lf 134156391399462) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3391803)) (node (node (lf 32437673631771) (lf 1135024766928781398) (lf 32437673631771) (lf 32437673631771)) (node (lf 1468220762355195910) (lf 891789696731136012) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 16913105068) (lf 3309943))) (node (node (node (lf 11074084997) (lf 878301993364799516) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 8855274920576303972398) (lf 1433647) (lf 1433647)) (node (lf 7583965201) (lf 1071939182068449302) (lf 7583965201) (lf 7583965201)) (lf 139654889947322)) (node (node (lf 112711552868493) (lf 819749701120606252) (lf 112711552868493) (lf 112711552868493)) (node (lf 135252682399894) (lf 11007172646) (lf 135252682399894) (lf 135252682399894)) (node (lf 5973401625) (lf 134154512121882) (lf 5973401625) (lf 5973401625)) (lf 3277079)) (node (node (lf 12147990675) (lf 1135014320964337722) (lf 12147990675) (lf 12147990675)) (node (lf 12819325087) (lf 8781325793804024987656) (lf 12819325087) (lf 12819325087)) (node (lf 17114587351) (lf 1108016358136594482) (lf 17114587351) (lf 17114587351)) (lf 3424585)) (node (node (lf 14832345229) (lf 6420151563962208682000) (lf 14832345229) (lf 14832345229)) (node (lf 972891882211819656) (lf 945832893065084940) (lf 972891882211819656) (lf 972891882211819656)) (lf 139654017433774) (lf 3539325))) (node (node (node (lf 40133852274697) (lf 1116982328255512604) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719377) (lf 76968028749836) (lf 3288719377) (lf 3288719377)) (node (lf 1522266157846519826) (lf 134150485229590) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 14093889002893308837950)) (node (node (lf 81605370723245044522893318) (lf 900827139535339566) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12416622745) (lf 111055640772641) (lf 12416622745) (lf 12416622745)) (node (lf 16711884953) (lf 16375906354) (lf 16711884953) (lf 16711884953)) (lf 3522845)) (node (node (lf 47830836371475) (lf 963882481382768716) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564849) (lf 909801896485896200) (lf 1564849) (lf 1564849)) (node (lf 1827025) (lf 9076870056433054236754) (lf 1827025) (lf 1827025)) (lf 3227987)) (node (node (lf 999903581619609742) (lf 6198808653873847435288) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 51132458688525) (lf 9076473702282449567758) (lf 51132458688525) (lf 51132458688525)) (lf 16443662547) (lf 810737552788455440))) (node (node (node (lf 900812294652559497) (lf 927831144039825438) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16174686377) (lf 141296773939214) (lf 16174686377) (lf 16174686377)) (node (lf 65426915254295) (lf 9076743922658138800150) (lf 65426915254295) (lf 65426915254295)) (lf 2105599)) (node (node (lf 9346855575561) (lf 954862087988478004) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094124077) (lf 945864784204152902) (lf 4094124077) (lf 4094124077)) (node (lf 6241869901) (lf 135256306122870) (lf 6241869901) (lf 6241869901)) (lf 3506473)) (node (node (lf 963870386017198226) (lf 1135020366734786638) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1728707) (lf 9076743914961557405704) (lf 1728707) (lf 1728707)) (lf 16241934498) (lf 3490145)) (node (node (lf 810740302977712260) (lf 7600770210677578252312) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 100948774286038799349235726) (lf 1107975677817045006) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 69826975031351) (lf 1144003925214478352)))) (node (node (node (node (lf 1204363) (lf 1080953530968047640) (lf 1204363) (lf 1204363)) (node (lf 163830319906826) (lf 9150296715071022415900) (lf 163830319906826) (lf 163830319906826)) (node (lf 8781650092566125297806) (lf 1098989369282871310) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16712114393)) (node (node (lf 42334217805837) (lf 918826693899681832) (lf 42334217805837) (lf 42334217805837)) (node (lf 34638307680295) (lf 10804936730) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804653068439) (lf 115454224252954) (lf 135804653068439) (lf 135804653068439)) (lf 3244301)) (node (node (lf 1812127763) (lf 1135014320695902262) (lf 1812127763) (lf 1812127763)) (node (lf 4228341815) (lf 738668413341253640) (lf 4228341815) (lf 4228341815)) (node (lf 6376087583) (lf 945864778902454322) (lf 6376087583) (lf 6376087583)) (lf 3440961)) (node (node (lf 50029859659787) (lf 1117012565295038554) (lf 50029859659787) (lf 50029859659787)) (node (lf 113263121064130) (lf 90169349128204) (lf 113263121064130) (lf 113263121064130)) (lf 69826572574767) (lf 3424633))) (node (node (node (lf 1006706695) (lf 918823944650850332) (lf 1006706695) (lf 1006706695)) (node (lf 7449468967) (lf 7896107283534492270646) (lf 7449468967) (lf 7449468967)) (node (lf 14027448465) (lf 90170020216854) (lf 14027448465) (lf 14027448465)) (lf 208915800236092)) (node (node (lf 7527046280383705464964) (lf 927848737165393964) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3825655833) (lf 11006910514) (lf 3825655833) (lf 3825655833)) (node (lf 8120901705) (lf 135256305745946) (lf 8120901705) (lf 8120901705)) (lf 3424537)) (node (node (lf 14295670941) (lf 954873083104755784) (lf 14295670941) (lf 14295670941)) (node (lf 17114325175) (lf 909801896485797896) (lf 17114325175) (lf 17114325175)) (node (lf 17114587295) (lf 8781596043866528170054) (lf 17114587295) (lf 17114587295)) (lf 3162443)) (node (node (lf 17044242358287) (lf 7895891089861657165840) (lf 17044242358287) (lf 17044242358287)) (node (lf 1486230763086635018) (lf 9076689873965052117004) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 13577380161132323012656) (lf 3441023))) (node (node (node (lf 79791760605869319544422404) (lf 756694358199435294) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7583703085) (lf 88520081686540) (lf 7583703085) (lf 7583703085)) (node (lf 8929206032956583854226) (lf 945838390623223830) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 17114783967)) (node (node (lf 96217938927759) (lf 927848737299611694) (lf 96217938927759) (lf 96217938927759)) (node (lf 16711622809) (lf 16375881766) (lf 16711622809) (lf 16711622809)) (node (lf 51133398212635) (lf 1071965573972082758) (lf 51133398212635) (lf 51133398212635)) (lf 3473695)) (node (node (lf 84022336846697872777953286) (lf 1117004868713644108) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1548465) (lf 1107960283042988040) (lf 1548465) (lf 1548465)) (lf 1810641) (lf 3391829)) (node (node (lf 270365) (lf 7379400274593406222360) (lf 270365) (lf 270365)) (node (lf 14832738507) (lf 891790796242763790) (lf 14832738507) (lf 14832738507)) (lf 139104933028053) (lf 900809545336029200))) (node (node (node (lf 106507) (lf 963859941058854942) (lf 106507) (lf 106507)) (node (lf 1378133375436881971) (lf 909805195020738574) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 65427317907479) (lf 11006165018) (lf 65427317907479) (lf 65427317907479)) (lf 3195139)) (node (node (lf 82209907429036952849072136) (lf 1116991674574110772) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094074909) (lf 1071967769371164705) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 130849266090022) (lf 6241820701) (lf 6241820701)) (lf 3260715)) (node (node (lf 10330573015638421454856) (lf 963886881576763476) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 696393) (lf 5534662810227242549260) (lf 696393) (lf 696393)) (lf 16711753897) (lf 3244399)) (node (node (lf 1324087979945549830) (lf 7527046284777389129752) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 114912858300559) (lf 945833992576614414) (lf 114912858300559) (lf 114912858300559)) (lf 136905775538391) (lf 878288798956634136)))) (node (node (node (node (lf 1597587) (lf 734173611149213724) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 7379472335485979164702) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465229) (lf 1099009160492466190) (lf 5436465229) (lf 5436465229)) (lf 17114833139)) (node (node (lf 95117487743115) (lf 954855490918711336) (lf 95117487743115) (lf 95117487743115)) (node (lf 65424633159703) (lf 111055640731674) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571222) (lf 909835981346619418) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260687)) (node (node (lf 5570256915) (lf 927843788759089210) (lf 5570256915) (lf 5570256915)) (node (lf 4228309039) (lf 7453124191697502322696) (lf 4228309039) (lf 4228309039)) (node (lf 8523604047) (lf 945866977925742642) (lf 8523604047) (lf 8523604047)) (lf 3547567)) (node (node (lf 85232590831888008332066826) (lf 1135039060579942512) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4899528713) (lf 1071946880663797772) (lf 4899528713) (lf 4899528713)) (lf 1648386740299874350) (lf 3187075))) (node (node (node (lf 1543626759) (lf 954852741669879836) (lf 1543626759) (lf 1543626759)) (node (lf 131403519221903) (lf 90170759118856) (lf 131403519221903) (lf 131403519221903)) (node (lf 16174948553) (lf 1071946881334886422) (lf 16174948553) (lf 16174948553)) (lf 2072821)) (node (node (lf 1171471) (lf 1080958479508570156) (lf 1171471) (lf 1171471)) (node (lf 8120639541) (lf 111061681578058) (lf 8120639541) (lf 8120639541)) (node (lf 14564384969) (lf 115459727441958) (lf 14564384969) (lf 14564384969)) (lf 3244315)) (node (node (lf 954862087250788484) (lf 981894680869027912) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 9371806279240076607646) (lf 90169080692744) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 761945) (lf 9076870049835984470086) (lf 761945) (lf 761945)) (lf 3293515)) (node (node (lf 86441664369572614550765582) (lf 6420178585559972954128) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 113813212455051) (lf 675618011176157198) (lf 113813212455051) (lf 113813212455051)) (lf 16175194289) (lf 734170311808974864))) (node (node (node (lf 92919001391241) (lf 810737553727979550) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879702701) (lf 945844441829752844) (lf 11879702701) (lf 11879702701)) (node (lf 14564368595) (lf 7453376400973216923670) (lf 14564368595) (lf 14564368595)) (lf 17114587327)) (node (node (lf 113810124955787) (lf 981880387217866798) (lf 113810124955787) (lf 113810124955787)) (node (lf 4094124059) (lf 111055640870945) (lf 4094124059) (lf 4094124059)) (node (lf 14832853203) (lf 1071967772995338314) (lf 14832853203) (lf 14832853203)) (lf 3211559)) (node (node (lf 100615582834835) (lf 954876381639639118) (lf 100615582834835) (lf 100615582834835)) (node (lf 1515681) (lf 134149545803784) (lf 1515681) (lf 1515681)) (lf 2105561) (lf 3424599)) (node (node (lf 1319069) (lf 8043483061248158040088) (lf 1319069) (lf 1319069)) (node (lf 14832738445) (lf 134149948260366) (lf 14832738445) (lf 14832738445)) (lf 1135043461982863540) (lf 954852740864573456))) (node (node (node (lf 5033287691) (lf 1080953531370700830) (lf 5033287691) (lf 5033287691)) (node (lf 1482805) (lf 1157555955648282638) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215052822) (lf 115459727441946) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3260675)) (node (node (lf 114908697059469) (lf 900827140072210486) (lf 114908697059469) (lf 114908697059469)) (node (lf 8389107741) (lf 134156391817326) (lf 8389107741) (lf 8389107741)) (node (lf 14832853205) (lf 945864778902454310) (lf 14832853205) (lf 14832853205)) (lf 3195187)) (node (node (lf 10268893321) (lf 1135023665269669972) (lf 10268893321) (lf 10268893321)) (node (lf 5704884229) (lf 7305550241306580729868) (lf 5704884229) (lf 5704884229)) (lf 16644636840) (lf 3441009)) (node (node (lf 1333096279248805896) (lf 7896107267041817853976) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 122609439695047) (lf 891790796242960398) (lf 122609439695047) (lf 122609439695047)) (lf 140204310192311) (lf 783715955561054232))))) (node (node (node (node (node (lf 90119) (lf 878304192119652376) (lf 90119) (lf 90119)) (node (lf 11342749833) (lf 7379409283991684235292) (lf 11342749833) (lf 11342749833)) (node (lf 131406606491847) (lf 1107963581577969678) (lf 131406606491847) (lf 131406606491847)) (lf 2039929)) (node (node (lf 13624254603) (lf 1144003926154002462) (lf 13624254603) (lf 13624254603)) (node (lf 12685058213) (lf 891795198249058326) (lf 12685058213) (lf 12685058213)) (node (lf 135804250415255) (lf 108856349081626) (lf 135804250415255) (lf 135804250415255)) (lf 3449251)) (node (node (lf 114908697043081) (lf 954863187500105782) (lf 114908697043081) (lf 114908697043081)) (node (lf 12685058221) (lf 630578716367486984) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 1107996566926999590) (lf 14832803997) (lf 14832803997)) (lf 3391797)) (node (node (lf 12416393353) (lf 1080981571400237142) (lf 12416393353) (lf 12416393353)) (node (lf 47834058006599) (lf 675616912469835788) (lf 47834058006599) (lf 47834058006599)) (lf 16913400012) (lf 3211639))) (node (node (node (lf 106501) (lf 878297595318222876) (lf 106501) (lf 106501)) (node (lf 11611185293) (lf 7379517371482252951582) (lf 11611185293) (lf 11611185293)) (node (lf 7583965261) (lf 82466727739414) (lf 7583965261) (lf 7583965261)) (lf 17114554555)) (node (node (lf 112709673787525) (lf 1134999476013858856) (lf 112709673787525) (lf 112709673787525)) (node (lf 135252682408119) (lf 16375881754) (lf 135252682408119) (lf 135252682408119)) (node (lf 5973401685) (lf 1071967769371164698) (lf 5973401685) (lf 5973401685)) (lf 3490065)) (node (node (lf 10537345171) (lf 1080971125435793466) (lf 10537345171) (lf 10537345171)) (node (lf 8523341855) (lf 675614714251886600) (lf 8523341855) (lf 8523341855)) (node (lf 17114587355) (lf 134154512121906) (lf 17114587355) (lf 17114587355)) (lf 3260743)) (node (node (lf 85837127663781805736280076) (lf 5756068777307456864272) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13490512009) (lf 1107962482066243596) (lf 13490512009) (lf 13490512009)) (lf 139654084813006) (lf 3441021))) (node (node (node (lf 4765048839) (lf 981891931620196380) (lf 4765048839) (lf 4765048839)) (node (lf 130854635823246) (lf 725157614727577612) (lf 130854635823246) (lf 130854635823246)) (node (lf 50033618231379) (lf 909809593067290646) (lf 50033618231379) (lf 50033618231379)) (lf 16980549853)) (node (node (lf 81604190059559036492267526) (lf 878301994572759086) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12416639129) (lf 135250937389174) (lf 12416639129) (lf 12416639129)) (node (lf 14564368537) (lf 111061680865330) (lf 14564368537) (lf 14564368537)) (lf 3391773)) (node (node (lf 47830836387863) (lf 1144024267454660680) (lf 47830836387863) (lf 47830836387863)) (node (lf 96718788214909369626001440) (lf 134151425556488) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 106390194915959185433296928) (lf 9076870052035007725642) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3440975)) (node (node (lf 855771900802154638) (lf 7822131135164449013776) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 981897982089117834) (lf 7748308128972945932302) (lf 981897982089117834) (lf 981897982089117834)) (lf 16174948529) (lf 756694357259911184))) (node (node (node (lf 900803498022609028) (lf 900827138461597726) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11879686289) (lf 90169483206670) (lf 11879686289) (lf 11879686289)) (node (lf 1761367) (lf 9076707893861119770646) (lf 1761367) (lf 1761367)) (lf 1056893)) (node (node (lf 927837191354318991) (lf 819754099167117364) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12752224443) (lf 135247849472033) (lf 12752224443) (lf 12752224443)) (node (lf 999920078253867210) (lf 1108000968060878930) (lf 999920078253867210) (lf 999920078253867210)) (lf 3375401)) (node (node (lf 118209782210711) (lf 981897981551394894) (lf 118209782210711) (lf 118209782210711)) (node (lf 9445588753034933305504) (lf 1098989368880218120) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1990851) (lf 3408225)) (node (node (lf 95119098552453) (lf 6862900447727854010392) (lf 95119098552453) (lf 95119098552453)) (node (lf 43435743043599) (lf 945846091231412238) (lf 43435743043599) (lf 43435743043599)) (lf 69827109511255) (lf 1116982327450206224)))) (node (node (node (node (lf 1204357) (lf 954852741401444376) (lf 1204357) (lf 1204357)) (node (lf 3959808045) (lf 7895918118056491204636) (lf 3959808045) (lf 3959808045)) (node (lf 8781650092566125297862) (lf 9076689875064563744782) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16712130805)) (node (node (lf 24740957921293) (lf 837761900606865448) (lf 24740957921293) (lf 24740957921293)) (node (lf 1098981675520925860) (lf 134151224344598) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 135804116164807) (lf 135247849373722) (lf 135804116164807) (lf 135804116164807)) (lf 3178761)) (node (node (lf 7674638256168252850312) (lf 1080963977066709046) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16980091053) (lf 1098955284019249160) (lf 16980091053) (lf 16980091053)) (node (lf 1826911) (lf 1108016358136594470) (lf 1826911) (lf 1826911)) (lf 3350935)) (node (node (lf 50029859676187) (lf 1144031964036055126) (lf 50029859676187) (lf 50029859676187)) (node (lf 1468220762757849094) (lf 1071933684510310412) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 138554572898476) (lf 3342711))) (node (node (node (lf 1155205) (lf 837759151358033948) (lf 1155205) (lf 1155205)) (node (lf 3288719399) (lf 9371783754641110941742) (lf 3288719399) (lf 3288719399)) (node (lf 14027448525) (lf 134150485131286) (lf 14027448525) (lf 14027448525)) (lf 138554707230906)) (node (node (lf 112711552966797) (lf 900827139401121836) (lf 112711552966797) (lf 112711552966797)) (node (lf 1515577) (lf 17248321574) (lf 1515577) (lf 1515577)) (node (lf 5973385289) (lf 1108000964973576218) (lf 5973385289) (lf 5973385289)) (lf 3293463)) (node (node (lf 12147990681) (lf 1144016570873266234) (lf 12147990681) (lf 12147990681)) (node (lf 17114325179) (lf 9076473698983914684424) (lf 17114325179) (lf 17114325179)) (node (lf 14967038111) (lf 135256305745970) (lf 14967038111) (lf 14967038111)) (lf 3457353)) (node (node (lf 14832607389) (lf 6862873421732043227152) (lf 14832607389) (lf 14832607389)) (node (lf 1663051) (lf 134149814239244) (lf 1663051) (lf 1663051)) (lf 1974385) (lf 3359103))) (node (node (node (lf 40134926016521) (lf 1134996726765027356) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583703087) (lf 88520081489932) (lf 7583703087) (lf 7583703087)) (node (lf 120410953392339) (lf 1107967979624382486) (lf 120410953392339) (lf 120410953392339)) (lf 14093889002892771967038)) (node (node (lf 87420906365067) (lf 918829992434565166) (lf 87420906365067) (lf 87420906365067)) (node (lf 16711622837) (lf 115459526115366) (lf 16711622837) (lf 16711622837)) (node (lf 1794139) (lf 135250937036850) (lf 1794139) (lf 1794139)) (lf 3359007)) (node (node (lf 47832446984211) (lf 963882483530252364) (lf 47832446984211) (lf 47832446984211)) (node (lf 1564833) (lf 945830694041731080) (lf 1564833) (lf 1564833)) (node (lf 2105567) (lf 1108019662845558866) (lf 2105567) (lf 2105567)) (lf 3277139)) (node (node (lf 8191210140627843072142) (lf 6346382606463792283672) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12249052440094493458444) (lf 90169483149326) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 2023667) (lf 819744752043212816))) (node (node (node (lf 1138699) (lf 927848736225869854) (lf 1138699) (lf 1138699)) (node (lf 16174686353) (lf 78068681285646) (lf 16174686353) (lf 16174686353)) (node (lf 65426781003847) (lf 1099009161029337110) (lf 65426781003847) (lf 65426781003847)) (lf 2105597)) (node (node (lf 82208726765350394861289480) (lf 963869287243235380) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4094124061) (lf 1157555959406379078) (lf 4094124061) (lf 4094124061)) (node (lf 8389369947) (lf 108856349179942) (lf 8389369947) (lf 8389369947)) (lf 3522857)) (node (node (lf 963870386419859607) (lf 1135020368882270286) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 5704884297) (lf 1099009160089813000) (lf 5704884297) (lf 5704884297)) (lf 16712081609) (lf 3514795)) (node (node (lf 810742502000967812) (lf 7895918115857467949080) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 100949364644900102929465358) (lf 78068681326606) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1684415537923153974) (lf 734172511369134104)))) (node (node (node (node (lf 1335435) (lf 1116982327987077144) (lf 1335435) (lf 1335435)) (node (lf 163831125213194) (lf 9371657643955939688476) (lf 163831125213194) (lf 163831125213194)) (node (lf 8781650092566125265038) (lf 9076707889463073259534) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16712114361)) (node (node (lf 80999653353768227677749252) (lf 918841537642201128) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 30239992635415) (lf 108856349040666) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116066455) (lf 130849266090010) (lf 135804116066455) (lf 135804116066455)) (lf 3260685)) (node (node (lf 3422740499) (lf 1144014371850010678) (lf 3422740499) (lf 3422740499)) (node (lf 4228341807) (lf 639585916427550728) (lf 4228341807) (lf 4228341807)) (node (lf 6376054863) (lf 1071965570347876402) (lf 6376054863) (lf 6376054863)) (lf 3473729)) (node (node (lf 50031738740763) (lf 1135026963804553306) (lf 50031738740763) (lf 50031738740763)) (node (lf 117661167575234) (lf 891802895568650252) (lf 117661167575234) (lf 117661167575234)) (lf 62129856700463) (lf 3449251))) (node (node (node (lf 1543577607) (lf 918841536836894748) (lf 1543577607) (lf 1543577607)) (node (lf 7449468943) (lf 9298122893429356281928) (lf 7449468943) (lf 7449468943)) (node (lf 14027432137) (lf 891802896239738902) (lf 14027432137) (lf 14027432137)) (lf 1711438235534327868)) (node (node (lf 7527046286980976582794) (lf 963864889196724268) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8120639543) (lf 108862658322502) (lf 8120639543) (lf 8120639543)) (node (lf 5973286937) (lf 11006263334) (lf 5973286937) (lf 5973286937)) (lf 3473689)) (node (node (lf 810733705035399300) (lf 954873085252239432) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12819226783) (lf 945830694041632776) (lf 12819226783) (lf 12819226783)) (node (lf 778333) (lf 1098993771087544390) (lf 778333) (lf 778333)) (lf 3195211)) (node (node (lf 86441664234464075638292494) (lf 5829873768000938803216) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1486237360156401674) (lf 7748542315054057996300) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 1657395039200477232) (lf 3473791))) (node (node (node (lf 84122371432581) (lf 774708756708950046) (lf 84122371432581) (lf 84122371432581)) (node (lf 3288670225) (lf 891789696731193356) (lf 3288670225) (lf 3288670225)) (node (lf 8929206034056095482002) (lf 1071939182068645910) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 17114783935)) (node (node (lf 113810124972175) (lf 954858789453594670) (lf 113810124972175) (lf 113810124972175)) (node (lf 9150418326558640242840) (lf 135250735710246) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 50033349713947) (lf 134153707487302) (lf 50033349713947) (lf 50033349713947)) (lf 3490079)) (node (node (lf 84023517546408279848181778) (lf 1135019267223158860) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 1548449) (lf 891787497708077064) (lf 1548449) (lf 1548449)) (lf 2105565) (lf 3424597)) (node (node (lf 270361) (lf 7526974227183351070744) (lf 270361) (lf 270361)) (node (lf 121509793849485) (lf 909805195020681230) (lf 121509793849485) (lf 121509793849485)) (lf 139104933028021) (lf 918823943845543952))) (node (node (node (lf 5033271307) (lf 963877533244899358) (lf 5033271307) (lf 5033271307)) (node (lf 1378131176279400466) (lf 1157536164438687758) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 65426780905495) (lf 11006263322) (lf 65426780905495) (lf 65426780905495)) (lf 3219847)) (node (node (lf 82209907429036952849055752) (lf 1144013272338382900) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8389107765) (lf 1157555959674814538) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 16374972454) (lf 8389369933) (lf 8389369933)) (lf 3309867)) (node (node (lf 10330573028833030774806) (lf 981901277938794580) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 5704851461) (lf 738668413609689100) (lf 5704851461) (lf 5704851461)) (lf 16644964552) (lf 3285391)) (node (node (lf 1324087980348203014) (lf 7895981166252251250712) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 131405666967751) (lf 1071934784022036494) (lf 131405666967751) (lf 131405666967751)) (lf 140204444672215) (lf 756694357796782104)))) (node (node (node (node (lf 873787397950750852) (lf 878288799225069596) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11879686309) (lf 7527046288075924013086) (lf 11879686309) (lf 11879686309)) (node (lf 5436465225) (lf 9076870019049658892302) (lf 5436465225) (lf 5436465225)) (lf 17114833115)) (node (node (lf 112709673787531) (lf 963862690173468712) (lf 112709673787531) (lf 112709673787531)) (node (lf 93696104730989123407855654) (lf 111061479538714) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076770979996205891734) (lf 945864778902454298) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293455)) (node (node (lf 5570453523) (lf 963872585778118714) (lf 5570453523) (lf 5570453523)) (node (lf 4228309023) (lf 1098956383530893320) (lf 4228309023) (lf 4228309023)) (node (lf 6375989279) (lf 1071967769371164722) (lf 6375989279) (lf 6375989279)) (lf 3342661)) (node (node (lf 85232590957988797898440714) (lf 1144046257687216240) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12101460473106039095304) (lf 1107975677682827276) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 140203907735759) (lf 3219847))) (node (node (node (lf 2617368583) (lf 954870333855924252) (lf 2617368583) (lf 2617368583)) (node (lf 131404458745999) (lf 88519813152776) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027399313) (lf 134151425671190) (lf 14027399313) (lf 14027399313)) (lf 16980549853)) (node (node (lf 25840603766799) (lf 1116987276527599660) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825541145) (lf 111061681315914) (lf 3825541145) (lf 3825541145)) (node (lf 16711885015) (lf 130852890460198) (lf 16711885015) (lf 16711885015)) (lf 3277083)) (node (node (lf 954862087519223940) (lf 1080973872671359048) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 516129) (lf 891802895300214792) (lf 516129) (lf 516129)) (node (lf 761889) (lf 1108019662040252486) (lf 761889) (lf 761889)) (lf 3342667)) (node (node (lf 105014031999119) (lf 6641539514444890226704) (lf 105014031999119) (lf 105014031999119)) (node (lf 120410282221707) (lf 675618011981463566) (lf 120410282221707) (lf 120410282221707)) (lf 16175194321) (lf 878285499884830736))) (node (node (node (lf 110511187435657) (lf 819744752982736926) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702697) (lf 1157540562351046668) (lf 11879702697) (lf 11879702697)) (node (lf 16443416787) (lf 7748524306153106620438) (lf 16443416787) (lf 16443416787)) (lf 140204310388959)) (node (node (lf 113811198828687) (lf 1080959579020197934) (lf 113811198828687) (lf 113811198828687)) (node (lf 4228341811) (lf 115459526115378) (lf 4228341811) (lf 4228341811)) (node (lf 14832853195) (lf 134153975922762) (lf 14832853195) (lf 14832853195)) (lf 3227943)) (node (node (lf 100615985504407) (lf 954876383787122766) (lf 100615985504407) (lf 100615985504407)) (node (lf 2105529) (lf 1107960283043086344) (lf 2105529) (lf 2105529)) (lf 1777825) (lf 3359067)) (node (node (lf 1319065) (lf 8855139800492854706200) (lf 1319065) (lf 1319065)) (node (lf 990906280989769868) (lf 90169483247630) (lf 990906280989769868) (lf 990906280989769868)) (lf 1117027414004367540) (lf 963859940119330832))) (node (node (node (lf 221195) (lf 1116982328389730334) (lf 221195) (lf 221195)) (node (lf 1387141674337476658) (lf 90170020077590) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 135804250415315) (lf 130852890460186) (lf 135804250415315) (lf 135804250415315)) (lf 3293443)) (node (node (lf 97316511015049) (lf 918834390481076278) (lf 97316511015049) (lf 97316511015049)) (node (lf 12685107381) (lf 141303620681838) (lf 12685107381) (lf 12685107381)) (node (lf 14832853197) (lf 134153706717222) (lf 14832853197) (lf 14832853197)) (lf 3227955)) (node (node (lf 14563877015) (lf 1135023667417153620) (lf 14563877015) (lf 14563877015)) (node (lf 630789) (lf 8781289767206029213708) (lf 630789) (lf 630789)) (lf 16980517069) (lf 3457393)) (node (node (lf 97318121808009) (lf 7896134288639582126104) (lf 97318121808009) (lf 97318121808009)) (node (lf 131405532717255) (lf 909805195020877838) (lf 131405532717255) (lf 131405532717255)) (lf 1144050661371822294) (lf 878297595049787416))))))
set_option maxRecDepth 524288 in
private def p27015 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdb422b43c786d60f1a1e0c36b07810f161b583c48cc719b4331461b8ce2186a0f5c1e303d507a60f181e883df078c0f741cd83b60732734c1e11cd137ce1868df28e2b0d1c38a86e98f2e1ba2743c27b0dea085a388c711068d1c6e1a3871d0e351c0613d82190deb1bd43804e8588160e626cdc08501f202d220cc3b91bae1132209c11f1b35091e20c854d08250916122834d048d1a6e03c869a8df71ec437d46d9808e1b62741c11f08911dfe21685470ed61e043bf8e249d03174c2b64a7795d60f9453b467d8cfa002a73fc0ed019539f614884671b011a7e3b1869e95ef11dc1c746798cf2002a3c5c7770f152bae5758af715dd392e1198e4a9cf735943784aeb87d20fac5754af787ce2bda3bac38f0b361dd43924dad808e36b46aa47758f121dd273ccd83077139de0fb867f801619fc3714d81808e360273ac00b1ad21bcc33c4e7388e201143cf4e5d808a11dc3cfc38f0e47002c391879f0ce937fe3cf8dfe8ee71e7c3b94d819b6607da6bbcd77042d1a6e08a81b5007a03340058d810d351aee72e86ba9c3b19ac70e4e7184ce0432737c5270cc539b629684989cd7357c1094e69888209bc0874dfb885e37ea733c43709fe15922dac66b0b69399621f810c82830bf431c413b8282003c09d4e63897a14ac21885649cc315bc2b880688d4b151c35281bc9cbf12b40a3817683db00cc0f641a983b2024427c81a885f3075417c808f035118ee33384f30c75395602e80e08db31b940fa45578aae1b6270fce1f074e0d7c1b18e549cbb1c7439946b98d721dbc37681fc9cb715842ae83ac9cb31e0c353c76f0d4d395e12d842d01e539561068e208d17075c16084b90d1605da365c76f0d95394e2e4856c9c470da42b646d98cde19b431645578cde19b42ab854f09ce174c315468d8d1a1b626e2cdc50b6d1d5e3d386878d0e1d5c22d463785fa13ec31b8e230c11394617e84fb03aa06a2375c7810dd51ad63cb86b49c9f1c541a34e4d8816169a345c6b90d161e6c3064e3f83ae05ec07b86b50f2e1a8a70cc1d509f60bf470c8e3e8e171a343854e4b846e2b4a724c79b1c8f1dbc35c4e45849e16da721c089003d39060b18dd89c7f0bf40d44e3d8246114a352c6cf0ec91a2634486a49c771dec367c7b10d9d1e1e37e87098f3e1e1a13fc70904fd38e63708d8704ed38de0be812102d938d61038e309c67027400f4e3183c607b2717c1350bb538b6146803303dd0d962b0836506c601840884e2b8d121dfa714c7990e5f1e043974e278e5a1e5c3be46ef8d1a1bba712c25b085a16da711c7930f471e943d14e218ce619c42bc4e1f8ce219cc2bb47098e121e5c3d34e1d84b216da70dc6730cde15842ab836306b208ac1ef858e9c331b2c34587ab0c7536c603e83b49b1f047c6c7479d889a1d3e005874f0eee19f236dc0530db61a3e3ce868e8dcb1b946d8838c9c2f19b429885649c2b14040d84e13865a0732708c26503ca08321ccc3690731383e21b83ac9c17151c705864c9c1b151c6e58e0b8f5e1d926fec1dd1bf938261b6849a9bfb14046fe460b868e182c38a4e0783ba0c0c19483669bf337e42734e0586b60d2c1204e03818603044f14e018b9615b26ffc723071937f629285649bf70eec20849f993da02fc4fc47138e260d1a6fcc5d308a537be6f783469bef078c10641c983b607226fac5cf0bfd182e30587958d0e1e526f9c1dd0a1202bc0d847558f4a1d523b6c68b0eda151a6f8c54b082137be38887af8f621eba6f6c3bb09cd1aa63cf86a88e0f1e9438346bd8f121af2529ca5314a20d9a6f5c265060e07941154de98f2e1c226f3c5cf0ad937960f28de3860e0a3a6f0c2cb026d377e183826506cd071e0ed81c69bbb14a42734ddb86520b9a37ac7770de9062e0ef84cb031537660ef818a9baf1ce43a64dd5819a374e6e787249ba336842264dcf8f121a6a33bc7230cee1cdc1da4dcd8ca6181233dc69b0cf61b7c0f9439386d20e4a328c6650a3a19426e5c6650ca11b1e3d286c69b9319ac6e3c5b51b8b0d1c3bf87810e2d1d663d887589b871dec3a2c7b10e8935de6bb8d7a9b8308546dfcd7d0de136f637086ad8eee1ab26d6cdad07151ca63b187289b770ee46bb82189b7301ec11982188df31cac10c86858d0a1be26dbc6f70d03002c33fc6810cfd35be6b7838a9b6b1a143724db38dca0e3c6d8c6850e551a663cf86988dbb1b740fb4daf808e19cc33885770af20e6c0fc838b03e636b639487630dc536ae019801e9b5311346d3cda1071d3696339866d0b4d368e237838f1aae3686391879f0e95367e173862c8e731e2439c4d9d853209ea6cdc29908de363a6ccc2791b1a112a3a8c7630ea1365e3bb874e9b2b011c0fa4d93846a08526c8c121003d363e226827b1b1b1d443b187028dbb1b7433b86fd04f5362e37e879f00861b740fa4d89825a007a348c79d0d21361e3bb87009b0b0edc6c1c00b0e7236063c486789aff03e404280e49afb35740f94d7b81060eda6bcc73d077135de37b873d8ec61cf26bac081077135ce1f283b91ae30e3c6b7cd650e6d35b6171827a9ad7021400f4d6980fe08626b3c6f7043135963cf87228de71e243794d61808e35826b1c2351ab235860fb8d5f8de235763cf86dc9ab70f941c74d5980fe08d410c4d57823a11326aac04703ed354e21482590b69) (q (ReplayFast.packedGroup 6 0xd447314dbb86a237f2398c3510e6136be1a88e068acb0d442b2436786a20d9a6d2c02903062b926cfc0410715366e26783e1078d084e75082129b333c7c2da4d798a420c9c7054aff864e193a577c7af0c9d2bae22784e695cb03e403346c98d9606920d3c1a71cae1a243644ad3845a1c02561c5b51cb203d255cc497054d2abe0148d9a955335941c5469f8d3e0332339c04d1c7d19c61f380411ade36c2336c0811c8915862e7849c8abb06e41b1c68d0a8d0d6614c8d8086a30d6411686730ce215842ae836306a215e42bb866d075a090c1038da507c22abc6d78ab894fb020c6dd4a6d823e3662516c083145928be0fc8eec945b3ae41da466d86b219cc336836306a2090c7268240847308e401f81f2945700ac00f477191ca164c46f466f8f461c622abce251cb2395a1afcd790ded0d661ac835f06d23bec70f835e8a9f0f241b2c08307690d66339866f0b0e19b41ac83510aae0d941dd8d9e86cb0d942e5854f06b20d441738a2d0ee228aa516cae505c62aa23b8c6730cda1dc451743658cde19cc2c3855707b2153c1af8e2114da022420080e506ca0e5234ac0710d291dc62c98a2c8aaf0d641a882e70aad0ef61de801e8a9f0d7c1b48f1715861e9457f435f9e321dc41af8f171e322bbc5698aeb14fa19c433985770ac2153c2078d7f1cb52bae5758e1a86bf3c641af87709c37392c6d74a6d846e08d453647718ce219cc2bc85770ac215741d682071c350d7e33886730af215dc78c85611e2e153c2078e5b040e1dc411a835f15711dc633986710aee15e472d8207155d0d7e33886730af20d8c1af8daf041a35fc3b84f1f9c561eda78ec08707b20f0a78dc07504293c6633986710cde15842ae836306b215dc2c485870af20eb41ec820704553c5e339866d0b5116962d286629e2b06c4184813c9e27141c18181b09e230cdc0e64f0f8e460e2a786c39b0af53ace08d8eb29e170cc4784c2c7054d3c1e01c804316513c161f283b48deb07ac718821b04fa1bd2759c2e31d653c0e298840e9ddf047c7774f0185e218e43d187129ab70a446ad4eff9b6e085a77ec32d05cd3bee0f1856c9df30a6c08b827a9d43086c7504ef785fe0b9a77ac28d1c613bce183825d06cd297e01981ea94bb297c52e836695472a8c55083669c5b078c7164ef19b6e085274ac1f91d293bbe14c82769ddb09f47184eeb843607aa774c04303e93af608c8473053a3af2755c46f1d553b9e21983949dcb37bc3274ee3840a0a161428e309dc300c46b54edf840e0e9c2bd4edd88ce0e5a57bc11b15ed3ae675c873e9db70b8c3804ed9804a2cea76bc02902193b5601280370cf102ee6c3867c816f02ec00680b69da704540054e6f8c5e18ac19a8e6e9da300a40354ecf8592186a37ac2170dea09e2156c90905570ab41a582aa9d9b046c1718d9c9d97133c1e48d7a9d930a6459344e18af615dc169861a89bb137427085649d8f174c22b4d5b84fa09da33bc3e50cee356a762cdd7089517ce32585f29d8700ec1c64ec1862218ba701c4d71c051a7e34f86f69d7f1d3c2244ebd8086056a75dc29d008607da75cc68504293ade01d8b249d6b1aa40ad4eb385321c02758c6d7068d3abe1f081b301d13ab6119803f03ed3aae023838c8e931d243b34ea9897e186a753c17d005601aa752c23304293a8e07c80689d4307e40f54d7180820f9c6b883b49d3f1ab433e4e9d8d021c0c13b4e9b899a04f274cc7931d2f1e8c31c4e9584fa07a2749c04507193a4622c827d0bbd3a3e0128b229d1b11bc2398c369d170ee472fc46707c20e62722c4d7072a0e5c1f084671c070ee46eb87889bff00dc3404ddf8b9618fc3174695806a03b401186790d2a02623cbc11f01061e5a57bc2e304f2085c53bc27d043607ba4fcc3690f491ec66ff86748f4b078c700479789ae0b8c1dc827b0e0a1cfa3c4c4d71aad1e0602f810e8eef17cc226864b099e18c231bc6670c6d1dc62c88a768edf011457b476b9c0627e2345c6690d151da60eb8e5e8283199c0a047638cd63912398c2cb1bbd1c7616282a48c1b19a430641a783aa069a0d2c1d503491936332864c8c9f199432740ef83b203ba078c1d901e1182633486088c6b199c31a40f783b203da079c1d901e516ce33585b28b6319ac2d845b78cd616da0bdc1d702f505d60eb817482ef075c0bb417983ae05e2319c6670c6518e633386388d9b1c74366470f8ede1cc236bc76f0dad002e387800a8e0b1c3c38246c38e1e1b0a360c7630d811abe3b186ae8e931e043a447438f021d0a3aec7970eb91cb63cb872c8ec31e943b047418f4a1d02386c7a50e191d7e3d8875e8d7f1ddc35f46958f121a522a3c7710a8d1d9e3b585468ecb1da42a347198ece151a38bc7650a8d0d1e38c83468d071c5c1a3400b8d06002a33ac675001506de0e981b68373074c0dc41bb83a606ea07ac1d901e906f60e981bc9c3b10a470e4dfb8a4a37ea737c66d1cdd39c60f08e709ccb078473241ed83c607b231dc2f70c75395e0ec8e569c4b19ac7124e3d86da38f2744c4c31c1d38560ee8e149c27076c7094e11859638426f2c2cb1bc904460f0811082170784085410f83c2043a086c1e1021906c60ee81b087870dac1e141cf83b6073a0e5c1db0395114e1b684529aa719ac6a9439786d20e5a1cac369072911561b6845488af) (ReplayFast.packedGroup 6 0x3e40584da79b4e112210bc2e3042d40c60908c229b371cac3a98d9aa05f0a6436c502d890e3c7a6e8c4711ba23a4a815c121188540a6237838ca04f048461e502580760e741c5502382423162810c121187d407e3a58d8f0d52064c0ad474f89ae02043a7501d8a921554207438f88e201141c7501b866e072a749c4711d254066237838ea02f15242a9849aa02b0f742b25013801e0e9c0355011851e0c2409c500f83ba0784058500d88e201146d44fb7808a3eda805c2ff051d40261668138a00f06b409c4d8d9b1a1122802c12d0171400e1ed8107016940061d4806887af0ca41b343d387a60f5a761c39d1d853ffe1d180669e430f1c7c68f209ffb194c3144ffb866e16b27fcc4f70ed92f5e5eb8bdb07ca2f525e0cbc105c62ef27fbc337039d3fd60ef81dd026d3fce130810e845308a4110836694db135c1718a6c9fe3194c3004fef89ae0eda7a4c1191e913cf61ff83c71e7a0f0a6cdcd571b360e3a7f6c4fd0a060f12769c0811da53fae017813c9fd3130409e4fe7810e0fcc1e983c280ab04f40b980549fcb366c2264e2189ca3c6471083c69fc70e9c1cb4d8589ae02046c24fe1892e0e5a1ebc3d70ac93f7e79a83c69fbb0ffc78e4fdb84c609027ecc3ff1ecd3cae08c804508e23e64795474f8e9e112a57bc07f15ed3ac60eb8eb09e47047c791477f8cd61dfa553c1d9154d3eae0eb8faa8d3f01ec34f4ef380863bca6bcc1d31af13ace03f8eb28d070c543414afb83b22bea7d1c07f1f451c4e17587129ae301f46b84fbd84b63ef26e2c24f1b893d8e1628f629aef020c6bb4fd7824228aa572c02915c93d5625c8f549b9b173c6e64f1f8b9e3c7a7eac04703e5050627d81408e3b0cc438e4f7781123dda251c5310945259e19d89669d9f12fc7674e638882398a7e9c5b90af13f461a6835b05493f3e27883ce9f7b10b40798e591f793f3623b838c9f9709741204fc98062089c0f54fc7849e16d2341c2eb05621a0a6e2c5970b692c0612f8afd8662090257dc2ed04a61c6a571c6b502f12b5627d8638954f096c2168dc4946313bc31942259f160892512cefb1589286604084d71f3508961128ae316022a9c1ae834f054e2b5414c82e3154e076c0ee8a31144a063c50c4af185c60a6447c4225958a3e3c32985cf154e076c0ee856303c62bf42b6836b06d23c0c57d8af107ca08927e2c1db03be003c0b54aa79f162a9a7e1c3cb076d3f062dc85a69f7f16e42d4448f8ba2123c22b4fbd84b616d27ddce2b0b6d3ee604383d907893ede08b86809f6b081c0324fb3840e07aa7d8c60f0af10d6623783589f5f08cc5164fad87d208dc5164fab8582182e25c860a9f531b241a34d999b32193a57fc52115fd3e9e74c860c9c8f0d1c72381769f4b1d943ae847a9d63051415a8eb103793e8e11a8eb29f433e5c023872b0715377e27f8dde9d4b01ec7524a0783aa07640e989b700be281a7cfc52309352a0e023804502422a0a04bc1d503b201d404b4ed1821a3b440874f9d84ce04427cdc11f0f393e6603f800a9f2f011c0054e038102380a7cac39708620e627c9c005000206d40aa4f91861e09741154f8f8b9e18c234fc69f04313e361e2842f078d3e2e2e5863d0c5d3e261b685cd1df53e1e01a83e91cf13c8e37f874d04f2112c13e8459027d388621785d31c42174c7638f2308a93e160148d6a9f0714941e24a3d873a28f255cc35d03b60d3c0ef8169157205aa7c0c6530b4d3dfe2398d8e82770a3c09d4f7d88e20a5c6c74f7b8e520e2a7bcc1e103b6038a7bbc1e103b610040714a9f953e01bc03f8075149e07840ee83d914a602ca7bac02f01652a7e041807f153d3dce30785dc9ee306940dc86cf0d89294e0178a529c9f1ad47274f6f8a420c9c0dd4f6d817609ea7b5c3e101c5294e1ae835706c20d3c0198a529e8310d47a04f698062089c0f74aeb89fa148c5754f67874e0e527b2c06500d610fc7384f63858638c27b0c06b00ca12f421f85649ebf096c21685b489470da41b5859f0866103a24fc4a30a96127a7aec36d06d20dac29584110ab612627adc36d06d212f424c4f59817e0c8c0de4f5786d20dac21884109eab0b0430449678a6a073a112c86f12ce063c41d4223898612ec1cb421f844a087c1b3421d843a088c1b34f53866a14b47a8c5fd0cc53d3e044840107853d3631e862a9e9710141e140538d1e014a7a4c47108913d1e21f857a9e873d0c7a383e907d6344a7a3cd1f07ce345a7a2c33b0a6a07327a1cc0317fa0f945ff4f4184c203640864f3f824604e22d2c3390b493cf61ca83991e6b148c79a4f3b83de0b2c0f54f39805a080c71846c38d861cfa2d2c5310b493cde2728ec69e6b12f47034f338666059c29781ce9e6314cc29a85ac9e5f099418083669e5b0e442084f2b8ea61122794c07b00153c9e01d804716993c9629781c89e4712ec790c52b0ac93c7e32985fe9e3313941e24f17865a14a40e54ef3852e045c33f81f49d9f17ec7674eed824a12442e884528e270c5415887129d730af43044e678a5e059c19981ca9b57078c6d54e6384de044272dc4bd099605b2726c1ab005e04da725c497073139162dc8e3f0672169a71fc5b90b55388627f850308a9387e2dc858a9c37021c1eb83c29c1700f434c86a9019a397c0ad435186a23bca26ec35109b9381e1a88e669bfb))) (q (q (ReplayFast.packedGroup 6 0x4a459b9071010601ec829906717b1362e7b48fc904fa07e46c58276a0e3003c08980251bfe3bcc3819094a0df2dc465e86fb16e231ac0949081169d2db637d8b71218e044c67390bf20de409c012812916d941be5b890c71a151bee5b8801d00361bec2b646af88e61aba82dc2c5054d40ae19d86628d5f1abc3a88ebd032a1132813c07f05c63db26acc3d916ed2dc683f8b71218e356414b906f21c641c414b80430286007400d8113002a15848338d6317d20b8c82d4d59a06240ac1718ecd05321bfc87186f3209e35648134d8788e60a6c33e8f9b0d5a361c0ad81971df142760908c72a0ff2dc482a8cc0a0e3415466f506f96e241ba2cdc5af0b3541be00e801b0ada172c6405055803a006c70050518436162a76ec32f05cd39d631e907f1f152ef631e85e0974f3c940e483fd07312dc65d390c7003a006c00a8bbd028639d42b08b708423084413d4b7196e2044c0078e8b07020a5c021827320ce3b74756807b0cfd3b7600e87a517b92dc60948edd1ac642045b84edd803a1e9465a4e75977a39d48288015003600740a18ba70ac20a6c089807f05c61c04743821b1c5a419c8694e75977a431c647908102522d525dece751dba2e9c5de90671d663e8c116823320de0ffc71f4bbda0ce2ef403d90a49dbb2e9c8638e7520ce003c08990ad21660b8c84e803f1b7242ec37b90990ea200941c08e8321be3b7273acba720ce415484e90b5025239d2745c47321623a0a5d3ce8b174e431c83890af001e11cc8588e8307020a5c0218273003a1e9465450b7845a38fa857c12921b941c65d38e8b218e003c838847321621e2485750b1852e42e2857c01d010642bc09487a5167141c614b90e321b52e9e7458ba7191242040948b4c974f3a2c8639051174e0a6c8714ba789ae0b8c688828d1c5a3da410d90c9174d414600e87a51919102e2058e3e9d17431c7459051216241b403f8129215e41c2745d0b70102135c3368e8b21c20a64871c4d705c61e5c72f8d8ea1c3135c85e82e302420a347168f69043643245c350b7a15a415404190a5a14a42be14c800f0226009401c86810dc61c0c85b81f49d1742bc86f8039004a3a2a86fc3a702422cba86eccab21022da286dc9f9196943662738224a1af1ba40fd4e7780860a5c11a8e769bff00946ff50d5836a0682762c4d71d8a3fba869cbf9046e34327b6c043052e3db2831c0371daa19f47cd86bd1b0e418a868c23704313a2e089800b1f361cfc74550a582524292867c75908f943361138aaea197020c1dc50c9879635da7c3c07d1f0d431e00e801b1bcd431637181f4a1870a6c83c50c1852e0a6c68550bf824632ba37dc1210b961bea855c079007a06d4855867ca17b04846264bbd82422ef2617c121185d42ee0908c70a06b01ec81a506180f200f40da90610cf942e63a587531aba1c1477490b7945e3bba81ec027207942d60908c4aa16704845e650b18242319a857c121189d42b60908c30a1571ab40ad502b8242310273ac11320560b8c090807f164a2efc0128e74a103009484050a98de6429e10d821696a333d45a88121004a4204625509d803a006c00a909ca10300dc0078113210139d601a82371ce9404e37b9012a14b048459050858cfa1a0484250a388e6363477c50a180fa01dc5bc509f8b92425a84ec1210ac1426e6e581bd0d1b1a343dd509980fe423e11a86810dc61bdc8474273822609ca84bc60f0bbd15861ff8f3d073215b42a8855f0ac137061468dc11c5941ee3a6907b0ea542565178276a12734841468e2d046a3706718821b03f23702848c235211f085475081f2a04f0054813812115023cf2846c5cb19d9422e30785fea10301fc84050138e062bda094c20703da04a4809508988163d9a139c07f04e5421e2008f66a10b361c37b8af6a1070cd415250819daa19f43798d8715ed41fe314832f0cc541f614481eea0f71bcc3828af6a0f330c414b8c8e9ac7010c17182971ac541de02182971ced09ce3408272a0eb125c7425035807e40d209dc1df0ab20d5c0ee835d0abe119409d50739b6e36e2838c121165541be0908bc8a0db04846235015852e3a7274ac0271735382e0898233036a36e470586f084e71c0c37b86e3001e044c171821704e6086c74a81f495f70acc57d4e298c1238a41cf46c381061b0a6bdc3db20291a6e11b869a881310241fc85648d8735ec36181a0a07340e413d506b89ae1d4c39f90698f12119c1cc83e11ae903260018001001e044c00a8fb91e3a0f6426783e108961d2c3a686990d7a03240ce80eb034602ca5d5c075175540d63409034a0cf00547ef506581f202ca778c03d046e3bc2831c1a102a609ea830c6bf0341417e1d3866ca0bb0b8c6ac4fdf9eee3f7a82dc2330db93f7e7a78401072a3f7c1cc4fef81023fba82cc4e70c61415e19681caa093048c824505582423092757c22d1d5d3ad675a827a98d7048c64546fb824631aa11dc6fb0475085e03f8216a0a7048c6525051824230a2827c1211871413602287231d2535be6b783b4a097009c5cc504982423152823c533039541163298630a08701cc00550419d2636847a4503f80ca399403547858dde1e1281ec0730d0140ee03886809c7338e40fa503983421b043814dd5808237541c55037808a30ca81ac6f71d491dd611b83eb0ee93ad675a86fca067) (ReplayFast.packedGroup 6 0x9c024811f0d3619f4741844b08ce133c7f18fb9172d19f61b581430e9a1d4c37987050cfa38d47f183a71e4a394c4328931036a356271accb917c635b61718db88cfb19f414b8d6c8d37413c66b41998286047c0cc84671fc640142e4860f0c0617fc19a82a505860b1479c8fb1197216e47f2419986d641bc024811f033217243078e35197219f47b38bdf07c20ffc34d8cbe9c6b047c02190151d223afa33ec36b19723f7c72941998286413c8024195808a11c408f82970cfa407c0cc81951d6919f614b804508e2047c33e8f9b20a63db26c3d0e31975355e1b481430b961e942b68fdf174e42bc5ef46af804a00843578e35051a330a357c369052e1abc3d290ac8d5f009c4fc8eea832711cc08f80430d5e361c3818ef903260664354874b1aad2b5e08f90b100fe0b8c56b8d0709ae418c82f8b5495af0b8c03f8ad706d2421c2678e01002e3f7c1e38f3d17f60f8434d8d0ea10f047c830906317f6421c5aa50b1823e409a857c1b510bd1e1e22c87869467340408f8a331a661164040901504fa1832856d0e319c13bae5638b9f1ac6021c79e8cea9d7b340466c8b63052e0b8c7754b51a04e34020c9c11f00863af40c98d869467047c680804316a10ef61b48f67074e0ef4519504f968e3f648275097823e11cc14d90ab212e426601b807f1b0d425e8138b53210e2fe25ddc04321323412515cced17762dcc0f18087145537fe8138d1094570da45154d5b8c1e020408f80371bfe28643a7870308ce11643018d5b212d429e0408edaa14b0da43d2905f1675428e30785cf023e28643a7846708b237d430190970cae0b0c152509d89ae020408f90991432119c7f1909d05c6418a84ed02716a54266021803720be2d4a80ac043202942561b485cf1df632ea840c2e306d2047c14b827b0e061d4474184671fc641bc5a0507b99be41be0f18de696c30a5c03f82e3204e00840128eeb16c141b678e8a50a09f33046b18ce8a08708dc42d4fdf802e3f7a810c52b0c093f966b18cd49e930a34721c20703d930be1b58e428be302247ef40c9819217c400e801b1c0230ba2cdc59b0df53c3631e858c9d570a647564c618b7215da5ecc3ab1b492db600780151e19032606485f116d91c262378c4084e718f42c440c98192003c384846f17b209cc3c9d07b0f1109ce13987930be241b2139c0c90e12003c089804705323184735838104e5318606487090f2617c482784d705c6104a3c9cbd9003a1e943c985f121792f662f88bbd803a006c70090208f270324384804708de044c03f906f1d9a3f941bb86fd1aca3aaa384c01d003638042f887088f1b011c2248da107191c2600e801b1bce427237dc0471aca35741c586fb1fa918961e386250b4d032606485f1003a006c7008c608e0f048461b460d8b962ef22f8c5f120862f622f8c1130e1211c4863904321023d2464787030f1a0a6c77c85f104ee0af417582810e0e1e4c30684b509624102840c70902260a5c108cf4920ce1b8c38182111aa91c260649043210232422f9cd0119fe11cc14d90a30b9618f422482d90e9618ac38485f2a103410c064800f0226431c6518473053631e4650863d0b961e1c64384591d15410e0898f2b2085419e834804508e2419c75f50538d5a065c0ad4fe582260054005879f0ea63f9280fc04508e2407c6ab50438192431c82184590702007400d90531c023462829c113204e414c68085cb08e60a6c31e8786a087032486390810226425423984490ea642648218cc51a3215845d45099808633ba84ac0c9218e346a840c1132102424e17190a2a103007400d8e011a7d1e1e2f085db04fa181c13b87870be13bbe14b82e3214609ec66c8b630dfe081c37990a703d539ae2378d8d08921d2c3a98d5d0e0a39ac777507f808e08d41094e6b84fa09c47188d9d83f236526c6c46f1b1a3672109ce6b04fa09e437e86ff1aba1bcc10981f29cd738c40f781f9043639ac0f9507183a6075c0aa4e35998638d45aa4f498e521d4474983751e9141be2378d8d1d993cae795906987020de48204f2b80fe3cac833c37520993dce2e48f72a087009c8214c6182423182775ce87040e3baa829c11302424012811c5c90c1e176a802cc611eff409c67f4ed385363dfa705c47321552dc603a808317163c7463d4b5b840e3f225a8cca30e9e34ca064c44501912c6631e85868d5f010c35786808ac3089c716423989ae35d2064ce0b0ac22dc40a1840b1da601fc5a88b5b20ce40141f08239004e00941c08b19036a032482a8bae96332f840948b1884731a6c11c5005803a006c00a839507320f1c1d284e31bce127211ccbe104722fba5adc00f200a331c8498cf096a3044c68f8ccb1a5604a4716906716b62d4410d8c03004a40d2802c04319e13c361ec8ed5844e40147b44ed388162f622b0c40b1c162dc40a1801d003600542b090551a41382e5b8840b01062f643368e0b074e41545ae4e0b89ae044c01280371daa3b4c39c875320d12f6682a8c988473003c0898129213208e401c8b188473003c089803f00f640d4340821b0dc607ac0fc823896e3102c5b6d05520451bee0fc8f0c88171bec5b88b6d053641bc5ec8c7d00fe0b8c6b18eb31c16338c116840b17cd2f6637d829b17b20a6c007811300fe0b8c7668e870dfa086c6ae81eb03f23ba25ecc6fb16e2)) (q (ReplayFast.packedGroup 6 0x1aac35e819d076207ac55d4157949a0f2c54e40a394920f2c5444097822a3a7c02280a3012e0e5452b40a3822a075c0ea81d30d261a5c35486bf02ae067423383b107262ba2050c1d30522405405080a300ae017402f817d025e04c40f489bd00de026c1be8a1d144627041b78a1e938310ec748835502190df60ea81d903a62a445338a7f007a04541be9070937b074c05090150146015c093805d025e07a40be82c71fa236bc5488ab105c6218a42cc85710b2007a431c86110c6007a051c0a303b2074c05089bb202a0a44015817d025e04c46e78b01137a083c4e083030362270c28489c49b9f074c0ec89bb03ae07540f48a9114ce29fc03f803d1fbe04547c9837d8d56373c35e80c7041e066a051c1d903a61f143e1901500520df44e280a3205d0df60e981d906fa3db44e049c383b2074c4e3806313850df60508029079202d403781d903a626ec80a8291041e26f4580817d025e04c40f489c71522299c53f837d1fbd028680a830d203e37a401480a1207707640e987c50f8640be093801e93870dbc4e14de983b2074c0d8812f0a1626fc4e487a78a7e0d0c1a0863905031e9c6f48280a02b075c0ec81d31352405480fc30d015239c42aa81b0a02b07640e981d7135227847b689e7041e278c198900584c20902801c30305cd39c60548e709fdf3c4c015813c9d2302ac7484ed781f2041476b4fed80ca0b147b24ed78666071c0e681650a9a3b5c00f4fe585863ce27efc115007a3a7a7eec4d703393f6621d858a9cff110473f4fc3807e3dfc8624fb98666416a7bfc03f20753d96186836704ca3d927b6c3031bb53d9613380649d3f3a7c8384f2b810e3f5a77cc1d703aa07640e989cb00ae26da720c2c71c810f5e16183d69de7047434041f3846a07ca777c63d1f1618ac29384fd09cd3bae766807f017539de015817d1ec9177e22f8e770b9a114c84f85230bbe128271cc1ef03d609f40fc8e389dcf04dc09e850703613b16237902e9d7b01e408a90d49c333fb470c449d893e127425e83949d6b038482380e49d170bac7454eb18a1606c2751c5eb18811c2e38587ba9d2314240d84e8b85721c42741c53301ae072273fc26f021939de2e684549c6b0cc413183669c3312ec7904e0b89fa12ec6ffc5230ac9375e21a83949b8b10c421985769b17006c008813c8bbf3a6c2ef4d8780ee3f0a286c1ad0a1935e621c84370aed060e0c181851ad715f46adc57704da37da6acc333054d355e7c68e17078d1e263c48dd71fdd2e462968630971f0b2c167857c92630c2c14746af87423b9c2bb467d9b9e39fa108c9310cfa08441b59069004e008408c83811d161aba33ec931023219f45c78211004a009c0c98fd9160d2e3e4988119032608440018021004e19f40218b8f046a37045c84931842241a41088027032624c463c8d5707fe41b479e4931832631e40648211004217c40c98027004a0de41bf8b31048a355c1b5801f1ab20e9c1ec89309ab32ddc1d382331195355e0438b8a95af046483346af95ae35643574ad78cfa2ed2357c6af1a7d0846108811915ae01bc064836b1b552b5e779901503f209f40f642118422064c56b8c7884230a5c08c821097770c7c7584bb38236429a5d8c11d1d891dd602087748eff07643bf4aa78cd62a9a5d3c6651af12dc61b58e8096c300a48014b518cce3862587c4211b892c360148ea295af064c08f85f115ae0ffc85b8b7120ed2b5e56b8e7720ee08cc5f44ad780f62f3a536c23300f641da519c3691ad528661b58de68f4b08cc38046af83c6394c33e8bb28d370c0417345f38c7a18a21dec033158906661ff83988327047c79581990326009c012811f07020dfc76283bd0be61a6c84986ae8d3706640c98027004a047c1c0837f1d8a0ef484090948be72ee466f8fc9040e2d9a1decd31176215846684193877a066408f869b0be62b5c14d819300fe0b8c743821b1c5a361a3c3c11f0e9e0dec6c245f38d360ef40cc811f146611cc14d81930c7a172c3c385f28d370ef40cc811f0d360da453687a5143129b62e481432146356c02190a49433409c65d469b877a17240cc8143023e1a6c50c90a31ab6010c5a582070c7a00b4718902304fa11645364a1996c233ea34dc1431972334402190a2877b066408f83bd0d362eec6ff847303262864682469b99fe064c69f43bd83320ef41b4909d20f50ef608f8f7e8333047c79581990286047c1de82ab0d360084013802507022c3c6c58b0d0d5e0a6c7458d56961b2c3433e8b4a8d370ef40cc836b023e1a6c5a88e010f4a2e9a5a8c11f16a2064c84c8b4a877b06641b5811f077a009c0128b0f1ab2362e5848b3f16763f746b18b44961f2c3c5a98b470cfb0a5c6c543bd86d6047c1de867d1ab3078c729467d8cfa28ac5d3c143002e3f7c5d39027155a2f7c79e81b5048a410c65f4a2b86d6394a33ed02719710ef61b5811f20de409c66041998192066433e81e3040e00b47188d59004e0e041bc837f051a050c15580491c1628ac14d83bc9c17047c7778cfe9ab30a3434dc143023e37fc84b90048cfb06640a182ab019201fc024869b0cfa00841c0837906fe35641d386af053623ec1de4d59823e424c75e467d823e012434d81990cfa3d9c56b84010536064c7058bde8cfb047c5a88193197106661b5906f00fe06641bf83790702) (ReplayFast.packedGroup 6 0x5541cf80c906ee044c0918a8314b62a2c03a8e9e82ab057416387330dde07ec11a8dcb2106285a07fc0cf0e8e1ed400681d503a6281402c81d9136e0174500805b140e02f42a28543068a0d0c19f853b009205543cc8609142a03fc39986ef03f608d46e583f1142e17e404d40ff873e03fc1c385fb141d0556375872f03f60e7c07f8235070e372c50785fd142d033e0e981d5001a012402c81d9136e017450086e9019d03fe1cf809b870e283c0b182aa80b701640068545068a07540ec81d30092016c04d89b700ba39fc5008a13019e036e374877d0b6d033e1a2834303f9031e37781fc813b15141a2833f0a76164c6cc405b80b2016c04e833302be14cc0e7409d83aa00340e9805903b226dc02e8105020e017c503805b0052012404e8afd140a08cc11a8a7b014716e42bd409f810e007a04ec1d503a6280440e881f0a8a150c29f8345068614ec0fd86e70dda1ba43af870f0efa0e7c1c2809d048e105c1d780870a4a007c50880c909b102760ea81d3140216446a985b91425016e02c800d00b6281c7b3809f013a07540e9800d00b20764051805b1416283c2608163020a041c1c481d303aa283c0eb829115fa28140638a6314c201fc08a81590d561af40cd82e314dd031e0e883e704662b340438e1b1bfe0f1a04ec05900b60272051c9b71e6626e204fc4670732016400681d503a6026c5038a0b070e02765398059001a074c0ea809d103a207c0148291013e00f4542815d003e2a5c56c808717662ba204fc05903b2074c04e807b0522031c34e86ad02fa075c0e98a8502aa045454b409d84662b2204dc05900b70ccc0af81c680b300340eb81d503a6272c199809b038e003404d81d503ae074c4e5805906661fbc0ec89a70fe2059400f805b139e099c04e828080b7075c0ea800d013607644d3805b087e027c086835504c227441078ddb13a5027e0ea81d703b200344d387ef0fe2074c4e581650136016400f806f06660a4404f8087039a275c294853313ba27641d88a75153a028c56e82e302361c02051c2331599016e0eb81d5001a1fbc3f881d31396059404d8f3313b6016400f81d9134e2754035826b1602274410789d31c2615342948533021a27744ec8393013e021c1c389d707622ba202cc1d503ae07644d380490052016402d8e7f139a275405189de813707540eb800d0fde07644d381d313961fc40678fd703aa075c00681d9134e074c4e580d513a2026c4e7820f13a60ccc07f81d101b60d9c1828f170552072c29a85cf0c51036e0ea81d7001a07644d381d3139603544e8809b139e083c4e983531bb5026e0ea81d703b200344d380f901360d4c1be409b83aa075c00681d313960ccc0ec89a701fe07441b383010552072c0ea81d703a6272c29485351f1d003600683330136036c0b281cb0a9206c41a982a481b7026c006833303a2036c161830906ce0d0407f81cd0a9206c21a0c02b0682003418481d703b23db419981d105860d9c3498f650bc50a06086854d0399036e1a0809b0c76163c31683c10682003419981d703b20c0c15282810f7e1ef42f180db1fad0a061e08341050200322c7c3c10682026c0eb81d90d2e0d54181831115fa178c73f810d0876163a34bc341013618ea349c25f00c918b61e08341013600341ad82c50c5a00ac81f462d9fde18b231dc02b1dcd18b6316828181aa033c0eb802b033a07a60f48281003d18b601580648bc726b44d5820f135d0f061a0809b001a0ccc0e8830d06fa00ac7b2437d86b63f941154341801a057c16383330549026e00683330136055e163815f0549026e014800d0666075c0ec809b01f202143df80650f7a007c0b281cb0a661c746bf409b801a055c7b6809b01520414014833303ae071c0b28afd033a07a476b82818ff2083c3fe41e98ff6083c3ff419d900a201c00f41578052003419981d703a207647f6806513562c044d6820f1eda26ba096c02d03d5049e186822a81470d141a18e1d01431e140fe405784ce08aa006c00d00ae02840e9802b024e04bc42c8157061a099c054805d1c6208aa050c057001a02840eb81d903a61fd44d489e1015203fc18681b10456142c6d589f3025a1e9c4f24057801a075c0e98057025e1fcc3fa802b1b11015e00680a103ae07640e98057005203e481d89a880af028c1638057036205f41a482a482af07640e987c30f8a007a02bc0a3001a141c2848127035e37a40e9805700be055c0ce836f10d221ac00f419d90e621c400f415790ca219c00f40a3801a02840ec81d303ae26a407f8f6d13ce083c4f183311e82028c1a987f50fe63f5c15240a383a6075c4f681d9135207447488e1503620d9c4f583c113e2141c28582c90762178c57c400d8142075c0e881d903a60054042800d014626a407f80d113c6083c4f3830307ae3fba051c0a101460b1c07f8daf010a05f41528349066a38540d8850b0c59028e050808503b2074c6f48311061227240e981d9137e0d0c1a08131138e025e140863a801b028404281d703b2074c00689a913760c346f4400d8142021400681d101fe025c186822b1c2a06c47b1850b1b5e0d9c19a862c812f02840698101011202140eb81d313c2017402f80970a120f7a04bc1d303ae27840508089010a01bc0068291143e055c04b817d0145025e0e98a2103aa025c08a800120e2)))) (q (q (ReplayFast.packedGroup 6 0x3574005872b027615440f081db0942066c1ce8a3f148a3aec14e84770ede08b485583e101ce28ea0cdc34302760d741a782a90a89059605281e50042009c0128a511f6628e20aec0b7014a0d5c1a7834102ba3de453280b7014a0f64527802706862a5408b8a6d15250576052833f016d05663738342816f02940f285590ac60f7c2fa862d02c902960528021004e00940ac80b714a228e41df8fb2816f07840ee80b682b3056405280270cf62944052802700420d741ab8361069e19ec34b819a814b0d0c1ab8361069e0e24052808b06fa01c401e815d022a06d433c85d30d7a08ac0ac82e7044a133c75e80330336150c1c9415d871205641c4834306fa00f4052807106ba0d5c1b0834f154614ec00b86ad0d52133c0ae46ad86860dac2398de7155514ee0388343007a14ec33a8699069e0d5c1ae836115460f0c1e283e1099e1aa42388a9907fe2a9411b8ef10196033410d8093028e1bba354c34f06ae0d741b08aa31f362a521bec0a507120d0c1ae835706c20d3c1be8a6501123ddc36c80751e322a641f0853b1ce62a8a1bec38906860df4044815914f2064c538437d871207840ed8361069e3c641be8a790dca090c070437d87120d0c0c9837d1eee29c21bec34303260df42388ada86fb0e241e284cf014a01cc1a181150d3a1e72052c389014a293c354834306ba0d5c1b0834f00fe0df452380891eee1b6478c8a5907c239cc52e437d8d5204ec0ae84cf06f902961c4808714a602922e9c5d30d591bbe0ee81df13ae07840ef89f5011e26c22e9c1e103b607742e98a09011e27122e9c1e103b6077404a8093136d0e261df8f0d0ba62b140ee81df00663cfc1c445d38abe1564232836d0ba62892376c02d1f651b9e01b803d14751b960448f4a8db302247bc46ad83c2076c0ee8a1f140602444dd46ab8d02359a354c67b06860454527469d8686010c0228aca8d2f032452e467d8cfa19e233dc1e103ba021c7ba4343868604ec09180c9151918b600b8011201d17d600c8013201d0d0e09d8a8f06862a0229dc119022a2a82228cd55008e1b921c9c0c915bd074629d8db882770e4c1c4813b010e00bc052c1e103ba403c05280b2827704ec54a839315be047454f81db03be2954064802708a22b6c0e88a4100760e743d8846702d5074609d81d11565114609d839315be032455c4393824a0d740ed834f03be05a40b58491054d05661ab834f09ca056209dc13b02ba0e4c7e2845100220db42b6439382ba04ec09281db03ba077c1c945e384663aca05bc3bf016d136633d80ca84f3160c2bd413b84f204ec00d863a8277136409d458f87ca35ba13cc279070a18b22a1c0c905c62a8226cc279070a13642fa81df03b613640b5846702d20a443078279070a157c1ab8563069e0e241738a19044a00442678697075a178c2c785431b1d1a5e008835d03c20d840ef80670d2b37dc2be463b94320e2226cc279070a1364316c55f0aa20d740ed834f03be1264153816e89b3006c26c45f58abe15440ed81df093205aa13cc1211572048413c8343156d09e6090813a817702ec13c413b8abe156423281dd03be04e4019813a8bc7076c0ef816902d60a442338497159e2bb4015858f83c2077c032806703f20e6c36c44d9943213621dfc3890ba60db477d83be8a8b076c0ef854513f627a40a989fc8a8b151451a8147144d15160a481451451150e1718a928a7f3a9429dcd5f1d59136609283888783133c16c8d76871315441ab8559069e0e221dfc36106ae08ac0f281e103ba0efc0598019002e05960b2856c877f0d841ab802f04550d7e1af8214873f08342bd439382d6113c09c438985ce4362140c11520c1079e2e78ffc83cb0d5c2b18559069e02941ef828103ca0d5c1b080a50ab2158c1ef821b07920d740f081db069e079c00a811301920f1c07184e5148629e434a8a5c86fb29545258a4f05c641820f3c35706c2029411581e7068700cc1468ff483cf0d0c1b08357014a08ac0f381e50ab2158c1ef836b0b06157c1ae8efb0af615e41d6861b0bea0e621a1c5590ac602941ef836b06c20d5c11581e3069e007c1a0c3bf02b10cfe1ab834f05030eec0ac41e5814a0d841ab822b03a300b40f081df1f69029611380a48337157c0ee855903be3fd409c828d08c9029605283d9157905960ae85d30aa21564273415d86ae0d3c0ac40a58ab2158c1d783df014a160c113821b07920d3c0ae81651f9616ac1f08aad1f5e29a20b2c5590ac60ebc1ef80a503c2076c07183c90ac615641d783df014a086c1f08165045a28b20b2c1e103b603820aec1e103b60d841a7824301c2086c5608fad14d10566173822482af131474d4155806607b479781ee82572fcc5fb83e517e103460f285e0818f12ec282856481370ccc0b681c880b705b40e54059876213b438c876109b50036006833302ae0162006c05b00b200340ea81d903a626dc77c881f103a026c06880c7003d033e1c3839e818f057419882c70549026e0ea800d03a601640ec89b700ba280402d881d140e207c77c85450a860d141a18049019e1794063809b1416034c00f815d0555031e1cf80c70e6503fe1c383f0819f033c3da81d303aa0034024805900b63be450381d9136e03e402e8a01140a207440f85450a860d141a1833f0a760a4407f8a0b01a6007c0ae812b141a) (q (ReplayFast.packedGroup 6 0x34f469684930e5f1a7415582971189070e3878399181e08cc0e188d307d21cbc69e41c38e1e0e6460782331a3609140e182ab18c6045c14b87310a52217c0da8ca28e63346c04185690e020b6432c86308e1f15a400d81e3008e1cc411682450b221d1c0e1875f07ce1ccc4b084570e1e11c4620475f83c62fb23a3c2450ad2148c29687238b4e098c120832b0c61070e12287230a6a070c7ed85a68e1f34a4387872303661a7c1718cae8e1f34a4155870f18d91cce1f3822d008e143c04184cf0a4e14a453e83b912e21ab443683190e6e1cfc3328dcb05561a646ae86850f76240c0658fd515f63a92398c733046608d4398473391a60f9c1f28731983e1cbe32c85ac8db315a400d86d888bb15a400d845d08a51c8e00d816b0d5a05c42d6871d858e0cd4153470f852e240a377c25f04811b9e25f8c608dcb187c2c346d9898612f422943f7835a0e5c1ca852b07ee076a356c01b02d63c2c0b846a98ad2006c229852308a912262b4801b09120e6429284568d3b078c6204697809a012c474857511151a5621780b48d17006c0088189027117d626582d11ab5142e00d816d03c625ec4b9880f120e052475144fd84ca37da26fc96b070e250204dc09b039906b60d685030a0a137c2c681ad0a0a13f42b485f489bf06b428284fd0ad218ba17cc233180506be26f83c4835b0be400d8011027e06b40d785090a16158c2c646878dee1b040cf464783c60994323467b83c6191e180822a8c7f09942c4462d884e16da2fac3011dba18a220ec41d07620fba2afc25d048515561d38fe08723006c008813e85f3157c2b485f505f2176c16786471bbe0bfc27f8629065e066c1c885c50b110be62fa839105f214242c642f98c7e18b40f1855f0022006c09c82cd051e0bfc1748355069217d41c885530a92191c27f8997117624841b3866709d215543f182f90d961eac31c455583aa15542a484e9022205f402e82a503962284486887904a20c54159818d1f51191e1c885f50b1918fe31685f50722211427f858c8c7702fc412462d83c6157c008801b02720b3414782ff0bea15a4267862e8beb157c00d801103c60c2c285863f20120a3a2e9c83d06de20d22b2c0631bed1436047809111610e46286864707211436183855f003600440f18de306b60b34803822a87230c1c2af862d099e0e44286856287230c1c2a9854903c60e441b3822a8723157c2e9862d0b061594132825d04ce07542b4801b099e11542748b5112fa266c3f488e30cd610b42fa898b0af6266c2a985491f62155c24c80c3072225b22b2c5830a1218b426783070aa615240f1836700ae08ac12e85648c5b18b431d850909fe211231dc3070ad2157c2ed8563035a20f441a85870ade0dbc418462d8ad2157c2ed862d132e25f427f89570b0e15bc1b789428ac7078c2b1462d96a2174e183808b03c608ac1a6826906b60a3c32385d30b0d17d62888447094e1a1c3b245d385ce377a2b2c845109e1f044128849085a28c43d48e2b0ec5158e2c382690455157e23181e309fa1414281858d060e378c1a5856905ce18ba2acc32d1ded154612d80f48a8b0e647ca852503b507de00c80170ad9056e02181f71b7a056a2a1c12102fa05aa242c5cf208910561b68e80877f0da401481e30dda081c0948e3307470e9c03441e98a66035c21a8e831e8a0734788834906960d34199832d021e043471b81e9010e3efc20a41e9886a043c086812103d20da46d583a283d310d40868121021e05f4015814308220dac1df8fd7071204e47388dbb097e07a40ce868b125107a624281e9041e1a2c45f43a382fa00ac09083a3035a04dc09c8463051d12163fe868b11c10efe1df83c5015604e21d1c17d005612140ed83a31bae3ffa29dc39d208113766d98fd4881310c421e8f8087b30044009856c87af3f9c26f81da818f0bfc0cd40a5814a031a1e9c0a51c690efe0528e18877b02946ab4393814a3c821c4c0a51c150df605283d682ab02940aa4367814a35ea1b0c0a508110d760528e2086af02941e94351814a3cf2114c0a504510876052821c843f029410f434f814a3d821a1c0a51e690d060528f2e867f02941a84225814a13720f2c0a51c0d07860528dfc83bf029470b41dd814a1cc20edc0a50ac9066e052836682cb02b47ce415d80fa0f9c02087231b3d05662378d70827708d435540e78f9e07c43e540b78e7a3c12052c13b01ce02dc0528357069e0b9c1ca83bb044904ee1cd80b7014a0f640b283c90686057408a8a9f01ce3ddc1d3815900161c7c1c1845906d604ec0088e01077904ee0ee81df0272048c205839281cf02940f2819b14be066c0f180b7014a0f640738a5902ba07e40ed813b15e5066e0738ab682770d0c08a869d159640f414e90c481cf02dc05283d90686057408a8a9f03ca07840ef804502ca002c33a872b1aba039c09d86ed03360e6c03681f9158e2ab414e8d9483370d0c0228fcd158d04ee05b80a507b205941a18045153e04ec1ae81e1069e077c0ed80110ad20a940338065073615d430184670f61039e05b836b0abe0d742b18361075a039c19f819b1ca6183c34a419b8ac6157c1d6813b0aa2128451e819a867f039c56241db816e0dac0ed40e7953e057405b80a507b205941b581e301ce076e2b685d10c75039e2b1855f075a0d0c02281150cea) (ReplayFast.packedGroup 6 0x1d7c1f788070592239c1e6835b069626ec4dc8242900f0b5416782d30ebe0fbc16488e708360f3421f843d0f9a23cc12b880713771f344758017118603940f880c3162d201e1ad834b1c0a090c05e859115851d7e0088065087e01aa0cec3cd0c2e0b4c16482d5100e1d7c4dd843f086e10f42d38613033a078c666829919d906760f1819d04e232da0cec19d009626fa0cec017003600444de819c937f1f444dec6210b0d26ee3af82d3137316fc2bd49b78ffa012c3e5475f85aa0b4c1e6835b0696090c16488070ebe153430b80170c26198c4db839b087e10dc1d080e5078626e43fd87ed0f96166468649b98096203440587fc936f005c2bd8395088210e43e280e5078620343fe87bd1017030c095480790061e14025843f0f9d1d7e39181f100a2012c465843f0f950fbe2a683cd0c2e0d2c5a9875f0c26198c40381f107dd1d7e3af855b0a9a185c00d801705920b541a586130b7e1fc42708e05087e016c071475f83c6202c1f789b716790fbe1ad834b0ebe23941f78242936f006c16782d50022156c2a6861705920d4c1a585f70cc616fc3f884e11c0a10fc05e82e71dce022c4508271124a155c3e848a1921e155c3e7480b8c2e2d4c2a683cd069608b40f888070bee1fc4331480785921d7c48b47f18b7e16aa3afc61703c60f34164835b06960fbc1218b450ebe234c48181f116a51d7e2cc85930b86237a1f7c5bf0b4d0f3630b81ad0022078c16982cf05920b541ad834b11161fc430989b7101622643af854d079a0fbc1a782430cc62224454859916891d7e169880b1132184c30b89b70fe20b543fb81d7059222340d6801b002e078c157835b03b6143c403856f114619ac21089b902da227c3af84ad188205e42f686b10d6a22a436787650a4e14d41e388a110aa319426a831f037126e645188990fee223400d81e30a5a14bc45485a702d221542c9814518ae312c14c8c40900f143c3fb888d002201ac4488807096e14b4297817b115221544d586b10642051476886cf017a06f2405c9b705a60b2416a89b1101526de3f882d300220b2416a84bf099201ac40349b1886226be219857a93571f1c008806511321fdc446801b002e05a442a80e3028a21660608b12900f1fdc00d81e302da1d7c59147f18c260b4c16a87f710b2201c44c854d0c320b3c44582c9111a185c1ad834b07de090c3318889115216644d5857b112211043f849ab9112226400b843f086e0e843e380e50786030c7a18bf70532307a1f7c7f703ae22341a9834b0b2216fc45184e10cd610fc3e382e704b63d7c4478e2b0d050f3644c854d08361fdc0eb888d0036078c1a5816d113e1d7c28b84ad188217b445486630b2216fc2d588a309c23814335843f086e02f43e3889504b63d7c3bd87830e8a1a9c3b683ef079a03ca42cc61905a60b543fb82c9111a06b42b4801b03c6076c405861310b20e640b6889f0ebe31042f688a90a4e115c39789a785322486628846f18a9216630c861305a60b54164880b113206b40ed850f0fee223400d835b069614bc296816910aa22a40a2831f10b222442b788a30b4e164c6388c570532312a42cc8550092005c1cd804d0af61f1c73480bd01d206f412186d70b221ee457f480b835a076c2b481df20421fdc44681ad0036078c0ed81df0a6614ac45481690e66227c2f68c40900f10d421888058f8e013444847ff85360a5c5aa47fb926610fc3ec47f9809e20223f8c04d0f8d1f1602580510fa91e9e29686288f3306346134785911a014447d476f8a5e12623afc88d0292227a399c7331212051443a47479012202c1b7880e8e67051c0a4885e8e6320c4420838710711cbe6228c4f08de3122391c7f703e21ff2388c8ad015220aa16fc2df0a420b8c346c1b90d1a1932387c66b04b21c42249c51b0a42263a1c7c4930a4a15340d6854b03be14cc295801b071e1c3c0b8438f871e1a72387c56900360aac0b582c7054e0ca431846f982e21a7e0b5840786523c221c7c4930a5615340d6854b03be14941f0814300860aac397838f0df21c3c6038d1b0e46101c16c82450d3e23640a988c48df308cc11a8c0f080e307a1c7c72f02860aac2b4801b092614ac29284570a9a06b42a581df071e0a5c3878909046611c460d438f8e5e15a400d84930a56149422b854d035a152c0ef83e10106301c3918d2904660b6437c838e8e5f15a400d84930a56149422b854d035a152c0ef83e10106103439787310e4634a469682d9071e08d437c47318e5e124c2068143055615a400d852b0a4a115c2a681ad0a96077c14b870f121208d42388d4c8e5f124c206854b035a0d842a681df0a4a346c69e82350e1d124e2b4801b0386124c1cc872f0e6214a429a81c108ae0aac39982971212240c48687471946135c69c4747852e045c041847107ca32bc6a682e315a616b2399c1c30e62070434e47318926070c00b80e90d5a1a742498017038603a435682ab045a038c130872f017a143c0418117052e217c380831905c606ec36b87b90c9a245c19c865904851cbe0f18cce8e4715a4318470f810615a408b82970e020b643184493802e070c29780e901c6098429685230ad218c41958fc10485070e2b481c30a4614b424987230489124e0e1852d0e1e16b43988c0f180e307c24982350e5d1cc60e1852d0b5a1c3c11988d307d2))) (q (q (ReplayFast.packedGroup 6 0x29446264a4f804a009c5928a4f170d29461468c32949f2d6c6194a4d810a03e475a4a4b84663a9401f8dbe949307cc6af89fa83eb0a640fa4a4781c6406c0724a458f6a1d7423e416f839a05ba521c3870182303a3dfc36906d6035c20841c5803210340e2823f01d101464198b511289013e02780510f7d274e0ec876c8a0b175428284648baf0c2c2eb49ab91ee23ac42e88c3100b0c8c4e9417382e620144d54a418cca3b9251fc66506362bbc74545d7859e175c1474a3d864e193251dc3c309c605ea373c4bd0dcd28e62a6855b093528d62968a28946310e40ed4a2d802a3b52514c5cb0be5289e218843f01c5289629980df1fed288e0be8168944307540e98fdc943f14240ed40d9886a0362224c46f089128767c085ad04c62bf2001c00500060a5c76d4a1786fe0e045d84287850e066a50ace691fb2043a509c20103d528462ad8df0941f06cc23381708e270bac13887130e1a0b922a9c55b0aa60f7a0a4c2b5029205da506c18f03491d5e3ab863886830cac1a0437d85fe0df2505c525085e076a504c4c90c35281e1a483550481281603d90d094070f9c6cf4a0186d63caa4fece7b1b3d036606c8ff293f708d478d49f585860a9c1a4828e93e700cc77a49f1852236724f6c3a900cd27ae808813c93d30d541ad828e93cf3c5409c49e58202038a4f1c3991f2a077a2e6c5cd08be114a4f0c1191ce51ba619d86e8937714644dd46178a32185a4efc6cf0371277613682c50335276e77d822a93b3194c2d449d78cce0c6478049d5885626ba0c5c05f031503fe20f80fe93a71484062859921351c2e168820c8d2f2c3c06283230d2d0fc62108597161e370c1f8429f8c9a1c2c14f49d18b0e3e442c5435185323a720fbc1f706a110b67af8e590859273e00e85330a5605aa4e6c57b0aee097c169819a93970d940418d829393173422f8e3c884f19942ca84271c19271e0ea84fb0cde05024e2c3111d21270e30881da938318540ed49bd863206ea4ddc5e70c9926c62ea861a85930d4c16449af817e1ffe12680f482f3051415a81788ff312c475c478583a6108c06087848f8b111c2888fa48f0b147c352477d85aa13346ec46eb82be1ba629a81ca8ce7140c21b81da82cb10ec0b24619899a0b5430d46178bda19322e8c4270b6903fe28b80fe8b27075c25c876c8aa317dc75444b78a36054c7b8442d885a15420dbc511028e06da1f7c42b057619ca1e6c5d10916115a164c35506160c3c106803303dd095e17f832b033507ee08f811d193106761f2823514f9039e012802716110286073854b0c2e02842b4852b0036149422b82d5059e1ffa0bdc4c90862076a088c9af03b5039e05081ad05a618644d881da81b71f143fc87bc81431e140ce83cd035a006c00882d3059e0b2416a82af06b6186430981db01ce1ae40fd80a10ade01ac08880db100623ec25b813702f6068c35b87110dd609440fe40db84ae3b2459740a1833a0b5416482cf0c2e0f343c2861903f606b40ed856900360044157835b069602842d3852d137502861218859014207c446f82590842036c0fe40a1921e231412c80a1161d07ee3c283cd0c2e004416982c905aa0abc1ad834b07de240c5a9806b0ade243c12c842103f61ba43be85b5161e164412188c487df039c0ce81ad0c32076c30987850c2e006c00882d3059e0b2416a835306b6164c035856f137a0fbc08681371d2202a42c549bf91a625a42ca89709377149c4dd49bd937a08943ffc1ad003600443ff49bd835a15a400d80111377115c3ffc46502791ae600d81690a5e05b22c9c01b021e2d243ff8b25038205a2073c7850c2e004416982d500ca2d4c0ce81ad0c32076c2b4801706a60d2c07389bd01c5095e3ff829d16bd039e1e682c91c0a039c16483cd1c0a216416a82d30e460044032819d035a18640ed87850c2e0abc2c9856f04ae23140618b1e84af095c0f888cb096e1ae40bd459390b216ac2c988df03e2243a42cc90303e2234a2c9c1e30b2623142cb8b448b27006c0f181f1168a164c472852d0a6a05b4399885910b51c8e39188028f0b06741e681ad05a60b2416a861903b61e144dd8803101a1ef402788090ade20544e08e050e4626fa4e0c01706b60d2c07280e3048614d42d349bf9c0a16ac4db859701862fda4ddc19d035a18640ed8785079a006c16482d500961f143e787d90c2615bc3f289bb0a5a14bc1f785a70fda05a43e18e050b2605144db81f1189526ee02587cf0ad2006c00b81e3073205b43ef8149188217b43f685270a6a115c071872f1c0a07c44db478586b60674024810f0f0a15a41a9834b137626f629a8806937716bc00b835b069603a412186590b4d1e161ad819d0092043c00b82d506a60d2c3c28815137626fc4de80e8937f15a4403c52905ce18c23c2c61306b60674024810f079a0b4c16482d500a2201c2b78785137e05240a289390a5e21924dfc3950ad2006c00b89bf01d2232c29781c10a5207c449c84570e5d26fe1ad834b137b16e412149bb802e0d6c1a5853501d223a62d08242900f15a400d81e3121e0fbc1cc816d130a052462085ed133e149c22b872f0ebf0a6461a46979c7606f21f7c01706b60d2c296852f0b4e090c074419d879a0b3c16a83ef033a200434b80510f9a10fc47443ef85a6201c1f784410af50fbe16a82cf05a6) (ReplayFast.packedGroup 6 0x3cc1b68369060e408c30a80c70b0609a42b8856f033603441158051065e0cb41be832b1452013c0ac85230931013e036801d08ce05c4027406d90e621ac1b78866809f013c4668893129223f42f681f102a6313a027c04f12fe0dbc4ac404f8952146c0e9808b16a20f644688837112e240409780a9009e07c40a9806d16490f66333842509ee0bee38c82a98f4618ca0acc94f12ea0dbc49d40518c1a03cc18380c704d2172c31e85db059e0344115808b03360c4c2b785c30b72160c30a902306da0da4317862b1cde149c2518e6d20562704274850100a205644a7836f12e9056602884a902b2207c0e9841282b32d444968915110a0bbc0c684b681a30a3430640c78b9618f430685db059e03cc1b58587018e034410f8fc90af610dc1ef84ff1bbe0cbc51440c78c7a161c2e585db0c2a408c1b580f30c1a0b3c0ac82a907b615ec1d480c704520f7c2a484ff1ce9031e2e5863d0bb6161c1b683690c1a0b3c079861505520f6c2bd83a905f637cc183834d0456022c05683670a1e031c32e85250a5218ac1be832b07b22d444bf899d131a1fac25384b287b703cc31e85871be6172c2ed861506da0da430682cf0aea07741328deb01160f6c056836705f6143c063865d0a4a2974294862b065601441ec8b5112fe26743f584af096713d43bf43d9903e212c413883b108620b40a986968553161c154857b04ca0832154c3691c1d056631e858702b208a411083671c8a149406341598c7a161c183822b1bd60d3412e857b0b5238fc21881df0d36377a079c5cb0c7a3c34079836b06da0564154853507b218bc6ef84e6882720fc4288843106620ec33384f30c66145c20f866e87b3056478680f306d60db4154833b0c7a16242e585db0c1a0b3c25942a9945213fc6ee41598b9618f42ed8f0d0b1210e4079836906da0bec00e860d059e0f640ac84130c560cd42fc82a888270ca415243d98c7a172c0b883d90c5617141be43d9866a17e452e83b78b72198a17dc4bf050228a42fb8e6c850313fc29181da82b318342e5863d0bb60b3c786858901e60bec140815885f70db431e85cb05f60edc31586cb003203a4071826104ad0ede1b584ff06da149c27342fb803228a47c584a305fe0cbc07480e304c2066a140c36d06d2127c25f8f9f0bee28a20accf0d0c7a162421c85cb0bb6056481185b90c2a39d427f81da82b303cc1b6801d06d20dac78683c90c7a16242e585db0c1a0b3c81185b90ade171412380c7099e149c31582d904ae0bec0ac8013128a1af414081b510ce0ddc43941598a4e18ac16c84cf06d20dac0ac875700860edc7a18c0717fa368c5e943b79da63df460741598a4e18ac12b82d9099e0da41b58159076e3b4c14b8f7d118e08dc69e43b786d60da41238f43053f08cc46a40c794523e2c32e80c682b3133c293862b05b2104c03e83b70e7e1a146dc40f39e1a18f42c484390792172c2ed860d059e03cc2a0862b14520b6417f84cf09fe408c2dc86150ae215bc2e2856d1416076c52e905507b2095c0cd8017072a143c294852309c60c4c0748171126e04bc14f895f02b21d5a4afc7890386348c6a38d6319551e26239829d12110566209807d02b1104e62e8c670826314a0acc38f076e056439c8f2318a10a7e0b88445128a1af414f872f0f12311a35ecc89190e0564647429f9d7a06d435e885f10ea221c42a8f23056617b414f494597a22fbc0c98bbe926f005c074806b1da222bc391880d0ed604aa457c73302e6036c5938b2f16422cb47d18b248ed71dac4d989a9018a26b23abcbc517922efc0ce8bc28a833c3431e85890872172c2ed860d0a8213fc3ab45418c7a162416785408b7b094c0ed40f38c7a16242e585db0c1a0b3c2de85cb0ada06b400b80f308ce41542298f0d0c7a162421c85db0c1a22bc31582ff05ce1b2c6ed832b065a0e6407486051f8218540b881db09c622d445c8c5518d230ac7d18c48917311dc69a8d15193e358c67e48b59a16070c6a148af8b963c3431e85890872176c3abc52713811b2e27f85251bd916f651485419f160cbc259c2ff116903ce31e85890b96176c30682cf051603cc5148f8b065e22d2129c1ad0ad903ce2de84a50c1a0a2c786863d0b1210e42e585db09fe076c29180f312e615b2079c439094a13fc0ed84e30a4614a450585410a7a12bc25987570c661ea43d586890d960f7c0458e51115e04bc74889f713de27fc4da80c104a603ca457c56f14351d5e2b78a368b7b183414588af1e1a18f42c484390b96176c2de84ff138116f6306828b0c7a16242e585db059e28a47c5832f033616f433185f70ead22be31e85890b96176c30682cf115e28a432e88b58b8a066a457c63d0b96148c3abc56d12e6262c52f88b685f700640748171115e24ec45c898d12ea0bec27984af0ead22be45784a9116a0e1c7a18d35193e33f46b18c5e916b25bc4af8a5f116922be49b8945115e129c52fc2fb09e61d5a52ec63d0b962974293862b05fe376a52ec2cf14520cd432a82a694b7194c6164a599eaa12e452bce4902ed295608e84d71f0d294e10d86ec94a3021c01881e316da007a03bc03b073a0f94787401394a20db46248369188a0dac62385670026310c08f8a4f189a30cc7b481ef1c863b8c5c3821f164a01dc1e5803b073a1ec42c784670e5e312c330908a94a3)) (q (ReplayFast.packedGroup 6 0x15a430285e50036004400b8623013a0c4c1a4834d05460cc42d680e9028e218c43a888710da217442d85190c9a16643db8e2b02b221541258a3f14f608cc56841598ae22c3c43e41478b5a028424981471bee01242ba8571096e056451e87b50f6e1ee43968e2b0dae0774469893312d210a47e341dd83ba236446584a9083e033a0eec1dd161e24920acc493131e25c44728947133e03141f841478926074c2d681e30bae05644c7892f12e223dc45488e505d60ae412580c5059e3a2c1a386cf0d4e26f40de818d028e214c40d8e150efa04c40458049130203bc3f6805f138a251c1b7895a859f078c535415983a6078c3328a3d0f5e056416780c50b322fa2167c8c3111212cc12c825111be160445541dd818a16644de82e31805056648e88eb1132234c1258e8a813b025c31181e31bea175c05085690c0a1794152814303ba02740e98493059e0f4c3328327147a1ee43d786d7037a02f450e824502b226ac188819b049212cc402891d1d162262259c8c91d1622221e9c92f11ee214c454831905d60c4415c84f50b020f4c25944f592e2074c7c0899f0e1e1b3c0de80bd018a091447242cf813a025c6fa80a1059e24bc42983110336099412f84b39182083c47242cf892615a430280a1054a050c2f28327147a1edc3dc8e2b0dae06f405e8b0102b20c440cd89dd049209ac25b85b30fca03044b4409d83c637d404b85d70142179400d8011002e218c43a8887103a21b442e831b0a320c44326819b0f5e027442a826504be215c107885a813b0924332831b1d16076404e87c304de21f20eec01b0ad218146fa80a1054a05ac0a180970c46078c2eb85e50022005c0d181d5059e077433285370a3212cc28e8863063619343d784f5027d14762f28327147a06343dc891d0dae20140de88c9017a287412244f5826615d42b7885d10aa21f412c8e8a896717940a185370a320b3c00d83990022005c274886305de0c6c32687b30d8e150c0d284f909ea21a4744887083bb179404b86230ad218146fa80a1054a050c167888703ba25c223ec53d1ee10776311892f031a0c642b486051bea02841528143131e146c0dc86d51c5637d40508645033609242b781dd133d0b3e167898f110e24bc4b889470a360c640c68387095206e423e875d0da50b3e2598537059e246428e88648a6f21d448f851d831a13a2167c01b0022005c25482cf10c621b418d8387148a1932167c4a909d228f40c687b5123a1d741c3847c812f37d405085690c0a17940d6801b0c5618a419482a5028605ac26682cf1416025c8018541096614dc28e89431316220c4b684a9070e291451e4537903a21042598731106228f42548a44896714dc259451d812e06b42b486291bea006c30280a10c560ca4152816b099a0b3c50585e509f615042b284b38a72146428e84b3127115966fa85690c5618a4302832900360284152816b099a0b3c0d68a0b0a8213ec17e81d5012e19940a185e50a9228f474b87b28a9321d4436852110c9150634d856f0b11025e0d685690c5237d400d8605014218ac19482a502d613341678a0b028617944c78887134a25c428d81d30cce0b9c1aa82e905fe0c0c47b885309f614844a384370aca089445482b9012e260484584648a4312a41c3841f219e1c5a274c493064e1a3225bc9bf0ee216642cb899e89672584436897109522e9a257c86912b6233c402894a859f37d405085690c56181419482cf0b1910860f1900a87b712bc2548972860f0fec0ed42cf860208a42b140f38cd619a44cc40af802e105c7c18246809f172c31e860d0bb60b3c0798307009e02bc134819b08420cbc51483db0a4a10cc2b681ad13810f6e057860d01e609a42e5863d0bb60b3c0278307033610841be832d09660f6c2c1856d13b6022c05484b70ba620c225bcb5112fa250c1b789568967172c31e85db0ade02ba1edc3db01e6172c31e85db015e013c2c185711c02225444e836f1121108631e85cb01a218542e185bc88270ce4195862a87b702bc2dc85cb0c7a176c30680f3060e02bc2c183db002e004400d8563072a02cc0978169082612fc21084a10d52127a210c63d2045104e00d816903f200440348747204622ba1edc5cb009e15b21a2c94517e902be02785cb015e15b2129c5291c25031e196869a815f18f42c385cb0bb61854027902304a6109430680f3015e0d1418382cf002e104c2bd843703b6143c068833f1c7e108407283db018e25b44cd87e91226238c06181f10b2e2fda210c1e3015a015a068c62f0a4e18aa063c0d10f5238ac06387d91c4a25a2063c0d10f5238ac6f980c704b20772063c849130a1f944bc81d50846031a0eec4210b6d034606881411be620f2057c6150c7a161c16785cb03ba15b46f5808b015a0d9c057865d0c560cfc25b8b51104a1f0441c84b3109112de4b6899b0fd2238c259c0c30aad094e2e58252884b10bc50581df14510d162e5863d0bb6185402783450ada104e31e8587035a15ec21b8343146a076a1a2c04f0b9618f42b68899113e229c44e88a30842145c06380d1068a3eec3d443f1870e0fc21edce6f07b30ca4153433f86560cfa063c4a7018d0bee0d984670e66054c401415990a62094402883881a313cc31940c78cce13cc17d406d8a42426a028c4ff09ce15341ef404f8b9618f430685db059e) (ReplayFast.packedGroup 6 0x98412e82630fbe22dc4c2808d1cad0e66057898f064e124c05e8f6f0dae1ee432786d10ec206b42b4801701d2038446c84350b2a076c4c285250c52260c2bf894d09da0ecc26d41498292025c0d685690036005c0a780e901c20f8421a879f03b6011c022852518861be4318414f815e263c193866500da124c0e980970ad21ab415589090bd22624050861b0c7a013c315898b0826176480188ef10820ac417a81410f421eb43d7871b0c9e09242c88242829306b42b481e30292076c0a78961081a14943148631060a0e6446c83bb046a32da1ddc1e319950e6619582e6829f025c036898f002e0f8407480e30d5a098415589090bd22624050861b0ad218f47e084130485052600b8a271272053c1f080e3087605220a7c017144e24e44b0842f02930dcc4a6406d812e078c0368cce828f11042d3406d815e025c00d814700da053c37c82d9003615a422984930556052448b89071212045c17d8a3d0f721b5c1cc8f6f077611c4223890d04ee0b3c68043bb859e342a1ccc4930556245c51e87b30f4624240a48117120e006c2b4845303c6339c03f82d9088e09ec48687030c461b044898141033d01b600d80af012e078c036829102e241e41798c40864b0e3c63342f382a60b8c48f4277872e132c18d414d804e2e7a036c0af012e078c13b82e311f224bc155832702861ab40368cc2828f025c0a7814d028e23e4171827783c6320a0a3c569029a18c4267862b029e1164057809700360aac0a186ad02d60b1c26382a713620c4c0a3827700db0b8c49788c9046a08cc036427783c6330a0a3c49309d206e44c789a30da612ac3ca875d028e11ea0a6c09700361be416c814f015e124c04b82ab122e242451e87b90dae05240a682771ede323c167c07b0f4909de0a78097055602bc48482fb0266239c0f18cc3015e06d404b82ab1212053448b83270926074c03f8d630e0208b411782ab04f61bf46ae8ee9002e078c15c8a4117da0ba417a82f301c222b438880568293124c1558917147a1ee436b8327189e06f405e8233029223120a7c09700360a440b8814e82930cac50382e6815f025c44380af10e209dc167814910ea0aac42f85ed029f078c34e82971985052616c88750556217c19086170f7217b4332851900362b9c62d814f0e661fcc26383251a3611c423581491e6e3b1c1128c9b1a46133c311841b0d863fe4441432599f206b47ca839903b60e3c1fe8d22859f21d4443809704ee0aac42f85ed015e21c400d8011002e078c43182cf0e661fcc099885d04e2333a18dc1ad0a890b3e00d80170022218c62d82c985c630c213bc0af10e2221c43a8519012e15a400d8011002e050c356817102d6216c14882c7098e0c941ec862b0c62218c4d884cf10fe179c25589bb0f6a1e543ae847b028e33e411a820f1a5a215c0bdc5810b51051e08f844b0ea61c1475c8276815f221c43a80970ad2006c22c8453028e02bc3188879088e052434f82aa829321d400d817110be17b46948d0b052e31b20a3c88710ea025c2b4801b0c56051c05083d902e2217c19085ed0c2e1ecc3da87a30d6a0f6442f8883094e11642b4817b0bc2050440e812f02921fca0a3c45910ea15a400d85db10fe179c0a3817b080e05c20bdcd2f1a220aac639829710bd051e00d816b0fe60aac3998c72815f006c43a84a7110e025c00880170c46218c18d80af10fe179c4dd87b50f2a1ad43fc885d028e05ac3f982ab0e660b040bb41478616078c166863d051d02be443801b10ea025c0a385ed015e217a0a3c1e30bae217400d80170022188c431856908b2114c43a8097028e05c442f827118b634a439984710fe6346c7f1877c828f006c04b80af855605ac04ec63d0c31025e2b4801b0022005c2f286051bea025c04e80af10ea221c28c866502f621c425381470c46218c18d864d0f72184429281ad1416076c434841b086a13c44e987c2828f15a40a3417b815e221c43a8519013a025c6fa85690c0a17940bd8146835304c40b5417b898a19940f185d710ba06b400d8011002e188c2928a0b10c6076c434831b05d610cc21a864d10fa1f0c3d987bb04b60764363871b03520aec40e81310fe502be04e8df5014215a430281ad003602bc19882a502d61334164852502f6076c21980a10af6150c12f8df6859315a43028097015e0cc4318826f860a0b9a0eec3f307ea0912057c09d1bea025c05085690c0a06b400d80af06920c14152863102d61494266817b03b610cc2bd817d059102be2b486051bb602bc6fa8097013a077424980a10bca06b42b4801b002e078c318852502f60e5c30881db1416106c219843501c2091c1d78f370a0a09bc2c58265045613f40458049059e28f43d987b70e821a2471583bb1f9e235c4d787dc8777254c3b188ce859f251c4ad836f130109be24981d3111e22a444f8889112222744518895063212a4278842682b3149431840af813a005c0ac8df503ba02bc07081f9014215a430281ad04de376c7c7852502f615ea137c43504de18440cd81db065214947c741dd8b7227620acc09d1bea15a430281ad072e05ec2928158815f37d404b809d015e07e40d68017048e07741e28a3b0af5077604e85690c0a0eec0accddb0c6102be219856f072e15fc057409d812e15a4302809d028f18c41828dda813b078c6fa80970bae))))) (q (q (q (ReplayFast.packedGroup 6 0x2044303891f0ad204cc0bf85db108206348618c988283181c057806d123e21d4004817b0c3e063c0a0817f0f3221020a0c6070ad205020c7c2ab1212247c43a827111de05fc420818d02ad05fe2b481e3061238bc147417b8556242448f8875130602340cb8157984a0a6461840af90ea01b448f831903a600241a5835b055e02844c480af1022055c47782c305961ccc44f817f02f60bb417888b7131616042bc417f8496096446c88e9130905ee25c86691c8d055e057881101422624334835b069621d4036891f06320024175815705560b142f28653113e090c46c824b1f55055e13e80af10220284036891f001215a448487330c0609c4046861f0283177462c40af814201b448f80090ad20b1c16689090c0623bc138808d0c3e177462c809799ee0a74697408d923e21d44c181971936309c14e8c8480db21d4004832f0c4e260c04b85150c42262c277808d131202841528909063e3bdc47782f7056201b2046c08d10ea002419786271306025c28a8621131613bc05789090e660c7c15b8811028201b417b82fd11de04bc420406d8cce074c31c87a10f5a1b3c38d81bb049202f4118806c8283199c0e982cd05a223bc44f82f70c721e843d686cf0e3606ec1258251017a23647e588b6815f18844c58667065e074c1558fd1054a0b142f2865306fa090c15782c7113e23bc46c881105ee0c8c125860a812f063c1738303108102360048875012e2424046809d83c630d204bc627130618844c584ef065e074c2b482ab1fa20a942fc865306fa090c15788ef0bba236417b8323013a3132046c31f0c4e260c310898b09de0cbc0e981e3015e05fc149808d012e23bc62082f70ca60276333863918de1eb411a871b11b20924121409788420284166898914b22042046c515131613bc0468ef711dd02364c5866703a615a413e82f70bba18e405087a10f5a1b3c38d81bd049208bc05e806d8336281c46c4009812e01b4004808d013a0aac1568908815f078c14c8c32813b02bc046898f064e002424980970ad2006c0a186ad02e205ac46c82c707b218ac48f82e3041e06e445b86d70b021ee44c285950c9d0236004806d015e025c04e82ab04fe09dc0bd82e504ea09f40ab863d055609fc13b82e50bda09d413e815705b2124c2b486290bc2244c04684c505ee074400d85cd0281074636887a30c6905062f683270556078c0a087a31d1a0aa4236846918bd05061558141105604c417d872f03a206f2154c5ed064e19940e987b30d66193c154871909f620ac098880305761da2154c591035a106c0ed8525120622e41f181bc84eb17b419382d904fe09dc05084930ad2006c0f188e704ea10842eb85d90dfe18a44898453120e1bcc04682a90f661b443278591140a06f417cc47311710aa627982a885cb0aac48b82ad85320a6c0bfc1e3186505ee0368097013a0aac13f82770ad2078c31585d70c7a055e050801b0022055c30d409d812e15a400d817102d60b1c1ec862b0c7a025c00d817102d60b1c153834d06260f643568143001201b4057849303a6078c30c89f5055a150c106817b0cca179c49488e1114a0b8c04e417b83a624bc47289a311520b8c334809d8496277c745400980da00240bd846f013a05fa156c8f70bce23d20bfc1e31991027600d8097015e01b4004817b02fe05c40f182ad13ea05ac16382a70ad20f640e984930d5a0d3404e84530a8604c41068cb718ee0b94497818d10a50b962f3892911c2229447a8235045e28fa156c09700da00240bd817f003605ac0b882c707b215a47a6409d8ad20274315417f88de11dc2b4801b0556315413f845304ee131405085cd0c3505ee004806d015e025c2b4817b055605fc1cb827f04ee028404685f3141109fe2f385eb122d09de4d185ed122105fe155856900360044628814908e60bec48b8d150bce114c48881330bbe18620bdc00900da025c2b4801b0d5a05c40b582c707b218ac318827702f623942f3809d11c105ee67781ad046a08cc68b8bfd0b5a10341fd817f03b5002603680970ad2006c004827f0d5a05c40b588d9058e0f643158631123e09dc677820f046a22dc0bd8d1684ff263c2b4801b0022078c15589090bd205244c48397011a0284264862913623f8c2eb8dd902790526628829d19dd02361cb84c906350026057898f00da025c0d685690036078c0048149011a1ab40b8816b11b20b1c1ec82a70c5618c448f8349069a138c0ed820f116e160411585a9130a3c742ca83f505f233d2046c98f055624242f489890142186c0468811009e05662ea85d90262262c477884105620bdc13f8140811b078c04641498292053e00d814e8013263c03680af012e006c0048149029f05fc0b5414983c60aac48485e913121334408808d828a30d2004c14f0012263c03680af0926025c46c808d064e2fbc11a8aff0f721b5c0de8143053a0ab2046c0af001223641c280c512c23efc123400980da02bc04b81ad0ad2006c00b80bd011a052400486ad02e205ac07480e1058e10d41ec815903b50026004898f064e124c15589090bd2052c4c48c53037a028436b861b0f7228a432784cf1ae5023605e80af131e0c9c0368493012e15a40f1807f1ede1b4436a86d70e1a1a243dc864f0b220e6435682ab121217a44c4808d04860cac209891f0bae0b9417588ee811b) (q (ReplayFast.packedGroup 6 0x17940a481710e3a05aa0a4c5e502823e5420d806d001215a400d82ab02ae111476384530c3e189c0ac815108ee11d42368131037a0524648885f11f2063441541bd8536244c33389c7105505662f281e302b230cc0f1875e834b10bc219858682b30aac00b885f11f2056448185a5086a23143e780e1017e2f020acc85f063205645e080c5045d056642f851b002e02f451381bd11f61b4c25483870eba11e20abc5e5055605047ca806d0012005c0f1817b044a217c0ac815708de0694481823101c603a421d844101fa2742118cbc3046608be06088c50f9e0ce480241a58556005c2d28435118a03841198bc282af05ec155801718be055c47d83871206169421a88c501c208cc5e3415790be005c513843f0862055c5e3415982823e5403681e30f1211dc66941578f9e0304481414182b2055c0a08097899a062404b417b8e5e08bc68084711a1505060ab8397003605040b8806d001206b42b4801703b6077c32a85270cba196422b83bd036e03a40bd872f034a08be239847719f906960d288b482f7005c0d6800903be076c32e8659036e03a429383bd003615a422b865502ae0e5c0a0817100da05ec192838f116a11c4699417b803615a400481ad03b6149c22b81df02ae0e5c0a0817100da089442f817b1205089614c829d124105ee00b81ad0012077c0ed865d0cb206dc0748527077a006c2b4845702ae0e5c0a0817100da3d0c14c88fb118a08bc1c380c50f1230220abc159003605040b8806d001206b400b84cb02ae278c0ed81df0caa149c32e8659077a06dc074817b10be240c46280c5025608bc112878908ee3022112c38f182d05ee0bd815310da3d0c14b829b218206962388d0082f71cbc4d3869c82b300240d68159072e0e944f14159834a00240a0817b00da054400d8171046215f4112824b09560562125c225034a08c42bb8009028205ec0368151003605c413a824b0e5e09846224275834a08c42bb8009028205ec0368151003605c462d8c511242098626f8f370b3e3c0a125c29918c6137c2d2859f11c208d4638415983f217ac15b8c5b189e318c3048295008e1e443678a590fe6202428d8387037a056403d823309b1089600d824b1d8e1174112424b8282200c0d28911058201b4256885f0a3608c447d857d0aee09b4004817b02a2006c0b881e30e5e08bc2a5824b120616942cf88c50cc6105c191834b017a08340de804915c61b4a125c1e3070e30da117c1ad03b6077c1174231834a00240a0817b00da054400d8171035a055c118861f0c4e149c0ed84a50986092c4018911120e244c47c82c105e213cc7d3424b8ad2176c3978c59053231ca118c06d02820544004817b003605c40ab872f034a06b400b81e304960ef4261823104b2142c2238ea3132908c60f182311219092e39781ad002e078c34e89210532243412581df0b4a14c4781859f0822130c1d5857901c2362c165826b04190966636829918a9092e39781ad03c608bc0ed84c30463241c2238c3a845f240c42f80170cba19640db88c501d203140e8c235179106de00b81d0834b00240a0817b00da054400d81710c9606b42b480170c0e06944f181db03be143c293865d0cb2115c1de872f064a248414c885f0bde240c486878f100636d438281b711f615bc4878697118a0746121824504c2038a0dbc1d30532107c2548387150e317c62e8ead1d9a13441b181b6834b028400d801103c6063e262861513d505ee0d685690caa270c3014159837a3d6406087fd0b4a20320abc01b1d8e1b64112415185f61ccc3f94141801206b400d814101420b1416182c702d60aac32a81db003600442be814f898604f20a0c009066a06b400d82a5054e05ac32a85f903b6132c0c140978bea15f2036c009035a006c036817102d60cd416382a70caa025c0a781da812f002400d806d02e20cd40b582c7054e17e404b814b028237da0a5c57d087a15e20a0c35513ba0994084cd790b1502be057814117dd02be119823719e9027600b8158812f150c036408d813a090a036c87503a600240d685690036078c036891f015e023432a86570ca60a944848603012e05440a58145102213343be89e303b6106c084829704e20bcc47782db0bae04cc097862f1316114c4b98841099e199c2798c8b190e06946d48dd10d8e147c1ed87188213005c0ab8cf50212090c46c823717de056608080e0821333d400b8109013a038446c823717dd055e43a81451022005c0ab824311b207c41198235113e39546014157802e042404e88d901c208cc0a0c235180502760848011002e091412f8a2700d1025e0f18c3500da247c171806d123e078c2b4808d015e002432b82a50c06242413888ef0bae262c17886670ca621d418c81d3184a0a4c04b884114b613ec11a88d9048609247d4409783a60c240cd8135049225cc27989d6811b01b448f80090556242404b8989011a187c0a0809d05c6055a04ec06d012e2624004808d0c3e02740a0c91f13160bc4155890910ea15a40a288110c3205040ac89730bc213cc097863910821eac0c686c8828321d41558909052e0a6c1798c8e811b0aac484891f10ea260c046818f02f5025e1558909015e01b448f88750012050404b861f130602340c7c1972185025e30382ab1212247c2b4818f11de17741388096831f21d41558909028a) (ReplayFast.packedGroup 6 0x276220809c81b718f406a80a10ad21774165814a81ab1534004902b0676006c15385bf00961ba47a2805b00b2066c320858703c610dc2bd817d0419012e2df855b0c3613842bc804b0862097c2d5409d886a027406a85aa819f0c54389409d886a40142d5406d883a13b43a4406387f6005c07284410b5501661fd8017047a040c072404b8b7e078c2bc857707520832004c00900da05042ad8f950292016409980a100960aac30d869d02a21df4024808d075215ec02e8209013a0ce42d28062813b056407a865b0fe2066c21786410b0d018e00b81e304be08344f28240809704cc050805902823e5403680090cae194c2fc8063013a012c06780db02af097c12140db885e005c0ac82470dca3e32067c1b702b2033c43688d312d219ac12780db0fb202fc0a9c1d1177d036e48188d3063a074c0f180eb04d61fec106819b0952012402e82e9101a05e415a8e4e819f06dc0ac841b03c6036c061843f04d608340cd804900ba0ba40a980c5118a232c3fe84a9019e1aec0bc415390be216c43e87f3063a093c2cb81d7056a3722061c15310b6030c3e140db802e2f0c5df8bc9070e0f9411a8bc5119610dc1e1404b82823e5402c81330012195c32985f900c60274008804b01b640020a9c0c501821f2a06dc059026605047ca80090ca617e40318657013a3d1a025c77d1e8e005c2bd8a27086210dc12283c301b6055c0b88153009626dc3ec85970fc9054e5928b2902a62caa0b8c7230ed62efa0abc1e31879036e12288550f8e228c44c88890b2e03045e4409d802e10cc21c8441087a06dc1e1808d0efa15c404e80db164a2ca45958b2d02a70f9442c409d82e61fda046c44100223982031c009026617e4329865700b205047ca806d02a21df4024808d013a055c031805d0ae203d60a9885b10ca1f0c43e80f510da165c1c380c3181503d6126841b0036004400b842f048e21a47c6861f0c4e220c43184f705e218e43d486891c5603d411b85d082a7106c00b81d30a36054c462890f11f61f3c33584a9017e275435086890e8a1d9c0b88903085e091c47f8f8d09ee187c48941718b2e03fa0abc09d0092106c00881a902ae05c40a988c5121e075403488fb086a12a448180cf1c4e2c3a0eac43f08621f3c48180bf0b2e10b20b8c01710be216c0f8857b087e10c421b87c310da0f0c40541578022110421e8068826701640a080090ad204cc0b8815700b205240a08f950ab601b4155815102960b446ec804900c601740ea815311f61f3c2bb84331486240a0eac1d510be21fc43282b70aee106c219886d037b0e1c714417180b205042a68009002e05c20d4c88d02a621520abc05902821534004801702ae05c65138159067205c42d0857682af050400481570672090412f814a82af055c02c8149037a316c0d482c9119106f602c8141001215a4099c657026506a66278233179905c62b4866304863f443014159802e038421a80e882af05040048569065e01640a4869d0267180c15282c5029501660a481411f2a106c03680090ad2006c0a1817102d60cd416382a70ca617e4099845700b218bc0ab8ef70cce056443c899511e2074c28d84ab1d720af43cd86370eda2114279813112ed056620d80170a2213bc0ac81bd0956129c0ea81a9144e10fc36282450fce1b3c7ac88e0837b074c27785110cce151c3b287c50d9a1e540d48eb911da04c441482fd141906a6277897b11ea0bdc0988a0d1099056643f885d09560bdc74c8eb880b30cd43108dc51af2005c7c6841b002206dc07481a9088210f42c080b500b221e44b2893d0fc6254445d83870182024c5be4059802e03a40ac805910fe21a4432886d0f8619a427681d90a4101660ea80590cd224a426f8197153506a60ac80171f1a106c0de843f035212ac4ca887f125223844b589551332065c1d88597194d06a607981a9002e03a402c886910da21f43e1885b0762165c0618c12837b03cc00b80e902b207540d4805910d22194436887d10b613b41d8859715ea148202cc1d300b224744a58197063213b42ae405983a606f446488cf032e01620eac4ab095225020dec1d3064603143528bd709aa134c60841a990f225944c9869711b9055e2ad841b0ad218bc4cb89a11dee144433484ab0bba055c2178439036e07520abc88303a606b44ab84ed0f8a11944be41338012006c0b8833502d60b1c15385f90ca6050c0a4814100da187c0ab8133037a06a42ad854d083607942178439087606dc0ac80f303aa089443887c309e607642a4422583a608c41128979045e25a2118c935119624cc3ea84f306461e12112c1d3044a235c469822f89e61482112c1d306461a5c4ae87d909e602fc35241d5910625b44cd869711c506f62a681ad002e139c6e283c2837310c42bb41a98956129c4bd41598a36145c43641338ab606b42b481330bba11920abc0090c4e187c00d8171066a05ac16382a70bf2194c0a18149028201b42228f371dda055c0ac81a9103a213c0e9851b109a19a420d847b0eb21c5c27b8d79106906a600d81a882b312ac098884c82af050c7ca841b02ae0bbc0ac851b031a0c640dc86d30eba11f423d415983aa106c43f88830cd212ac27d8fa50a2e21b42178433086a091c434887d0f8602f4048855682af075443089291256146c33484ab09f63e920a4c0090036))) (q (q (ReplayFast.packedGroup 6 0x27404981ad03b6036c0a0801b02a2180c37585e50286129400881e313d6176c30f81b9132a25ec27589890a22111c0bf41b98582295c7aa400d80120cec2b480c7013a024c0d681db01b6050400d81510c061bac2f28143094a00440f18811001a130c4f5880f0bb6187c4098511088e13ac0bfc47b08b61d543ad400d86761bac40b866910223d140d681db094a0044404857d1ab6019c0068209037207a40cd82bd101a1914400851702fe206429084fb0fdd06e640480110092019c06b880d083e06f20a8c33b099a17e402d414f8012031c04e8093035a076c06d81510283006c6ac814e81b7024c0d6809d03b600242b4801b0dd2072c82b862b06660cdc30281b903a23cdc0a080db03aa34a467c8d1b18b608d423888d883ab002404981ad013a076c82b85690dd218ac0e583330c6206e400d81d11e6e133c0f280db02820f8430281d51862328c65781172019075600486e90ad202740e583330c0a078c66181e3001202740e585690dd20ccc3028d631881036e374801b0022078c06d41418036074479b81b90ad20024374809d20ae18c426781cb066618143158093035a076c00881e303aa075c06dc14101b613142eb813c83cb1ba42b481cb0666181419b81c9035a076c00b8a47078627142bf84b703aa07940ebc1d71965079600d80110282036c262813883af343c69e8c711a9a0b8c7be41d59a5a315c692878919e9074600486e90ad2027482b8631012606b40ed845d09cd070e48188c50b32245a0dcc56900121ba404e90570c62072404981ad03b615ac00d82230be237e20c2c1d903ae1ef20c1c66b0b66155c71587cd0d061f420bac01704ce0974072417388c2013a0abc17502661acc4d0884d0f462b520a8c6111be9025600d8094829f05b472d84cd030505062f284cd02a2036a04ec0090ad214a429a809d0c520cb413740f59a1e070c6a340c7818e0d4c1a58093001206b477e809d03b606140e540c7814200241a5801b06a63bf404e805b058a15f4004834b00360d4c77e809d00b60b0c04981ad03b600440a7409d8ad214a429a8630812b004409c40938b861534004801b03c602740508093087e15ec07a826b041a040404d40938012024c04e80a10ab615a400d801103c602541e88141018e16242eb863d0c36181419982a502be04da063c5690b0a031c3154141886e10bc049854d001206b42b585690036005c0ab80e5039a026c19681410c61055e004809302ae05242bd409581260274050855b0ad205cc3028b190c35023e0478095116105ce04e80a10012004419982a502be162c0b9843100ce06a627e857a82e7002404981570666162c2af854d002e03940e641578b52169c1fd83370862090412f857a813b024c04e81b90b4d027604980090ad217fc04e815101b605cc0dc8157096d05e606f824482e7078c6754157829215e20a8c3331e11036e0a882771311027606d8569012617fc004801b002215e47dc816d13da15340f185770862169c0a4809d039e0d2c1a6820c82a309fc4c785e91211052619b815682670b0452c409d802e06e40724093813a024c2fc85c31af2052c2bb83a9058a13f42c54095811e025441140db887e15da049c01b01b6187c0a4856908ae078c04e86030bae00440a8813e811f024c047813281271f040498834829300240a48f4482e31f3c13887d082df091c4b4890f124a23cc1388f4282a3156c2824149813a002406d85690c06028419d831103363ac41108103002e156c2a6801106ce02d20a0c1311bf104ce3eb80958a1a02543e440ff84ca15ea06dc5c301b610dc2c340db834a170c06d843b0b0d03d60f1826b00ba083206dc009002e0cec04e86530b8603d407289670a9a05bc0be80da81ef03dc12d824d11bd03d62af858881b715a404e86030142170c004833b01b6066c31f857a81b702841aa8df70af503561318242813b00242a6902b0b7e002419d854d20560354050835b013a02f4099409d81aa028406d8999013a0d4c1ad854d001240ac2c8856b0ad203d445f89db01163ef207ac0d50142036c4cc809d00121534815859101ea35e44aa40f581263ef206dc0d5013a036c3c186a701ea050405e81510a9a0024815806307f60f240ec80a101e60d4c1ad8591083605240b8808b1cae25a407f851700d905c61e481e313a105461a9835b03c6261472b808b012608ac45b414983c612ac25c84b1130a20444b98e570116024404981310456208a0a0c0090676153481580d501420d6c099c241037216aa07ac09d01aa00242a6902b06a60d6c2c8856b0ad203d409988b112a6276c0458fbd017a3d12099c0a11af103d606a80a11af2414206dc09d00121534815859101b63d7c4c240db813a00242a6902b01aa12ac06d85911ebe02846bc895281b7027406a80a101e600242a6902b01b60d4c1ad859101ea0f247af80ff8dca264a07ac3c903b2106c2b4801b099e144427684570ece1d0c82884ed0ab6106c0d6856b0ad23d7c45e89db01160f3c1d8846512d225e4218836f127d027606a800906761534815809d06a60d6c2c8855b083615ac2b487df0fca03d43e489db06ce161c3eb861f0fc6144427680ff0f0616c207fc0a10fce03cc20d85930f7a0b440a540f58fca164420d821b04aa162c2da842f086e1dec2d587d90faa1d1470280bd01fd) (ReplayFast.packedGroup 6 0x2fc41288c311be0bd415c8aa6819f0034004887d10ba19ac06b80cf1c82217a085c10d03b2042c43e885b10ba19ac11b831702730ae41758dc6821b1f0c0c687c08217063431d409790c21f4405f88c88123078c2c3830f035a06c41a6869b00ae025c5bb8be105c620bc3e880911235025e0f18bce80db21543e38889112a228c445888f104202fc175818d09f202440d3405980224002006c10b001a002402c810d00da005c00881ad0a5e025c21d83c300363c94575816113cd0436085805900da094c00680090a5e06b42b4801b002e078c08681db087e10ec22083c31e4a3d1457581610c5615dc2eb8fea821b002425e84bf0216016403682530a5e06b42b480171e4a3d14240862b09ce0f0c2bf8576821707a4006409783b6130404b4103814215da04bc10d021609ac1a7408d897604e2036c059001214bc2b481cd1e8a0cb43184063829e04f202bc1e3061e015a02cc063002200242978059098206b41a784bb0036078c105804f13d5018e006800900b212f426084bf0976006c2bb8e63029e3faa02cc00d001214bc0d681db087e110408181010269013604e8576801b0034004852f035a016426081db02c201b400b8577029610cc2df814901ca025a006c0090a5e06b402c84c103b60584036804d0ad2006c008801703c61df4046800d00c6175c79281cb20ae02f45238349066e18c421783f507f62bac09f8eb1011622840a081510fca05c43f687cb01b61654570818282a3155c49f897906de254a0a0c7cd0aae23ca006c52f067600342fb84a080c7002429785690dd2415c3154059801214bc0d6856903c6018c0a0830902a2028425f85d703b61564315833b013a3d1402c819a82a301b40088067029e0502006c52f035a076c1fb800d2056125c0e7414f971e35aa0a1cb7916f60a645c1414180c605041888009035a15a400d81431d623fac0a7833b0c6218f407f414f801214bc0a0801b00c60c447588feb014a12ec0a1806d035a15a40e581cd02a203fc1b3814f0c62110c23283fb092240aa0a8c63d028301b40088067001214bc0d6856903c6362c25d81db0282177405081430c560cec7a2809d00b208344dc4143865a06e20a0c009035a15a407f86290c5e0cec0dc40ff8976050a031c06d0022005c03180b30162160c07f8140812702840d44063801206b42b4801b0022035c2ac806313ce12ec049862f0287113c23240938022078c06b806d00ce024c0a1414f802e10cc2dd80d501c9018e06b806d0022019c04981e300c6050e2eb857c80c7002429780d70ab201b40088067012615a400b862b0c5e0cec7a2857b00c6176c1c48aeb086610e41e14063835a12fc04e81db0b42018a0a0c01100ce04d60f1857701420e7a099c43303b612fc2be40fb8022019c6b540c7801206b431e804f1e1a162425d8a30812706b400d801103c60b2c6ad820d13d217644f3406d81260044063800902c2006c09b80fb00da031c004809302c206b42b48d8b03623c4c76040fb80da031c004809302c2005c0d681e10a5e12f40ed84370786006c00880d715d63c5206bc01b002204da036c0c70012024c0b08017035a078429784bd03b610dc1e185690036004405980b5061a01b477e8feb15d618c2036c011002e002429781ad097a076c21b80b5044210f42c380b3061a022c06b80f3018e024c0b0818508360784026833b0c3e066c16b81cd017a03940a4859101f604cc7de8999102a25a40368952826706143f387bd0fb21f5c036c4b90a2601b207dc7e31f7a264a06dc24f04b61f2a06bc093002e06b400481e10a5e12f40ed8437078610f400880d7016a0284004852f035a15a458c82291d521544196849120b1035e0048017035a078429784bd03b610dc21e856b0ad2078c2c3858b13a219144ed80e5069a0732063c0090a5e06b425e81db086e031c21e81e30bae161a063c0090a5e06b425e81db086e10f458c858b1bca052a049c0090a5e06b425e81db086e10f40f08093069a073c0ba858a813b17dc3314093801214bc0d684bd03b6024c1d084a0812f3c940044093801214bc0d684bd03b6078400b8409012603940e44093866e090a026c0090a5e06b400b81671e660ccc7e882ab009a078425e81db081210fc12180e4809b00240b382ab06660a9416285fb0af900361fc8394801306b40048093018e02740ed800d099a01341998611054d00360068093035a02740ed80c700123c7c6ac80db012e0136026800d013a00240d685690036026c0b680d681b701340068093035a02740ed80090ad2006c2658e5b0136035e374905701ae101482c40d78dd23fec0e5404d812606b404e845d03b5003604981ad013a076c22e8009018e027404981ad03b6036c0a085e5028612942b4801b029e0cec7a281510c061bac006817f09861184026813301f62502026c009029e0cec2b480c7013a024c0d681db01b6050400d81510c061bac0dc800d02fe130c7a285e50286129431784e7075e04cc05e8989128224a44d082f1026a05dc35886b70e8a1a240ab817901ae23843f3842b009a1ffa0abc94112d6137c20f851707d904d615d82bf11ea229409a8d5b0092055a0dcc01b00220b9c18182ff026d03ee00d801103c603ec498813681f706b41888135033606c447a824901f6022c1f787e682ff002419d8569018e)) (q (ReplayFast.packedGroup 6 0x2403180590b16005c074801100ba02e473f8091011e2e0202ec1ad0036004400b830305ce06c41a580b5084211040ed84bb1fd10166031805900be005c00680e900ae002423381ad03c6152c29680cf096e070c18285af05ce0d2c02e856f0c360e542f284950916024c232806d068a1dd465c406d852e08d425788d706de232a02ec2e7069612dc00b85af038603a40d685690022180403681b1016a39a402e817d0d71017600b80e91ece024c04e809700ba062c2be4097812e08dc3ba885b0ffa05146224097802e03a40958096813b0a6414b8324812f005c07488d310da20340a2815280db005c0748011017239fc048808f0285018e02c800900c614b4067857f096d018e02c805f001206b400d801103c6018c0ed84bb09820f7c03682e7069627aa036c01b05fe3932031c439096e0cbc04e8d7880bf003400485690036005c1ae83c3078e138c3138061096e10e41404059802e003400485690036016402f835d078e138c313806107a20a02030c4bf098218040b4849c80bf01641e4805f001a0024233801701d20e5460e81e319aa35c466e405980be005c00680e900ae0024008806100c6188c2c5806d017239fc02c406d835a162c173834b08420d3400b83c3072a00440748093003606c405a8a15088201b425d8465014a12341e6809680db15a400d801103c6115409e817d0215018e00b805f07860184173834b08420cbc1a6801100ae00240d685690036033c3148aeb072206c409e80b50982076c22081070269018602b83050b19017e02b800d00c20d54182830300da017a030c009097a005c00680e9035a006c173834b069a0cbc2108063015201b41a186730afe11941e684891d523a242bc8c1d00c20242054c009097a005c00680e900ae06b42b4801b00220f0c02f81b1026202d40b4843f021e162c0ed856f074e1804049809781ea030c60e4063802e00340748057035a006c008813f027a06c403180b5087e1e02031c017001a03a40f180ab012d017e00b80e9002202e473280598122023c5bf4057801a00240d685690036004400b81e300ae016413380ad0152018c0f084bd087e076c291852d019e18c42c0830f05ce2c641a5832b1bc603a4087805f026d030e06182990536312a061c85f12060314462406380ae01640318107002202a400481ad0036078c061857b0aee017425f81db019e175c09b40c380ae01640318107015200240d68581019e02560ed84bb0d15024e7a180af11a5018e049809509fa018c1a580a118c2035204ac05700b2024c06c809501fa00240d6857b0afa160425f80cf03b50256061824481270164049805700b2003400481ad002e0564074852b03b612ec2608094811b1304046409581520252049ce690125018e08184fc80b3002400d801100b212ec25f84c1097a019c03140c38ad23f2c209865b0b02169a02cc057043600340048467035a15a400b80590b02030c05f80d7045a3f2c19c8e4506560f840f0852b0c620fdc2bd84cf07ae07e40f180db02722f7c65d807b06bd036e0f1812719a1035e00481ad0b5616a44ec81e103be13842178b188187003400b81e301ae030c116823701c208d45ef40c3801201642c081ad018607842bb81e30af618f476780a10aa213f4024852b03b610bc20d85d703f20f8402b808b08ce15a406d8341048a077431880bd06c2133c0a088a101ee04e465d810d196d03de0f18cd1021a331206dc8df0f96233c06d862d1cb203da093c08306bd035e00480590b0206b406181e10aee078c2bd863d1d9e02842a884e1002213f403380570a56076c11485d707c2022c006856901ae02f40ac83f50282228411683410c62133c0934139808e1372093c1e319ba332c086c27114f9035e1f0800d0012119c0d6801b002e078c122833d0c460e4c123817d091e035c085cc7f187a064c67140d7992e347c7018d248187003400b80e3048a024402c8581018612dc068c1e317d1030e02c8581001206b429681db0186161422140c3802e06b400480590c3e0e4c29681db0c42003407182450122160402b808b075210dc068834b1ea2030a068c00909fa15e458c855081870e841d4839b0142052c708816f0aae1f343fd81711e8502fe071840d060d01660d680cf03b6170c067805706ce161a02bc00d035a15a400b80570b06161406780c3017e01640ed81a501c616ac2098fca817f016405f406d801212f403640cf801215a429187a68187016402b858500da09e40f180570b0a160c00485690c8e0994068862b04560d2402640bf80ae16140d6856904ce10ec33d80d103b5024e049857680db00240d68569086e0d0c3d381da80b3015c2c1806d0011015e0f18009035a15a402b858104d2158c33d812706920344317862b017e01642208e6303b60e2434540bf8b42157a02cc5690c5618bc068800d001206b400b80e100b20f0c0d2859f03b6105c241866280b300240d684e7076e06b423f85c303b5015e0f1800d0012005c2c389d100ae038402c852b0a5a16ac25b809797d20246061886d0fb202fc4694059801206b402c81db00db12fc25e857680b3078c58c85690ad6161c18789db13d20994124834d001a274400b805701c206b420d855b0d3606c402c806d0122025c08580cf0f861f2c3f287cd03a60c6411b866b0271033e0ec80cf0632) (ReplayFast.packedGroup 6 0x322459a85cb02ee05fc64e417798f603741ce81771d8905fe0048e2282f300242b6417783f227ca0bac28d213d03766528c7b1f1232a206bc4971c96035c06e854282e30a0c79c416f801228aa088c009022105ae72f879c82d30a6414b8c6682c3026c0b54159846e1aaa0abc0412031054e041821882a310c40ef40fd87ea03f20a7c0091c01052e00484148293047c20c4147804e00945824145823a01fc3554143804e0094581414180f601fc5e7413f804a2d0a049c3ff1f8216e404981f70c3a161c1e883d5072a0e940ed40938126066209ec2351ac227ea09bc289033504d66638c7b19b6064c61c413382be0382098c07d0d0104be14c82e3059d049e0048de6822300a404f410f8a5e05840e5410d86d23822085c2cb04ad042625e849a820f38fc70f83e10a9d027e1b5809e820701ec1198d7d0ce903fe01d8047167503f620181da81f7032466440f380fe01d45c6403d9e62072201bc03d008600da01ec03d177e00e4589403d807e00f407940f7808600fc5e240f589822b92079c035164900de01e8037162d03a616c84cf0909036e3798a0481b300241b48e0081af125c725854302fa14cc04d40d5809a0814100819a81a314ac79640cf9dde013a063c11b1dd5030e08b90768173045481340af806228b2056c119209902ae08e8d84815304743a740a581022882050c36b14a102762628504812f14cc3df40958b92422a048c3210c2d01b6261867280c7047c735405f823640e202ec11f1b1901662e58e7480af180c2968600809b0a243248f72809700ec36d8fd4803718143009017147214bc25f81da802301fc08d82e30d0e35a2006c52b0a5a16b2004c00d001200442918a348023015c008401782360b8c3554011818e00360088059009a0034004801b00ba005c2dc809280370024373804c80230164026800d001206b400d80110a5a196c329804b06b60b44165805e8097002402686530a5a006c00881e3009612ec031404b835a012c0ed405f80be076c25d813c802f06b400b81db012a01b4048409587f6051c05f406d86561bba02ec05d035a01b40ed405f8ab6416c0d6801b002e012c168816900be0fdc250405f83c212f402f81db01c610f412085aa80b3013400481ad00b2078404a852d1f8102560d6800900b212f40ed801703c210f40268409001a289c2d58e050095024e295852d0b4d02462d4808f886616b2036c04d00ae16ec2d3842f0b150166051804d80b20d2c02682c500da0d4c0048ecf035a15f425e81db05ce0172036c059009a0b140048ecf02950166004804d1ea63b3c02b81ad00b20d347e882a7092a121c0ed85c7021101660268057001206b42b4801b0022078c036819b065201743158631011e01640498095072a10bc0484095868610f42c540598ab6016402b8009035a006c008801703c6113c4f5813f03622d8472040938ab628e41518498811f076c052806280db01340048ecf035a15a400b8349054a0a9c24a8163090e12440ed808f060a18c4273809300d9023e0268349054e00241528495035a121c0ed849102c63b3c2b4862909ce023c049c43b086e03ea047c04d054e00241528495035a121c0ed81631d9e005c036c3c303c210d407d4059801215a40f189e9058627d41be828f0bfa0c2c315404d80ae00240d6801b0022005c0f1804d03c214ac02c806d016a10d40ed84bb0982023c7f589eb13d20b2c768408f80da06b4004804d03c214ac0088057002e016405a843503b6130457284bf029e01340088057002e016403680b50036002429581ad086a076c26084bb1fd501b603681ad0012013402c852b00ae023c0488094811f0024026808f0a5606b40f08133035a07842bd408f80da006c00881e3011e1c2c6f0820c811f016402b826d0b1501b602c81ad001201340f08057011e01b40498d5b0ae2162a049c1ad06a606c2036c08f00b2013402b8009035a006c00881e300da0246219858a80db14ac0ed84bb098201b2047c009009a14ac0d681e1011e12fc088408f835a002402681e10af90166004804d0a5606b40f0801b0022078c21781db097613044f58b8f0279013602b800d001206b42b4801b0022005c0f1804d048a06dc071834b06560ce402e863100b2076c1c48063898227aa02cc4411fb1013600b800d01d200240d6801b0022078c02c805d009a018c04884411cd2017c0ed84bb097e13042be806d841627aa031c017001a03a40f18be100b2005c00680e9183a018c0f182e3179d018e464823503c62f7a026c059002e0034074804d00c601b40498017001a03a402b8c03015e2f4c047885b032e237430f8588812701640268063002e0034074805701a2023c04988b3041e234a049c0f3012622f410788de8127165c455885b11c22314176825503a6147c18f82b704e20d1c5dd88c30dae1ff40dd812f031a2092047c9251192165c48e406d8ad212dc3008bdb18062fdc5788c1e80c7005c00680e9001202842a884b71839013602c805d001a00240d6809100be013403180a10aa20cf42bd826b0335018e0d6800900b20174006809100be15da026c1ad0012016402e800d0122017c2b4834900c60c2c026862a80c70d4c0d6800900b20174006809100be15a42bb85510c5618c407f83110721017e25e843f03b5017600485690a462e4202cc00d00ae)))) (q (q (ReplayFast.packedGroup 6 0x11bc170807f025d0b860eb86790de60b84172c00902de3302170ccc320ba320a017c39d00761ec403f8075005e2e2a08bc1191992045c61d42dd815a1c243d8419d999a05bc667409181060f9455a8cb7008e08d40ce82c303e6364c6b9859d05ba0b8415982511bde0242065cdd301950b6e020804717bd0b5e020803b16290b46011867c859b0b8c26b819c85970b8c26b8a7c859301d45c542c3846a355215fc03b008a2c8a15ec047206d055e1f5815685773684224407987d601e47874131806a04c20d3c3af053a052c02e8b43197a00940a583af053a2d0c01c81a70172031c00b8be71876339c11a907519c50ae601f867f1d550ade08f826e83d303645f5417f86d20e140f4817e842700fc109426f807e3aac137867e853b0a74069805c855f08e4690429d853a0abc0698cc6856b00fc7e18a2f1d390ac6148824a855f0a7415782b50562034c14e814b0aaa04d215acfa30bc6034c66e908917c90ac60698ce0855f0a740698cba855b417466e41f783ee00fc39e82648553021427f850120c90a7682f80d3029605661b48158852b00fc50b8786851f0dec0554259a18209646244289804e2e4a136c02504d90a061ad824284ff020c13dc07f01a907fe27283c6825b07fc096427982360b8c0394277804a2d12109c233042509d60128b3c84e30094597426f8042001400082991c72086c29f426d804e2c1a135c025004e2c42134c025004e2c2a133c2991c71099637186f7212109861138e3884b70da48374257a06a3a840814255850607b2094c28703dd034e0948369005a034c00f42538ca62872127c4b51c51092e0908a2281a310c406840a5823a0292085c25f0215025e21a809680c3152c03042398066370200bc07f002d01de0128076841b020408e820c8463119c4e4405f89ae02041718bb30f2e3abc02f421584360b6410a422f824e318a086c369003d0036006810c8457021400f4223808e3c142c786770e6e0e6c2338d5d044500be042802e831707e40c54225846a0f9446a42239d4e27c471b42159f163b2c786417787ce01f42dc82330df61bc439b821502ee0d9209cc0a303f204e2110ca090145083e1f28238841b002c39f823883ef0fa46d8408f8ca6023c4ec41a7823601e401f81a683e3053c6a441dd8e52280a0ecc60f012a39f430041d583461bcc79141b18522283a0d3c2e320e5033e2e580ce801306c4004819586d605660a78ce48233047c08c8c34829b047c63b4009801204be1b5814f190103f611a835880a7014c39040a7852e11c46c0407380f60562004c00903ae01cc053812f01fa064c74740fd86d603240d440a7801201cc07e854b03ae0dac09780a701ae011c0ca80c703b1029e044844508023d3c52380a7081606e2097c36b00120224017807380e60084004808903ae0dac0e1802703262e12039c073008e075c06381f080e70024039812f004202241b581c280e700240eb80b900e617c461b40738012075c03985f102362e5c59f8039207a031c37b905d03b904be0eb85f101af064c61b4073801202241b581a68013035c0eb8073025e00840648008825f021c023811b00fe0b8c0ea8f991de6366c37b870308ce417413d82911b7207da039c1d702360dac039820d025e049c0a6420d804e2dda039c1d701ae0dac171804700e63bcc37b80c71b72049c5f641f797d237345f641f186d6049c0f2c36b029e33b206bc0d701920794010800883cb075c08d81f103ca04bc0ee41f181ae03240f881d7023601fc171813a83e300e401f81111629035e0eb836b0192064c0f880e7004e2e5c5c281f7034e035c7d18b9e83bb0dac0ee41f183ae046c0f881f703ca3dfc37b8d6c83cb2f8c0498be883bb07942e781dd012633aa0fbcb9701262e720f8c07303ae046c1b582e3046a3e8c355803f02fe173c5f6407380e601e45bb41e98b9e42320f2c36b02ff05fc0ee41e381120dac01541df804206da0eec12719b107660938c4083af0dac0a78ccc835f0eac0c48ae481fb021c07e83c3078e138c1ab40fd810e100c07e8357035d0496092835c83ab011c0ea87051d9907562378d9a83a700e458d41d1811216e42028624820700fc08141cf8072031a015c02b003d00be01781c28187020c11a80c2839b011c01d8b328393117c02741858b7216220b5c1ab016103a60b58e7880bb31d402e80e90309027e01781b88013002404f41c3801236420dec009140106ee0048ee08373002451941b7801230ba0d8c00916e106b60048a18835300247c241a780123f5a0d2c0091ca5007e004801e833308d41f2818281d303540cb8c7918ee047c041804701d231fc11a83e503061cdc33a837f06c9065e00485cf1c4503a604186530b723f047df83e1045a1bec378873702a603a41dc41838ee6166a083c22d0436041a02ecc83030631d40c28c7918ee320422285cb009e033c22c82d900b9062e1cd8b0c82ef0f240bb41858012105463e418381b232020bbc21b1c3d05d62378ec281ab035463d8e43051a32a206ec2991d3a1a0413e86e301ba38c2069c02d040e3d9c1df8edf0746034c73f40dd83f207d206acca918f6324c0bb8b351912172406e811f0c1e05d40c18c9d073a14ec3c68c29009b119c04a8603066a0a8402680d5033617147d841838b9205fa0bac45902e905de6558c931952) (q (ReplayFast.packedGroup 6 0x41746564079808e02b2031c033019201e403181b71a89018e08f804701063544031838100ed01e6064811f006641fc1718079036e035203cc04707ca020c03c82650e521cf41c583731e09029601981ad014a352c0238d41015b06641f280830e6e0ed413283711ef502960d68047014a02b40548cb0815b06b46a280a5823e011c019907f05c603540cc83e501061cdc03c837f076901ce052836b024e01cc606807b01f901ce1b5812700e630640238033023e308414c8e390436089c60e813d170101ce1b5812700e6353c75586e30dbe1ca43798d4b00f603346c98a5316d501ce1198033023e01cc056829900c611bc07f837708a102b61b581271aa101ce03d804707d60994039872901850296122824702ae02940568c0d010603f669b82b71a7d02b60938c0d046623541f48d3a814b055c12380ad014a306460e8c2107ca03f2052c08300660f9c119813b1a96353c0fb8299014902b61228127015a089460e4157848e34c40d98127182a08cc6a08d4902ae0d620d9c245182a08cc0ab88d48277047c0d08379027506c608d82e30425069e01f80391639067671f85311f7d056601f815882bb0a5c6204159808e074a0aac21b03f2292a07fc07b0571039e0a580e681d300840aa40cb80520aa203ec3af0539008610282548007000c03e8be3005e00842dc804f04e62c642308463084a39147e58e3e8153285c054407d800607a2010cbeb0007052c065800302b2334a001c0cb000632e406c8cc10007032c01080e900fa00246688cc5000631e203ec00919a208cc03e803f198a047c33c86ab206a1ce410a402186d2053c0744003804208cc26b82e3000600446dc870703a903a60658cd70012337c004829d00fa00fc02e80ff09ae03a414a82748197052c0658cbd001206c466d413b8ce20dfc0ae40cb827632dc0d383e70276032c020811f0366330c237819c8367032c0d3802f0ca6047c1f38041009e116404a8da6834f04ec65b813b019606cc6618cbb0082047c03d8077034e41a461941b382de32ea09dc1b1027502562338094836305dc017413b8012331c00480cb0b96047c0d88ce105323aac16786e30dc20b643a8878b027506c606582330b9600bc329860f03b218041f082528197032c66041a79db206f414440cb80123304017817719bd01c60388041204a03b406541a5829630ea002c00500020aec81441a187ce010403c419d809e11646d3415787d60f9c6a240cd87d64092039c041023e01ec33a86991e521de439583eb046e01cc0ab89e10b3a0b7c0664195873a2cda0c8c14100b9060e0a5840a82b7035c669414d851639320a4c02f19a1051666b814189ae047c02784591762112c1e4874d21523c3209dc46f0eed04be03f811b1b6e085a08cc02f19a5044607c802900c903ee10f858a81cf069c66d40db846a00e40a240a7806a029a061c379071502de84f8cde814f01c4168402f805e048c01780a7005e03ec01780c9177a31f46b18cbc814f0324671402f829600ba052c3711b590246010822b01cd00be048802f19c632fc05380a4815b0f9c14f40a7942e31fa052c047015900be0488cdd012200bc0888b9d00ea009c1b58ce31996047c65f804700ee33ac0d28ce88123024405280a701060f9461d8cc9197a08d414b80c3058636b43718373016d029e0ca8cda814b024408b802f014a020c1f282bd00f22b5c527823503060dfc39b8f04814b02940eb8cc6814b029c15e80a515ae009c06d40a780de01ec03a80db08e2046465d8be5173208d414b815b01f2029c0d98f6a82330dac1088bdf03522e4a06dcc3902222e12052c07715ae30fc61c816f18810246048802f199231f403f80a519b60f9465e8047046a417411180170de20dcc55440a582360b8c03f81111d2a04bc65e409181b60f941d7808301fe017410784d70e6e1cec39f8d5d0ee61afc34280a501220b8c3cb81490362068206dc02f01fe036c13f8cc700ba0b8c08c8001197608d436e829106f20e0471b84670f1904660178119008e32ea06dc0ff005e044409d80db172a009c0ce836b00ee01040a08be081b700bc07f80db05b6078c0174141811200aa06dc1110276036c01381df17162ddc17183eb140a1bc41bc8aa881b70b9406d413b80fe0b22097c0470275046655d8abf009219e433a86f31aba32ec11a82c303e6364c3558315052609440fe82ed0e29036e0f2807780161cac237902906ea3afa017c02f19c609dc03b8b45007602b663f80a9851e02a203bc02f19ba00bc0048cbe805f00bc1d7805d010601dc5a18b3d059a2cea03bc02507ca00ec03b820d029901e60418f0f06e2272a017c02f00f2336c5a0827f18720094056407980f20652056c39d015901e615f807901b62cf40c98b2281b701e403f8119004a0e7416e85e505c101e66118c77042231d2017c02f19b62d0402e827f0076009477986f719760ab4663402f805e0b5c0a0812f16862f9c09f8c7d073a0fac11b8d9f1baa01e4392819101b504be16b80ff025e2cf458a8b3105c60fac13c8a0506f227f2097c39d004a05043d8846f05c100be0178b4318fa04bc0a6c11b199104be1b58089003e0084664807f007619e4379905d197900be01780ff823a0532017c36b0112007c010802f167a2cc407f8017046a2cea017c36b0112007c010803b005e) (ReplayFast.packedGroup 6 0x47c64540dd990a047467940cd988a036462640c387ca0e7401d8d6e81570734643409f8002030c00185f10002030c0a58cc90192000c04f8b95004e331c14e83cb167a00e40558c768187000466280010186002466340c3818600040238c770152072466440c38002333205dcd6102a502b6000805c814f076c08080be810f28a41978f8a808700b4043804280df00c4771821d00de07bc1008136814b18f411381848087087c83e8042810f080c14240799aba3594023838b03163f52038c085206501be01880e480a3011c783404b8582093a021c19b043e04b201fc0bb14ee3bfa01bc3cb0b1d002e1e5800b0e3e0e0a00fc025073a3e82008c047015100060a580110002007c0258d1501263494019803f00a200da01fc043007e41240db8c008097011c000801100a200dc69280730022000400f804700a200dc69280a1180208cc5d6804b16b205c41b58127029e16e410382210af1012e0138033073a01c407683e1009607e471881eb0506391410f405180fe325200fc0110002347400f8d1513f2349a01bc2350472349a00fc011000200cc03c8d2500e600cc03c8d2502ee3002008c0110002007c06c8c99019200cc0db829d021a01bc06c811d16ba00cc05280731a55007e06c8c990066047400f80d316b9007e0128257180900460008033003e346471689f3051a086c11381f9040e00445d48b5717fa00e40398a491a2d007e00f8001008e02a40198079006e01cc64b40378042020c02383af006600dc1468239002208b411a80cd180500de0418047180a05dc69581f704ca0dc40ee401f8002007c03980c9006606dc6898d1f1a42011c11a8e2d0472089c5d5401f8002007c1b580a1029e34641b5814f024e011c6028baf1a5e01ec01381fb00ed007e0008d1317fe011c03d8233055d0046718815503dd0006028801100fa000401b80d916d600946a78b6b039e32b2008c01f00660144000818303720364008401f8002014401980370306007c0db8bb7053a350c5b280270072031c06a401f80a203640008033002330640d88cac8003014400f807d023e00cc0c180110372096c0008fc901b207e40438103163d021e7e481f9044e060c0dc811f0072099c0818c20800300cc03e811f0002009411380d904ce2dca008c0510306007c03e83690066021c01b80a701b2047c05680110072030a008c033167200440398b6e818700cc34086f70e0603740a78128815b285c13640a7806e00cc028801f0306021c03e811f014e01f4056803f0072036458f40ad823e1a0437186f70e0627e409480c306a1029e135826f028500de12d8050803f014400f8036810f01bc0864037823e00cc0698087012617c40d680d9042200dc03d8bca806f00dc053802504e209bc5894087810e034c01981830372096c13d816901ee047c05680250d023a74371827d03da07e40fa80d50326319a056cb6904de2c72043c033010e17c40d680d3006e024c08f8211028e029c03d807516e9029e34086e304ca31c47558bc8810f034c08f836901aa064c0538b88803f01440568121006606e41b4801f010e0a740d3811f032e03a414c826081d30da40f840e5843a07aa061ca2f03e902b602880d306d20484019801f00de047c05680e5035a06dc04980d9018609b413585e3028503961b4814f177102b60698369024200cc00f806f023e009c05681ad036e024c06c80c3818603fc5ee8fa31839030e5b980a51aa102b60698369023e029e01980d5202640f401c814f16cd018e03a80271f2d016608f844a80a3008403185cb1c5a27cc146820700a218f4027821f0bba118423184130ae2053c58c801902ca1094072405180c627cc716828d0b96008431e804f044e087c2ee8f7308c6104c2b8814f16320dac1ef80cd0a9a014402c40a3811e1042031c06300e603a4031802101460dac0d681790b72028407d8fc11f7e0f8411680a7193e30242f18d38814f00cc08f8211014e02b45e18b7d17aa03f40138159018d02b614c80f30bc6030c5c640a786d6303c1178bb501fa029c5b140a381d234dc03180210066033411680ad0216391419b8331142204ec508811f090a3734267846701a23e7c22680a304961d2c0fc81591af903a6031807301d2018c010813906d606b40bc85b901f63f047df83e1045a1bec37e8d4f05323b346d6839b0146081c0ca413980c600840198139019a042c7228a110277186c7e98c61040e10c41d64139804200cc2e781270ca63f047df83e1045a02b40858631066214946e68f5708ce04e2074c06300e6018c010803301d20dac0d681790b7203ec7e08fbf07c208b437d83590de21bf4094caf7196903f63768207037a39da074c11f008e018c01080330b72033411680ad01d2042c72283e106b203f2085c21f1426090207ecc2102ee3522074cf81090a0f842678dfb01d101ce010803300e6196c10f81eb03de080414340fb8cb6187410f858881d336a407d846706623732066c5b91f7e067471f865b082210bc07d407380e63efa061c027056902b60108033065603a4085833f03d501ce0108033047e08f410f812880c701cc0318d371a76032401980ad036e34c2056c0330192004465040a5807200948474011846a135c171905d03aa0042031c073014a018c6a5803300f235041b580890386096416186df0de6))) (q (q (ReplayFast.packedGroup 6 0x90412f825d00aa041403480b1016a132c21b8a1e8037004c025804f0016194c00d804b001a006407c80e30052169c01e815f00b100f6025800d0b4e03e4009856700523984300401b809600346bf823f003203e4071801306da159c1b48057054a006a009c00d00961644027836d06d2022c024803d017a03e46bf80430026127c155817b12c6242c3f0842301e21a843d7805b13221684216898680b70c84328829b196d010e076803d808600f4006804b02fa01542d585c100b60cec19a824a80b705f41b683690052016c03583ab1cda3d142a1405b86da00741b48029041601e40cd8e6d0356023202cc0670ae6019202ac029067209040828692808700f4027836d001600341b4849f02f6259c4b18877018a030446d87e106720414120403d809e0db4005800d00960da41b585ad0b4e098c57e8241066e092c02e8013093e05ec0da8876801b003401e817d008500f600680550096159c00c803d01f203840df86530b5201640878e67022215c4300405981f2159c01485a91cc217fa01ec00d00aa012c01e80591e62150a02cc01d02fa058201ec36906d600a424a80d1082210d40be8066801b016c1b5805500960da401e8077142201640068dcc80b30da41b582a5066a0ca42d4843308221494242403d86d6017402a804b0b22013c1b683690116012424f82ab02f6236c01e80bd01f2016201ec36906da05ec24f8013001606d401e887680b70dac02e80550096013c1b6836906960d4c173805b0026293400581c7036a01b424f805e80db0da41b584850a4a028a02dc04b030201bc021c9cf003a010c7ae816080b30db41b4849f02f61f84485824d01de0c7411d86a080ab0f840258029045a168c02a8003017a03e411f804b0b22013c1b6801906d600a404580dd00ba016c02c869b02d60b9a02dc36d06d6340c678819305c601fc38082b1002501661b6805919e60b8c3e98fbd124d01661b5836d0596033c67b405586d200641b58337012e037c2998fcb0d2a1042025c5670032012c0be800301f2015402c83e101c60cdc121835503961ba44034059809e0dac02d80591975016e027804b02fa000c02a80f9017a061c00c808b0092038c3ed833704860a94124825f120a03bc44d82b321ae1a8a02cc36d06d20dac80e80590a4a139a02cc36b06d24074025817d009e06241b6800300aa28940c3856701ba017404080591aea21ec39d86bf00b6068c0d5819f05b218c419c81510946273202dc02900e2211c0c682290656248a02cc4d71979015607c836d0ace0da400c836b1afe038480e85330dd2415c82c404b809603e4001404b80aa012c014806700ca15cc02c836d0032016c05985070b0e18f4232405b80520194033820900aa012c02c836d003a01b42818465029a066c2b38019010e14a431e841301c2000a02cc02900ca019c00e856713d615d431e85da809700a402583ab00cd012e1d5836b01f2013c02a805906d2156c2a5840f0052012402d84bb00160db400e836906d6017404d8161002606d43fa887710de220443382f9070e107c025405b803a05cc4f54059803a00a40c7405580b2000c1a5801d06d200641b580f91afe015457280e10a6640740f0805a80df159c15086131fe1017e0bd8876809f013c04f405986960a02027c0a5000601bc1b6856706d20dac02e805919b60464669865305c6013c300860f19c9013e5ec80f9003200a4148804f01763c7c1168e6113b10166001836900320dac02e80d70522016402f814880b30294001806f00b23694264902c80b301bc05280d705460a441b5805d023e000c014827f05c63a1c380821b045a2abc0388d7f00b2023c28489cf03b5013e07c849502c6059c08880e1014e097c065804f0909035e1b5805d014a000c037836901e605f408880d715c903ce01781450291035e2b386530aea1802052c00301da01ba021c0f9003a044457280d71eb605b40528043054d035e00c81c101ad03b607c836d06d200640be811115ca01e425e876f0932035e4e780e2814b00740c082c502d901e671b8fb90a85015e1b6856706d201e402a860300ae126c08480f480f30b4c16a811080df01bc1b6836b01ca045c02e8079149a08b404f827f05c61c04759815c80f30dac02e80e506da0da404f8079005e035c08c407981f20db42b3801906d608fc0e2865b01c2415c31880cb09cd01be037800300ef0db42b38369003203e452680e10086006e374801a80df0394116836d06d20dac02e809f04fe0b8c10c86f102b6357407c836d0ace0da400c8d55005e01e4148865307c2006c071405981f200640998a4c809f013c02ac2c7058a0442027c329005236bc0cd830100e1010e00c833106660382005c0f301b2013c22c80ed17ea2fbc02a8bf317be002c04384cf00b21d3439c8d8716f2029409590ca80172f7c06c8bf1009e11640768bf517de047c02a8bf3008601bc58b8b792142050c1ce8077001501565f780f302de2fec07b8b1701f6015207bc0f701e5015601280ed17ea047c0648bf100ee05d41ce87210e4e000c3478d9701e600cc4f9828d089207e422c805481f7036407940f79e92000a079cbf900022faa076c1c917f101de01d807681d3000400440bf810a0f741b380bf081a14d47e040e58002000a03bc03517e1001603b83790702001206ec0dd0236) (ReplayFast.packedGroup 5 0xae04f8cb6800f001c0484027800e00aa00ac007036d0036003800c8027001c6d5400f818e027a003c0c90246009c00a8c6b197a044c00782e300fe1bd48098007007a004c7db8207004a2d3a00ac027000e0a5c000800f0226005401f8003030602e403f82e3023204fc74a8e8701f2086c05a81af017d00fe0008c7c807b060c013ccf300023322009ccd30013000467e400782422ef40008c25004e00f45de80010012003c0898013149e02041718007007d00f661a800118850026004903100023092004c009004f03240668001034900260048007808e001c1c2800f0226009c62182bd040e0b8c37a4009807a0024619403d801e044c0008c43149e01fc842403780363d241344031829e006a013c051008a3ada00ec09f19dd006e0a58d09003633dc66080330062009c67f807d16a6009400e800b0262404c646401d998200cc0138cff0296342467b8031003a343474284670f263232013c031004e0684005801d1a1a01cc66040279982009c0128ba516b62d4a018c01d1a1a00640498cff06d6052c6848179024e344467b811f00620744005403180f601040024029806600fa00eccc1191a00a400c80a1174a009c0188cff003a002c11b8041002e33da00ec02900320dac0938d11011200dc6268125003a342201bc029003202845d28075004e0dac0938d11006233fc56b81151cba34241f081fe806300a400c85f10016034c5a98025006a33dc13c8c8c8053020c01b8b530062030c67f80290296342467b803d043632348358685042d00f60a58d0904b60da406481bb075e010c2a980331e7600f430d85890d5e190c1ef40438b1600cc01ec14b1a1207ac2b9866d191900c601b8b53004a00a41e483cb174a00c40428fc9044e02d40fc80eb015e043467f83e5073a00ec0299024806f00a401b83c9079643345d2403781a633fc1f2802d01060ed439a8691040e1bb45ad821b174a009c04c80eb00ca01a41cd8037008a05f4626402980522d4c01e8b5b174900f60148b5300160f2c5298fac8053002c012814b1a122954646401d80360dac06481bb036e2e94016807516a617c467f803b0009006e08e8c8c803332ec009cd051e92004c06c8cfa802732ec6828013003207246814019969a00947938cf1023e3e6406a40138e562d340098d0302ea341c30785cb073a3c9c749838d009a311a009c72b169a0e747938231071900360d48b5b0096003400d80bd003216b42d3826304822bf419b824b001a159c00c801306da006c05e804b0b5a169c1318afd0c0a0074120833700c20cac1b48f9f09090066025800d1c7e012c009865f0cc2006c05e80190052)) (q (ReplayFast.packedGroup 4 0x4003400580022d22001c02b0006001400c800786d600c2002c14b197a31d40a0801a8007052c04f8005000e052c0748cdb00062e6c74a809f01ce0024023811900c61cfc63e812f020e005a001c14b013e03a40738009008e336c04181190006003409f8b430016007c1f08e3f045a005c63e400b8296001e08d8c7c800b002c04f811f0006001c0048047005e003c03f800501d233843298011099e004c1f085ad045a005c012904b001a2d02009ccdf012a36a2008c14b013e047c0038009008e003c03f8005001603a467085cf005e194c24281e7060a376c30085d7013a02da003c007001f03a4056400781d2052c04f82e300060da40058135053a2d04003803901b6003c66e907519c1002e04f83af001602b40088009053a05045a3400b875e02b401c8011004a0024007817e8013002465c800919ae052c004800b075e027c0c88cd2801700240748cd08013007400480010036000400580190282321a004c14b0011002e00e83af002a00040098b4b190e052c005807b006a33f401990131de6008c0508ba08027022465c836b0025005600a8027001601ec00e814b19fa047c65c802d040e1bd41718c86804f039400ac027002a0062013c0270002334201ec20713e6006a00ac015005a32e2013c08906d6009a01bc001006d) (ReplayFast.packedGroup 2 0x180070296002c00080190036003400285611c5a00845d1821b043e0f2c0a580cf0782021a002c14b000200640418005023e033c06c814105b202ac01440058002001406c8c85001200ec054400d800200f2005c0010036158401b40078006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27015 : (runProg 6 (evenMask 217) (s27015,get4 s27015 0) p27015).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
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
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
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
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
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
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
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
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h21 h34 h50 h67 h74 h77 h83 h85 h89 h98 h115 h116 h117 h118 h125
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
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
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have u61 := (R u125 Z3105 125)
  have good : Claims4 f s27015 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4070,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u116 Z1028 116),Z5057,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z2016,(R Z7121 u89 89),Z2016,Z2016⟩,(R Z3047 u115 115)⟩,⟨⟨(R u1 Z212 1),Z4244,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R (R Z1333 u10 10) u18 18) u58 58),(R Z6238 u18 18),(R (R (R Z1333 u10 10) u18 18) u58 58),(R (R (R Z1333 u10 10) u18 18) u58 58)⟩,⟨Z2219,(R (R (R Z7408 u18 18) u58 58) u77 77),Z2219,Z2219⟩,Z3326⟩,⟨⟨Z386,Z4480,Z386,Z386⟩,⟨(R u96 Z1547 96),(R Z6702 u58 58),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2378 112),(R Z7603 u83 83),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3559⟩,⟨⟨Z599,Z4670,Z599,Z599⟩,⟨(R u50 (R u34 Z1732 34) 50),(R Z6898 u58 58),(R u50 (R u34 Z1732 34) 50),(R u50 (R u34 Z1732 34) 50)⟩,(R u118 Z2775 118),Z3830⟩⟩,⟨⟨⟨Z35,Z4126,Z35,Z35⟩,⟨(R u118 Z1137 118),Z5214,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u48 Z2038 48),(R Z7170 u58 58),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u125 Z3135 125)⟩,⟨⟨Z281,Z4294,Z281,Z281⟩,⟨Z1396,(R Z6322 u77 77),Z1396,Z1396⟩,⟨Z2240,(R (R Z7458 u58 58) u77 77),Z2240,Z2240⟩,Z3392⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4534,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u32 Z1579 32),(R Z6764 u77 77),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2411 48),(R (R Z7709 u58 58) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3642⟩,⟨⟨Z644,Z4722,Z644,Z644⟩,⟨(R u116 Z1850 116),(R Z6962 u83 83),(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z2822,Z3873⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4166,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1195 u83 83) u85 85),(R Z5986 u89 89),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u112 Z2076 112),(R Z7318 u18 18),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u125 Z3191 125)⟩,⟨⟨Z309,Z4366,Z309,Z309⟩,⟨(R u32 Z1432 32),(R Z6386 u18 18),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2275 112),(R (R (R Z7498 u18 18) u58 58) u83 83),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3447⟩,⟨⟨(R u74 Z511 74),Z4578,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u32 Z1634 32),(R Z6798 u18 18),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2465 48),(R Z7800 u58 58),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3672⟩,⟨⟨Z768,Z4773,Z768,Z768⟩,⟨Z1919,(R Z7057 u89 89),Z1919,Z1919⟩,(R u116 Z2873 116),Z3978⟩⟩,⟨⟨⟨Z186,Z4210,Z186,Z186⟩,⟨(R u96 Z1235 96),Z6105,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u74 Z2178 74),(R Z7367 u58 58),(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3255⟩,⟨⟨(R Z347 u67 67),Z4410,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u21 Z1480 21),(R Z6517 u89 89),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u125 Z2333 125),(R Z7544 u18 18),(R u125 Z2333 125),(R u125 Z2333 125)⟩,Z3503⟩,⟨⟨Z545,Z4626,Z545,Z545⟩,⟨(R u96 Z1655 96),Z6848,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u112 Z2484 112),Z3735⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4922,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1977,(R (R Z7084 u18 18) u89 89),Z1977,Z1977⟩,(R Z2997 u114 114),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4082,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u116 Z1034 116),Z5064,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z2021,Z7138,Z2021,Z2021⟩,(R Z3075 u58 58)⟩,⟨⟨(R u65 Z233 65),Z4258,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1351,Z6261,Z1351,Z1351⟩,⟨Z2226,(R (R Z7415 u77 77) u83 83),Z2226,Z2226⟩,Z3335⟩,⟨⟨Z398,Z4490,Z398,Z398⟩,⟨(R u96 Z1557 96),(R Z6717 u18 18),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2389 112),(R (R Z7615 u58 58) u83 83),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3566⟩,⟨⟨(R u74 Z606 74),Z4682,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1772,Z6924,Z1772,Z1772⟩,(R u118 (R (R Z2782 u114 114) u117 117) 118),Z3854⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4138,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u118 Z1141 118),Z5271,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u48 Z2047 48),(R Z7299 u77 77),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u125 (R Z3152 u117 117) 125)⟩,⟨⟨Z287,Z4310,Z287,Z287⟩,⟨(R Z1409 u89 89),(R (R Z6340 u58 58) u77 77),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2247 48),(R (R Z7465 u58 58) u77 77),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3424⟩,⟨⟨(R u74 Z488 74),Z4542,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u96 Z1599 96),Z6770,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2431 112),(R Z7716 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3649⟩,⟨⟨(R Z697 u10 10),Z4734,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u116 Z1863 116),(R Z6983 u89 89),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R (R Z2835 u115 115) u117 117),Z3877⟩⟩,⟨⟨⟨Z141,Z4174,Z141,Z141⟩,⟨Z1201,Z6037,Z1201,Z1201⟩,⟨(R (R Z2107 u33 33) u57 57),(R Z7325 u83 83),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,(R u118 Z3202 118)⟩,⟨⟨Z322,Z4378,Z322,Z322⟩,⟨(R u96 Z1446 96),(R Z6413 u83 83),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2285 112),(R (R Z7515 u18 18) u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3455⟩,⟨⟨Z522,Z4588,Z522,Z522⟩,⟨(R u96 Z1643 96),(R (R Z6807 u83 83) u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2472 112),(R Z7815 u58 58),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3684⟩,⟨⟨(R Z772 u77 77),Z4782,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1924,Z7064,Z1924,Z1924⟩,(R u113 Z2921 113),Z3990⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4218,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1242 96),(R Z6114 u18 18),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2197,Z7379,Z2197,Z2197⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z352 u67 67),Z4430,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1519,Z6569,Z1519,Z1519⟩,⟨Z2348,(R (R Z7561 u18 18) u58 58),Z2348,Z2348⟩,Z3510⟩,⟨⟨(R Z559 u67 67),Z4634,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6861,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2519 113),Z3760⟩,⟨⟨Z930,Z4927,Z930,Z930⟩,⟨Z1993,(R Z7091 u18 18),Z1993,Z1993⟩,Z3006,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4098,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1056 21),Z5068,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z2025,Z7145,Z2025,Z2025⟩,(R u116 Z3086 116)⟩,⟨⟨Z262,Z4274,Z262,Z262⟩,⟨Z1360,(R (R Z6293 u18 18) u77 77),Z1360,Z1360⟩,⟨Z2231,(R (R Z7435 u77 77) u89 89),Z2231,Z2231⟩,Z3372⟩,⟨⟨Z405,Z4502,Z405,Z405⟩,⟨(R u96 Z1561 96),Z6729,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2402 48),(R (R Z7630 u58 58) u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3614⟩,⟨⟨Z630,Z4692,Z630,Z630⟩,⟨Z1796,(R (R Z6943 u58 58) u77 77),Z1796,Z1796⟩,Z2787,Z3858⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4150,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1151 21),Z5658,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u112 Z2061 112),(R Z7305 u77 77),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u125 (R Z3157 u117 117) 125)⟩,⟨⟨Z294,Z4334,Z294,Z294⟩,⟨(R u32 Z1414 32),(R (R Z6357 u18 18) u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2254 48),(R (R Z7483 u58 58) u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3432⟩,⟨⟨(R u74 Z498 74),Z4554,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1603 96),(R (R Z6779 u18 18) u77 77),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2435 112),(R Z7773 u58 58),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3658⟩,⟨⟨(R Z721 u77 77),Z4742,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1873,Z7001,Z1873,Z1873⟩,(R (R Z2861 u52 52) u54 54),Z3881⟩⟩,⟨⟨⟨Z161,Z4184,Z161,Z161⟩,⟨(R u32 Z1212 32),(R Z6046 u18 18),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2121,(R Z7344 u89 89),Z2121,Z2121⟩,Z3236⟩,⟨⟨Z329,Z4388,Z329,Z329⟩,⟨(R u96 Z1456 96),(R Z6433 u83 83),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2300,(R Z7531 u18 18),Z2300,Z2300⟩,Z3462⟩,⟨⟨Z529,Z4602,Z529,Z529⟩,⟨(R u96 Z1647 96),(R Z6814 u83 83),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2476 112),(R Z7849 u58 58),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3704⟩,⟨⟨Z777,Z4907,Z777,Z777⟩,⟨(R u118 Z1953 118),(R (R Z7069 u77 77) u83 83),(R u118 Z1953 118),(R u118 Z1953 118)⟩,(R u113 Z2933 113),Z4006⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4226,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1255,(R Z6126 u89 89),Z1255,Z1255⟩,⟨Z2204,Z7393,Z2204,Z2204⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z375,Z4450,Z375,Z375⟩,⟨(R u32 Z1523 32),(R Z6590 u58 58),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2359 48),(R (R Z7580 u83 83) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3519⟩,⟨⟨(R Z564 u67 67),Z4646,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u50 (R u34 Z1724 34) 50),Z6879,(R u50 (R u34 Z1724 34) 50),(R u50 (R u34 Z1724 34) 50)⟩,(R u116 Z2672 116),Z3764⟩,⟨⟨Z941,Z4932,Z941,Z941⟩,⟨Z2002,(R Z7098 u83 83),Z2002,Z2002⟩,(R (R Z3023 u51 51) u57 57),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4114,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z5127,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z2029,(R Z7155 u58 58),Z2029,Z2029⟩,(R u116 Z3098 116)⟩,⟨⟨Z270,Z4282,Z270,Z270⟩,⟨Z1375,(R Z6314 u77 77),Z1375,Z1375⟩,⟨Z2236,(R (R (R Z7441 u58 58) u77 77) u89 89),Z2236,Z2236⟩,Z3384⟩,⟨⟨(R u1 Z421 1),Z4514,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u32 Z1575 32),(R Z6737 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2407 48),(R (R Z7702 u58 58) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3618⟩,⟨⟨Z638,Z4710,Z638,Z638⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6951 u18 18),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z2807,Z3862⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4158,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1167,Z5954,Z1167,Z1167⟩,⟨(R u112 Z2070 112),(R Z7312 u18 18),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R (R Z3182 u54 54) u61 61)⟩,⟨⟨Z298,Z4348,Z298,Z298⟩,⟨(R u32 Z1424 32),(R Z6368 u18 18),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2261 48),(R (R Z7492 u18 18) u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3437⟩,⟨⟨(R u74 Z507 74),Z4566,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u96 Z1607 96),(R (R Z6790 u58 58) u77 77),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2458 48),Z7780,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3665⟩,⟨⟨Z747,Z4762,Z747,Z747⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z7013 u58 58),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,(R u118 (R u116 Z2867 116) 118),Z3885⟩⟩,⟨⟨⟨Z179,Z4196,Z179,Z179⟩,⟨(R u32 Z1219 32),Z6066,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2136,(R (R Z7350 u58 58) u89 89),Z2136,Z2136⟩,(R u125 Z3251 125)⟩,⟨⟨Z336,Z4398,Z336,Z336⟩,⟨Z1466,(R Z6497 u89 89),Z1466,Z1466⟩,⟨(R Z2316 u61 61),(R Z7537 u18 18),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3467⟩,⟨⟨Z537,Z4616,Z537,Z537⟩,⟨(R u96 Z1651 96),(R Z6832 u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u112 Z2480 112),Z3716⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4913,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u118 Z1960 118),(R Z7075 u77 77),(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z2988,Z4018⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4234,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R Z1279 u17 17) u57 57),Z6142,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨Z2211,(R (R Z7402 u18 18) u77 77),Z2211,Z2211⟩,Z3321⟩,⟨⟨Z380,Z4470,Z380,Z380⟩,⟨(R u32 Z1533 32),(R Z6617 u58 58),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2363 48),(R (R Z7586 u83 83) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3525⟩,⟨⟨Z590,Z4658,Z590,Z590⟩,⟨(R u50 (R u34 Z1728 34) 50),(R Z6888 u83 83),(R u50 (R u34 Z1728 34) 50),(R u50 (R u34 Z1728 34) 50)⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z3825⟩,⟨⟨Z989,Z4971,Z989,Z989⟩,⟨Z2010,(R (R Z7104 u58 58) u83 83),Z2010,Z2010⟩,Z3032,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4074,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1029,Z5058,Z1029,Z1029⟩,⟨Z2018,(R Z7124 u89 89),Z2018,Z2018⟩,(R Z3049 u115 115)⟩,⟨⟨(R u21 (R u1 Z213 1) 21),Z4246,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u74 Z1347 74),(R Z6241 u83 83),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2223,(R (R Z7409 u18 18) u77 77),Z2223,Z2223⟩,Z3327⟩,⟨⟨Z389,Z4482,Z389,Z389⟩,⟨(R u96 Z1548 96),Z6713,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2385 112),(R Z7605 u83 83),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3560⟩,⟨⟨Z600,Z4674,Z600,Z600⟩,⟨(R u34 (R Z1734 u33 33) 34),Z6899,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,(R u118 Z2776 118),Z3831⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4130,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1138,Z5215,Z1138,Z1138⟩,⟨(R u48 Z2039 48),(R (R Z7293 u18 18) u77 77),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u125 Z3141 125)⟩,⟨⟨Z282,Z4298,Z282,Z282⟩,⟨Z1405,(R Z6324 u77 77),Z1405,Z1405⟩,⟨Z2241,(R Z7459 u77 77),Z2241,Z2241⟩,Z3394⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4536,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u32 Z1580 32),(R Z6765 u18 18),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2428 112),(R Z7710 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3644⟩,⟨⟨Z671,Z4726,Z671,Z671⟩,⟨Z1851,(R Z6964 u83 83),Z1851,Z1851⟩,Z2823,Z3874⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4168,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1196 u83 83) u85 85),Z6002,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2079,(R (R Z7321 u83 83) u89 89),Z2079,Z2079⟩,(R u125 (R u118 Z3192 118) 125)⟩,⟨⟨Z310,Z4370,Z310,Z310⟩,⟨(R u96 Z1440 96),(R Z6388 u18 18),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2279 112),(R (R Z7499 u18 18) u83 83),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3449⟩,⟨⟨Z512,Z4582,Z512,Z512⟩,⟨(R u32 Z1637 32),(R Z6799 u18 18),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2467 48),Z7801,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3675⟩,⟨⟨Z769,Z4774,Z769,Z769⟩,⟨(R Z1920 u117 117),Z7059,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u118 (R u116 Z2878 116) 118),Z3982⟩⟩,⟨⟨⟨Z187,Z4212,Z187,Z187⟩,⟨(R u96 Z1236 96),(R Z6109 u77 77),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u74 Z2181 74),Z7368,(R u74 Z2181 74),(R u74 Z2181 74)⟩,Z3262⟩,⟨⟨(R Z348 u67 67),Z4414,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u21 Z1483 21),(R (R Z6522 u58 58) u89 89),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u125 Z2335 125),(R Z7548 u18 18),(R u125 Z2335 125),(R u125 Z2335 125)⟩,Z3505⟩,⟨⟨Z548,Z4628,Z548,Z548⟩,⟨(R u96 Z1656 96),Z6854,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u112 Z2485 112),Z3756⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4923,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1987,(R Z7086 u18 18),Z1987,Z1987⟩,(R Z2998 u114 114),Z4030⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4086,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u116 Z1035 116),Z5065,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z2022,Z7141,Z2022,Z2022⟩,(R Z3077 u52 52)⟩,⟨⟨Z247,Z4262,Z247,Z247⟩,⟨(R u74 Z1352 74),Z6265,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2227,(R (R Z7416 u77 77) u83 83),Z2227,Z2227⟩,Z3337⟩,⟨⟨Z401,Z4492,Z401,Z401⟩,⟨(R u96 Z1558 96),(R Z6718 u83 83),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2390 112),(R Z7616 u83 83),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3579⟩,⟨⟨Z616,Z4686,Z616,Z616⟩,⟨(R (R Z1788 u33 33) u51 51),(R (R Z6932 u18 18) u77 77),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,(R u118 (R (R Z2783 u114 114) u117 117) 118),Z3855⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4142,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1142 u85 85),Z5534,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2048 48),(R Z7300 u77 77),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u125 (R Z3153 u117 117) 125)⟩,⟨⟨Z288,Z4314,Z288,Z288⟩,⟨(R (R Z1410 u83 83) u89 89),(R Z6342 u77 77),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u48 Z2248 48),(R Z7466 u77 77),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3425⟩,⟨⟨(R u74 Z489 74),Z4546,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u96 Z1600 96),Z6771,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2432 112),(R (R Z7727 u58 58) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3651⟩,⟨⟨(R u74 Z714 74),Z4736,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u116 Z1864 116),(R Z6984 u89 89),(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R (R Z2836 u115 115) u117 117),Z3878⟩⟩,⟨⟨⟨Z158,Z4176,Z158,Z158⟩,⟨(R u32 Z1206 32),Z6038,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2108 u33 33) u57 57),(R Z7328 u83 83),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,Z3211⟩,⟨⟨Z323,Z4382,Z323,Z323⟩,⟨(R u96 Z1450 96),(R Z6414 u83 83),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2286 112),(R (R Z7518 u18 18) u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3456⟩,⟨⟨Z524,Z4590,Z524,Z524⟩,⟨(R u96 Z1644 96),(R Z6809 u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2473 112),(R Z7827 u58 58),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3699⟩,⟨⟨(R Z773 u77 77),Z4904,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u34 Z1931 34),(R Z7065 u58 58),(R u34 Z1931 34),(R u34 Z1931 34)⟩,(R u125 (R u113 Z2924 113) 125),Z3994⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4220,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1244 96),(R Z6115 u18 18),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2198,(R Z7380 u58 58),Z2198,Z2198⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z353,Z4438,Z353,Z353⟩,⟨(R u32 Z1520 32),Z6572,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2349 48),(R Z7562 u18 18),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3512⟩,⟨⟨(R Z560 u67 67),Z4638,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6866 u58 58),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2520 113),Z3761⟩,⟨⟨(R Z932 u114 114),Z4928,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨Z1996,(R (R Z7092 u18 18) u58 58),Z1996,Z1996⟩,Z3009,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4102,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5069,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z2026,Z7148,Z2026,Z2026⟩,(R u116 Z3087 116)⟩,⟨⟨Z263,Z4276,Z263,Z263⟩,⟨Z1362,(R (R Z6298 u77 77) u83 83),Z1362,Z1362⟩,⟨Z2233,(R (R Z7436 u77 77) u89 89),Z2233,Z2233⟩,Z3373⟩,⟨⟨Z406,Z4506,Z406,Z406⟩,⟨Z1572,Z6732,Z1572,Z1572⟩,⟨(R u48 Z2403 48),(R Z7697 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3615⟩,⟨⟨Z632,Z4694,Z632,Z632⟩,⟨(R Z1812 u115 115),(R (R Z6946 u18 18) u83 83),(R Z1812 u115 115),(R Z1812 u115 115)⟩,Z2795,Z3859⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4152,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u21 Z1160 21),Z5663,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u112 Z2064 112),(R (R Z7307 u18 18) u83 83),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R (R (R Z3179 u54 54) u58 58) u61 61)⟩,⟨⟨Z295,Z4338,Z295,Z295⟩,⟨(R u32 Z1418 32),(R (R Z6358 u18 18) u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2255 48),(R Z7484 u77 77),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3433⟩,⟨⟨(R u74 Z501 74),Z4558,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1604 96),(R (R Z6780 u77 77) u83 83),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2436 112),Z7774,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3660⟩,⟨⟨Z724,Z4743,Z724,Z724⟩,⟨Z1880,(R Z7006 u58 58),Z1880,Z1880⟩,(R (R Z2862 u52 52) u54 54),Z3882⟩⟩,⟨⟨⟨Z164,Z4186,Z164,Z164⟩,⟨(R u32 Z1215 32),(R Z6048 u18 18),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2133,(R Z7345 u89 89),Z2133,Z2133⟩,(R u125 Z3248 125)⟩,⟨⟨Z330,Z4390,Z330,Z330⟩,⟨(R u96 Z1457 96),(R Z6436 u83 83),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2302,(R Z7532 u18 18),Z2302,Z2302⟩,Z3463⟩,⟨⟨Z531,Z4606,Z531,Z531⟩,⟨(R u96 Z1648 96),(R (R Z6815 u58 58) u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 Z2477 112),Z3706⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4910,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1954,(R (R Z7071 u77 77) u89 89),Z1954,Z1954⟩,(R u125 (R u113 Z2936 113) 125),Z4008⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4228,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1275 u17 17),Z6133,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨Z2205,(R Z7395 u58 58),Z2205,Z2205⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z377,Z4454,Z377,Z377⟩,⟨(R u32 Z1530 32),Z6594,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2360 48),(R (R Z7581 u83 83) u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3521⟩,⟨⟨Z565,Z4650,Z565,Z565⟩,⟨(R u34 Z1725 34),(R Z6881 u58 58),(R u34 Z1725 34),(R u34 Z1725 34)⟩,(R u116 Z2673 116),Z3820⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z4935,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z2006,(R Z7099 u83 83),Z2006,Z2006⟩,(R (R Z3025 u51 51) u57 57),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4118,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,Z5151,Z1095,Z1095⟩,⟨Z2030,Z7156,Z2030,Z2030⟩,Z3101⟩,⟨⟨Z275,Z4284,Z275,Z275⟩,⟨Z1376,(R Z6315 u77 77),Z1376,Z1376⟩,⟨Z2237,(R (R Z7442 u77 77) u89 89),Z2237,Z2237⟩,Z3385⟩,⟨⟨(R u1 Z423 1),Z4518,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u32 Z1576 32),Z6739,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2408 48),(R Z7703 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3619⟩,⟨⟨Z639,Z4714,Z639,Z639⟩,⟨Z1818,(R Z6952 u18 18),Z1818,Z1818⟩,(R (R Z2810 u51 51) u53 53),Z3863⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4160,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1173,Z5958,Z1173,Z1173⟩,⟨(R u112 Z2071 112),(R Z7313 u18 18),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R (R Z3184 u54 54) u58 58)⟩,⟨⟨Z299,Z4350,Z299,Z299⟩,⟨(R u32 Z1425 32),(R Z6369 u18 18),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2269 112),(R (R Z7493 u18 18) u83 83),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3439⟩,⟨⟨(R u74 Z508 74),Z4568,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u96 Z1608 96),(R (R Z6793 u18 18) u83 83),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2460 48),(R Z7791 u58 58),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3666⟩,⟨⟨Z748,Z4769,Z748,Z748⟩,⟨Z1899,(R Z7034 u58 58),Z1899,Z1899⟩,(R u118 Z2869 118),Z3886⟩⟩,⟨⟨⟨Z180,Z4198,Z180,Z180⟩,⟨(R u32 Z1221 32),Z6073,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2159 u10 10) u58 58),(R Z7351 u89 89),(R (R Z2159 u10 10) u58 58),(R (R Z2159 u10 10) u58 58)⟩,(R u125 Z3252 125)⟩,⟨⟨Z340,Z4400,Z340,Z340⟩,⟨(R u21 Z1471 21),(R Z6498 u89 89),(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R Z2319 u61 61),(R Z7539 u18 18),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3498⟩,⟨⟨Z538,Z4618,Z538,Z538⟩,⟨(R u96 Z1652 96),(R Z6835 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2481 112),Z3718⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4915,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u118 Z1966 118),(R Z7078 u77 77),(R u118 Z1966 118),(R u118 Z1966 118)⟩,(R Z2993 u114 114),Z4020⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4236,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R (R Z1280 u17 17) u57 57),Z6153,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨Z2212,(R (R Z7403 u18 18) u77 77),Z2212,Z2212⟩,Z3322⟩,⟨⟨Z382,Z4474,Z382,Z382⟩,⟨(R u32 Z1534 32),(R Z6618 u58 58),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2364 48),(R Z7597 u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3536⟩,⟨⟨(R Z591 u10 10),Z4662,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u50 (R u34 Z1729 34) 50),(R Z6890 u89 89),(R u50 (R u34 Z1729 34) 50),(R u50 (R u34 Z1729 34) 50)⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z3826⟩,⟨⟨(R Z1014 u52 52),Z4992,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z2013,(R Z7105 u83 83),Z2013,Z2013⟩,Z3035,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4078,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 Z1030 116),Z5059,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2019,(R (R Z7125 u58 58) u89 89),Z2019,Z2019⟩,(R Z3051 u115 115)⟩,⟨⟨(R u65 Z221 65),Z4248,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1348,Z6257,Z1348,Z1348⟩,⟨Z2224,(R (R (R Z7412 u77 77) u83 83) u89 89),Z2224,Z2224⟩,Z3328⟩,⟨⟨Z391,Z4484,Z391,Z391⟩,⟨(R u96 Z1549 96),Z6715,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2386 112),(R (R Z7609 u58 58) u83 83),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3561⟩,⟨⟨Z601,Z4678,Z601,Z601⟩,⟨Z1765,(R Z6918 u18 18),Z1765,Z1765⟩,(R u118 Z2780 118),Z3832⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4134,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u118 Z1139 118),Z5247,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u48 Z2041 48),(R (R Z7294 u77 77) u83 83),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u125 Z3143 125)⟩,⟨⟨Z283,Z4302,Z283,Z283⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z6334 u77 77),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2242,(R Z7461 u77 77),Z2242,Z2242⟩,Z3395⟩,⟨⟨(R u65 Z447 65),Z4538,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1581 32),(R Z6766 u83 83),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2429 112),(R Z7714 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3645⟩,⟨⟨(R Z694 u10 10),Z4730,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u116 Z1852 116),(R (R Z6968 u58 58) u83 83),(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z2833,Z3875⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4170,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1197 u83 83) u85 85),Z6022,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2083,(R Z7323 u83 83),Z2083,Z2083⟩,(R u125 (R u118 Z3193 118) 125)⟩,⟨⟨Z320,Z4374,Z320,Z320⟩,⟨(R u96 Z1444 96),(R (R Z6390 u18 18) u58 58),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2280 112),(R (R Z7513 u18 18) u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3451⟩,⟨⟨Z518,Z4584,Z518,Z518⟩,⟨(R u32 Z1639 32),(R Z6802 u18 18),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2469 48),(R Z7812 u58 58),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3680⟩,⟨⟨Z770,Z4775,Z770,Z770⟩,⟨(R Z1922 u117 117),Z7060,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u118 (R u116 Z2879 116) 118),Z3984⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4214,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1238 96),(R Z6110 u77 77),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2183 u98 98),(R Z7374 u58 58),(R Z2183 u98 98),(R Z2183 u98 98)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z349 u67 67),Z4418,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R Z1489 u61 61),(R (R Z6524 u58 58) u89 89),(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u125 Z2338 125),(R (R Z7549 u18 18) u58 58),(R u125 Z2338 125),(R u125 Z2338 125)⟩,Z3506⟩,⟨⟨Z550,Z4630,Z550,Z550⟩,⟨(R u96 Z1657 96),Z6856,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u112 Z2487 112),Z3758⟩,⟨⟨Z920,Z4924,Z920,Z920⟩,⟨Z1989,(R Z7087 u18 18),Z1989,Z1989⟩,Z2999,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4090,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1036 u83 83),Z5066,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z2023,(R Z7142 u58 58),Z2023,Z2023⟩,(R (R Z3078 u52 52) u58 58)⟩,⟨⟨Z250,Z4266,Z250,Z250⟩,⟨(R u74 Z1353 74),Z6266,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2228,(R (R (R Z7420 u58 58) u77 77) u83 83),Z2228,Z2228⟩,Z3339⟩,⟨⟨Z403,Z4494,Z403,Z403⟩,⟨(R u96 Z1559 96),Z6722,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2399,(R (R Z7627 u58 58) u83 83),Z2399,Z2399⟩,Z3591⟩,⟨⟨Z621,Z4688,Z621,Z621⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z6937 u77 77),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,(R u118 (R (R Z2785 u114 114) u117 117) 118),Z3856⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4144,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1148,Z5538,Z1148,Z1148⟩,⟨(R u48 Z2050 48),(R Z7303 u77 77),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u125 (R Z3155 u117 117) 125)⟩,⟨⟨Z289,Z4322,Z289,Z289⟩,⟨(R (R Z1412 u83 83) u89 89),(R (R Z6350 u18 18) u83 83),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u48 Z2249 48),(R (R Z7471 u58 58) u77 77),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3427⟩,⟨⟨(R u74 Z491 74),Z4548,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u96 Z1601 96),Z6775,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2433 112),(R Z7728 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3654⟩,⟨⟨(R u74 Z715 74),Z4737,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R Z1866 u98 98),(R Z6985 u89 89),(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R (R Z2839 u115 115) u117 117),Z3879⟩⟩,⟨⟨⟨Z159,Z4178,Z159,Z159⟩,⟨(R u32 Z1209 32),(R Z6041 u77 77),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2109 u33 33) u57 57),(R (R Z7329 u58 58) u83 83),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,(R Z3234 u61 61)⟩,⟨⟨Z326,Z4384,Z326,Z326⟩,⟨(R u96 Z1451 96),(R Z6417 u83 83),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2287 112),(R (R (R Z7519 u18 18) u58 58) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3458⟩,⟨⟨Z525,Z4598,Z525,Z525⟩,⟨(R u96 Z1645 96),(R Z6810 u83 83),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2474 112),Z7828,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3701⟩,⟨⟨(R Z774 u77 77),Z4905,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1933,Z7066,Z1933,Z1933⟩,(R u113 Z2927 113),Z3998⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4222,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1245 96),(R Z6120 u83 83),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2199,Z7381,Z2199,Z2199⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z354,Z4442,Z354,Z354⟩,⟨(R u32 Z1521 32),Z6574,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2350 48),(R (R Z7564 u18 18) u58 58),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3514⟩,⟨⟨(R Z562 u67 67),Z4642,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6867,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),Z3762⟩,⟨⟨(R Z933 u114 114),Z4929,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨Z1999,(R Z7093 u18 18),Z1999,Z1999⟩,Z3018,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4106,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z5070,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z2027,(R Z7149 u58 58),Z2027,Z2027⟩,(R u116 Z3092 116)⟩,⟨⟨Z267,Z4278,Z267,Z267⟩,⟨Z1371,(R (R Z6306 u77 77) u89 89),Z1371,Z1371⟩,⟨Z2234,(R (R Z7437 u77 77) u89 89),Z2234,Z2234⟩,Z3375⟩,⟨⟨(R u1 Z417 1),Z4508,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u32 Z1573 32),(R Z6734 u18 18),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2405 48),(R Z7698 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3616⟩,⟨⟨Z633,Z4698,Z633,Z633⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z6948 u18 18) u89 89),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,Z2796,Z3860⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4154,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1161 21),Z5666,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u112 Z2065 112),(R (R Z7309 u18 18) u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R (R Z3180 u54 54) u58 58) u61 61)⟩,⟨⟨Z296,Z4340,Z296,Z296⟩,⟨(R u32 Z1419 32),(R (R Z6359 u18 18) u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2259 48),(R (R Z7486 u58 58) u77 77),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3434⟩,⟨⟨(R u74 Z504 74),Z4562,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1605 96),(R Z6785 u77 77),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2437 112),Z7778,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3661⟩,⟨⟨Z735,Z4745,Z735,Z735⟩,⟨(R (R Z1894 u33 33) u53 53),Z7007,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,(R Z2865 u52 52),Z3883⟩⟩,⟨⟨⟨Z165,Z4190,Z165,Z165⟩,⟨(R u32 Z1216 32),(R Z6058 u89 89),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2134,(R Z7346 u89 89),Z2134,Z2134⟩,(R u125 Z3249 125)⟩,⟨⟨Z334,Z4392,Z334,Z334⟩,⟨(R u96 Z1458 96),(R (R Z6438 u58 58) u83 83),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2304,(R Z7535 u18 18),Z2304,Z2304⟩,Z3464⟩,⟨⟨Z533,Z4610,Z533,Z533⟩,⟨(R u96 Z1649 96),(R Z6816 u83 83),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2478 112),Z3708⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4911,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u118 Z1958 118),(R Z7073 u77 77),(R u118 Z1958 118),(R u118 Z1958 118)⟩,Z2984,Z4010⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4230,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R (R Z1276 u17 17) u57 57),Z6137,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨Z2208,(R (R (R Z7398 u18 18) u77 77) u83 83),Z2208,Z2208⟩,Z3319⟩,⟨⟨Z378,Z4458,Z378,Z378⟩,⟨(R u32 Z1531 32),Z6613,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2361 48),(R (R Z7584 u83 83) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3522⟩,⟨⟨(R Z587 u10 10),Z4652,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u50 (R u34 Z1726 34) 50),Z6885,(R u50 (R u34 Z1726 34) 50),(R u50 (R u34 Z1726 34) 50)⟩,(R u116 Z2674 116),Z3821⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z4957,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z2007,(R Z7100 u83 83),Z2007,Z2007⟩,Z3028,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4122,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1133,Z5212,Z1133,Z1133⟩,⟨(R u48 Z2032 48),(R Z7167 u58 58),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u125 Z3132 125)⟩,⟨⟨Z276,Z4286,Z276,Z276⟩,⟨Z1380,(R Z6317 u77 77),Z1380,Z1380⟩,⟨Z2238,(R Z7453 u77 77),Z2238,Z2238⟩,Z3386⟩,⟨⟨(R u1 Z424 1),Z4522,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u32 Z1577 32),Z6740,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2409 48),(R Z7705 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3620⟩,⟨⟨Z640,Z4716,Z640,Z640⟩,⟨(R u34 Z1822 34),(R Z6955 u18 18),(R u34 Z1822 34),(R u34 Z1822 34)⟩,(R (R Z2813 u51 51) u53 53),Z3866⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4162,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1184,(R Z5974 u18 18),Z1184,Z1184⟩,⟨(R u112 Z2073 112),(R Z7316 u18 18),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u125 (R u118 Z3189 118) 125)⟩,⟨⟨Z300,Z4354,Z300,Z300⟩,⟨(R u32 Z1426 32),(R Z6370 u18 18),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2273 112),(R (R Z7494 u18 18) u83 83),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3445⟩,⟨⟨(R u74 Z509 74),Z4570,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1624,(R (R Z6795 u18 18) u89 89),Z1624,Z1624⟩,⟨(R u48 Z2461 48),Z7792,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3668⟩,⟨⟨Z749,Z4770,Z749,Z749⟩,⟨Z1901,(R Z7053 u77 77),Z1901,Z1901⟩,(R u118 Z2870 118),Z3974⟩⟩,⟨⟨⟨Z184,Z4202,Z184,Z184⟩,⟨(R u96 Z1229 96),Z6074,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u74 Z2166 74),Z7362,(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R u125 Z3253 125)⟩,⟨⟨Z341,Z4402,Z341,Z341⟩,⟨(R u21 Z1474 21),(R Z6501 u89 89),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u125 Z2327 125),(R Z7542 u18 18),(R u125 Z2327 125),(R u125 Z2327 125)⟩,Z3500⟩,⟨⟨Z541,Z4622,Z541,Z541⟩,⟨(R u96 Z1653 96),(R (R Z6836 u58 58) u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u112 Z2482 112),Z3719⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4916,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u118 Z1970 118),(R (R Z7079 u58 58) u77 77),(R u118 Z1970 118),(R u118 Z1970 118)⟩,(R Z2994 u114 114),Z4022⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4238,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1307,Z6156,Z1307,Z1307⟩,⟨Z2214,(R (R Z7404 u18 18) u77 77),Z2214,Z2214⟩,Z3323⟩,⟨⟨Z383,Z4476,Z383,Z383⟩,⟨(R u32 Z1535 32),(R Z6690 u58 58),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2375 112),(R Z7598 u83 83),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3555⟩,⟨⟨(R u74 Z593 74),Z4666,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u34 Z1730 34),Z6892,(R u34 Z1730 34),(R u34 Z1730 34)⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z3828⟩,⟨⟨(R (R Z1015 u18 18) u52 52),Z5015,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨Z2014,(R Z7119 u89 89),Z2014,Z2014⟩,Z3044,Z4066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4080,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u116 Z1031 116),Z5063,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2020,(R Z7126 u89 89),Z2020,Z2020⟩,Z3052⟩,⟨⟨(R u65 Z227 65),Z4250,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u74 Z1350 74),Z6259,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2225,(R (R Z7414 u77 77) u83 83),Z2225,Z2225⟩,Z3333⟩,⟨⟨Z392,Z4486,Z392,Z392⟩,⟨(R u96 Z1556 96),(R Z6716 u77 77),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2387 112),(R Z7610 u83 83),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3564⟩,⟨⟨(R u74 Z605 74),Z4680,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1770,(R Z6919 u83 83),Z1770,Z1770⟩,(R u118 (R (R Z2781 u114 114) u117 117) 118),Z3852⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4136,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u118 Z1140 118),Z5248,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u48 Z2044 48),(R (R Z7296 u77 77) u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u125 Z3147 125)⟩,⟨⟨Z286,Z4306,Z286,Z286⟩,⟨(R (R Z1408 u83 83) u89 89),(R (R Z6338 u58 58) u77 77),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u48 Z2243 48),(R Z7464 u77 77),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3397⟩,⟨⟨(R u74 Z486 74),Z4540,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u32 Z1582 32),(R Z6768 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2430 112),(R (R Z7715 u58 58) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3647⟩,⟨⟨Z695,Z4733,Z695,Z695⟩,⟨(R u116 Z1854 116),(R Z6969 u83 83),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R (R Z2834 u115 115) u117 117),Z3876⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4172,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1200 u83 83) u85 85),Z6030,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2084,(R Z7324 u83 83),Z2084,Z2084⟩,(R u118 Z3201 118)⟩,⟨⟨Z321,Z4376,Z321,Z321⟩,⟨(R u96 Z1445 96),(R Z6394 u18 18),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2281 112),(R (R Z7514 u18 18) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3452⟩,⟨⟨Z519,Z4586,Z519,Z519⟩,⟨(R u32 Z1642 32),(R (R Z6803 u18 18) u58 58),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2471 48),Z7813,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3683⟩,⟨⟨(R Z771 u77 77),Z4777,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R Z1923 u117 117),Z7061,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u118 Z2882 118),Z3986⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4216,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1241 96),(R Z6113 u18 18),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2189,Z7375,Z2189,Z2189⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z351 u67 67),Z4422,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R Z6525 u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R Z2343 u77 77),(R Z7550 u18 18),(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3508⟩,⟨⟨Z557,Z4632,Z557,Z557⟩,⟨(R u96 Z1658 96),(R Z6860 u58 58),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u113 Z2518 113),Z3759⟩,⟨⟨Z921,Z4926,Z921,Z921⟩,⟨Z1990,(R Z7088 u18 18),Z1990,Z1990⟩,Z3005,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4094,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1044 21),Z5067,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2024,Z7143,Z2024,Z2024⟩,(R u116 Z3080 116)⟩,⟨⟨Z261,Z4270,Z261,Z261⟩,⟨(R Z1355 u89 89),(R Z6282 u58 58),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2229,(R (R Z7421 u77 77) u83 83),Z2229,Z2229⟩,Z3351⟩,⟨⟨Z404,Z4498,Z404,Z404⟩,⟨(R u96 Z1560 96),(R Z6728 u58 58),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2401,(R Z7628 u83 83),Z2401,Z2401⟩,Z3613⟩,⟨⟨Z622,Z4690,Z622,Z622⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z6942 u77 77),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,(R u118 (R Z2786 u114 114) 118),Z3857⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4146,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u21 Z1149 21),Z5541,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u112 Z2058 112),(R (R Z7304 u58 58) u77 77),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u125 (R Z3156 u117 117) 125)⟩,⟨⟨Z293,Z4332,Z293,Z293⟩,⟨Z1413,(R (R Z6352 u18 18) u83 83),Z1413,Z1413⟩,⟨(R u48 Z2253 48),(R Z7472 u77 77),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3428⟩,⟨⟨(R u74 Z497 74),Z4550,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1602 96),Z6777,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2434 112),(R (R Z7730 u58 58) u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3656⟩,⟨⟨(R u74 Z716 74),Z4740,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1871,(R (R Z6989 u58 58) u89 89),Z1871,Z1871⟩,Z2840,Z3880⟩⟩,⟨⟨⟨Z160,Z4182,Z160,Z160⟩,⟨(R u32 Z1210 32),(R Z6042 u77 77),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2110,(R Z7330 u83 83),Z2110,Z2110⟩,(R Z3235 u61 61)⟩,⟨⟨Z328,Z4386,Z328,Z328⟩,⟨(R u96 Z1452 96),(R Z6422 u83 83),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2295,(R (R Z7520 u18 18) u89 89),Z2295,Z2295⟩,Z3460⟩,⟨⟨Z528,Z4600,Z528,Z528⟩,⟨(R u96 Z1646 96),(R Z6811 u83 83),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2475 112),(R Z7830 u58 58),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3703⟩,⟨⟨Z775,Z4906,Z775,Z775⟩,⟨(R Z1948 u54 54),(R (R Z7068 u18 18) u77 77),(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R u125 (R u113 Z2930 113) 125),Z4002⟩⟩,⟨⟨⟨Z194,Z4224,Z194,Z194⟩,⟨(R u96 Z1247 96),(R Z6125 u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2203,(R Z7392 u58 58),Z2203,Z2203⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z374,Z4446,Z374,Z374⟩,⟨(R u32 Z1522 32),Z6588,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2351 48),(R (R Z7579 u83 83) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3515⟩,⟨⟨(R Z563 u67 67),Z4644,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u34 Z1723 34),(R Z6878 u58 58),(R u34 Z1723 34),(R u34 Z1723 34)⟩,(R u116 Z2671 116),Z3763⟩,⟨⟨(R Z934 u114 114),Z4931,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨Z2001,(R (R Z7096 u83 83) u89 89),Z2001,Z2001⟩,(R (R Z3021 u51 51) u57 57),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4110,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z5072,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z2028,Z7150,Z2028,Z2028⟩,(R u116 Z3093 116)⟩,⟨⟨Z268,Z4280,Z268,Z268⟩,⟨Z1374,(R Z6313 u77 77),Z1374,Z1374⟩,⟨Z2235,(R (R Z7440 u77 77) u89 89),Z2235,Z2235⟩,Z3376⟩,⟨⟨(R u1 Z420 1),Z4510,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u32 Z1574 32),(R Z6735 u83 83),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2406 48),(R Z7701 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3617⟩,⟨⟨Z634,Z4702,Z634,Z634⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6950 u18 18),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,Z2797,Z3861⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4156,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1164 21),Z5777,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u112 Z2067 112),(R Z7311 u18 18),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z3181 u58 58) u61 61)⟩,⟨⟨Z297,Z4346,Z297,Z297⟩,⟨(R u32 Z1420 32),(R Z6366 u18 18),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2260 48),(R (R (R Z7490 u18 18) u83 83) u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3436⟩,⟨⟨(R u74 Z506 74),Z4564,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u96 Z1606 96),(R Z6786 u77 77),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2456 48),(R Z7779 u58 58),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3663⟩,⟨⟨Z746,Z4751,Z746,Z746⟩,⟨(R (R Z1896 u33 33) u53 53),Z7009,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,(R (R Z2866 u52 52) u54 54),Z3884⟩⟩,⟨⟨⟨Z178,Z4194,Z178,Z178⟩,⟨(R u32 Z1218 32),Z6065,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2135,(R Z7349 u89 89),Z2135,Z2135⟩,(R u125 Z3250 125)⟩,⟨⟨Z335,Z4394,Z335,Z335⟩,⟨Z1463,(R Z6442 u83 83),Z1463,Z1463⟩,⟨Z2313,(R (R Z7536 u18 18) u58 58),Z2313,Z2313⟩,Z3465⟩,⟨⟨Z535,Z4614,Z535,Z535⟩,⟨(R u96 Z1650 96),(R Z6830 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u112 Z2479 112),Z3710⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4912,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1959,(R Z7074 u77 77),Z1959,Z1959⟩,Z2985,Z4014⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4232,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1278 u17 17) u57 57),Z6140,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨Z2209,(R (R (R Z7400 u18 18) u77 77) u89 89),Z2209,Z2209⟩,Z3320⟩,⟨⟨Z379,Z4466,Z379,Z379⟩,⟨(R u32 Z1532 32),Z6616,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2362 48),(R (R (R Z7585 u58 58) u83 83) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3524⟩,⟨⟨(R Z588 u10 10),Z4654,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u34 Z1727 34),(R Z6887 u18 18),(R u34 Z1727 34),(R u34 Z1727 34)⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z3823⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z4960,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z2009,(R Z7103 u83 83),Z2009,Z2009⟩,Z3031,Z4058⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4124,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u118 Z1134 118),Z5213,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u48 Z2035 48),Z7168,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u125 Z3134 125)⟩,⟨⟨Z277,Z4290,Z277,Z277⟩,⟨Z1382,(R Z6318 u77 77),Z1382,Z1382⟩,⟨Z2239,(R Z7454 u77 77),Z2239,Z2239⟩,Z3388⟩,⟨⟨(R u1 Z426 1),Z4530,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 Z1578 32),(R Z6745 u58 58),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2410 48),(R Z7708 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3641⟩,⟨⟨Z643,Z4718,Z643,Z643⟩,⟨(R Z1843 u52 52),(R Z6957 u18 18),(R Z1843 u52 52),(R Z1843 u52 52)⟩,Z2821,Z3868⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4164,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1194,(R Z5978 u83 83),Z1194,Z1194⟩,⟨(R u112 Z2074 112),(R (R Z7317 u18 18) u58 58),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u125 Z3190 125)⟩,⟨⟨Z308,Z4358,Z308,Z308⟩,⟨(R u32 Z1430 32),(R Z6371 u18 18),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2274 112),(R (R Z7497 u18 18) u83 83),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3446⟩,⟨⟨(R u74 Z510 74),Z4574,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u32 Z1630 32),(R Z6797 u18 18),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2464 48),(R Z7794 u58 58),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3670⟩,⟨⟨Z767,Z4771,Z767,Z767⟩,⟨Z1906,(R Z7055 u83 83),Z1906,Z1906⟩,(R u116 Z2872 116),Z3976⟩⟩,⟨⟨⟨Z185,Z4206,Z185,Z185⟩,⟨(R u96 Z1232 96),Z6076,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u74 Z2172 74),Z7363,(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3254⟩,⟨⟨Z346,Z4406,Z346,Z346⟩,⟨(R u21 Z1477 21),(R Z6506 u89 89),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u125 Z2329 125),(R (R Z7543 u18 18) u58 58),(R u125 Z2329 125),(R u125 Z2329 125)⟩,Z3501⟩,⟨⟨Z544,Z4624,Z544,Z544⟩,⟨(R u96 Z1654 96),(R Z6837 u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u112 Z2483 112),Z3733⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4917,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1972 u98 98),(R (R Z7082 u18 18) u83 83),(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R Z2996 u114 114),Z4026⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4242,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R (R Z1330 u10 10) u58 58),(R Z6237 u18 18),(R (R Z1330 u10 10) u58 58),(R (R Z1330 u10 10) u58 58)⟩,⟨Z2218,(R (R Z7407 u18 18) u77 77),Z2218,Z2218⟩,Z3325⟩,⟨⟨Z385,Z4478,Z385,Z385⟩,⟨(R u96 Z1546 96),(R Z6692 u58 58),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2376 112),(R (R Z7602 u58 58) u83 83),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3557⟩,⟨⟨(R u74 Z595 74),Z4668,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u50 (R u34 Z1731 34) 50),Z6897,(R u50 (R u34 Z1731 34) 50),(R u50 (R u34 Z1731 34) 50)⟩,(R u118 Z2774 118),Z3829⟩,⟨⟨Z1027,Z5030,Z1027,Z1027⟩,⟨Z2015,(R Z7120 u89 89),Z2015,Z2015⟩,(R Z3046 u115 115),Z4068⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27015 ok27015)
