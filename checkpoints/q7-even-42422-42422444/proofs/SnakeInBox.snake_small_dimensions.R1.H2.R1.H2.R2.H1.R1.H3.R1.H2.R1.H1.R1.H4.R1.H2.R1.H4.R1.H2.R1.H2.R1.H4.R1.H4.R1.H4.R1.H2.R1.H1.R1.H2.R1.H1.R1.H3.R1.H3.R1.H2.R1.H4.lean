import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s13443 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 108859033698354) (lf 90119) (lf 90119)) (lf 104465954168998) (lf 13872528070710259286072) (lf 9372026969911710318676)) (node (lf 112710479093893) (lf 178125984563269) (lf 3326245) (lf 747686059164614682)) (node (lf 84628054252200188107210760) (lf 8191291231262545068174) (lf 8043492064049366286352) (lf 5534662808028219293704)) (node (lf 22542605918217) (lf 14832853197) (lf 9371783744745506291740) (lf 78073245368334))) (node (node (node (lf 1543626759) (lf 108859570896966) (lf 1543626759) (lf 1543626759)) (lf 16711622809) (lf 115457138711704186634616894) (lf 891801246032773128)) (node (lf 113809185431691) (lf 44535120437257) (lf 3178821) (lf 90170758955044)) (node (lf 10404369013426501148682) (lf 14698586259) (lf 7822131139562495524888) (lf 882780301943144456)) (node (lf 12483657866) (lf 1056849) (lf 6715425577628246376478) (lf 891795196973989910))) (node (node (lf 756688309946753156) (lf 16980091067) (lf 3293443) (lf 141296640360460)) (node (lf 10403111059) (lf 120410416455883) (lf 3285391) (lf 141298385207334)) (node (lf 17044242358287) (lf 8120901719) (lf 7822347312344609701912) (lf 891789699415851020)) (node (lf 3288670225) (lf 909383) (lf 8043744273325080887326) (lf 891797396534116378))) (node (node (lf 10403045515) (lf 96718788214909369626001440) (lf 3178773) (lf 88520216494094)) (node (lf 30238650327047) (lf 14832738501) (lf 3506557) (lf 141300398473284)) (node (lf 1319069) (lf 14832853147) (lf 9297933718055750565916) (lf 738668412133474318)) (node (lf 103366442524836) (lf 16913399980) (lf 8043600170231632674868) (lf 882796790993535014)))) (node (node (node (node (lf 1204363) (lf 7919747122) (lf 1204363) (lf 1204363)) (lf 3825655861) (lf 69827377979451) (lf 88520082333708)) (node (lf 7527046286980976582794) (lf 116561924391109) (lf 3277107) (lf 909815645750247450)) (node (lf 972878685320454280) (lf 999912930287337614) (lf 7896017190651223769104) (lf 639585921796259848)) (node (lf 92919941079177) (lf 14832738461) (lf 7822347314543632957468) (lf 693636813906198550))) (node (node (node (lf 4764917767) (lf 111058459934794) (lf 4764917767) (lf 4764917767)) (lf 12819325083) (lf 1056895) (lf 88519813840904)) (node (lf 927828394321764490) (lf 110514274869385) (lf 3162443) (lf 141298251022372)) (node (lf 8043492070650799079562) (lf 119861130461330) (lf 7527055291976643887128) (lf 74774710435848)) (node (lf 11611185293) (lf 1827025) (lf 7527091324072197799966) (lf 82471157612566))) (node (node (lf 900812294652559497) (lf 4228341791) (lf 3416479) (lf 725164211931660302)) (node (lf 5704491033) (lf 119860593516682) (lf 3252619) (lf 111061479538738)) (node (lf 87421577519247) (lf 8120901657) (lf 6862900449926877265948) (lf 76973733691404)) (node (lf 11879686313) (lf 581671) (lf 9371927861033094037534) (lf 84670315085850))) (node (node (lf 13624369291) (lf 2105535) (lf 3277079) (lf 1157516373765963798)) (node (lf 100615582834835) (lf 61028331806735) (lf 5756068777307456864272) (lf 141300532625478)) (node (lf 160532187643941) (lf 122610245001371) (lf 7600869292068403839004) (lf 747675610851360782)) (node (lf 12617949348) (lf 8523735119) (lf 7822338320538517733428) (lf 882796794617561126)))) (node (node (node (node (lf 13221568645) (lf 891820486144081988) (lf 13221568645) (lf 13221568645)) (lf 8120639513) (lf 1702429936633724986) (lf 725157614459142152)) (node (lf 17043571204103) (lf 1630279) (lf 3522871) (lf 88521021767706)) (node (lf 50029859676187) (lf 14027448525) (lf 6198808653873847435288) (lf 675614714251886600)) (node (lf 11879653541) (lf 14967070935) (lf 9150566931048665137180) (lf 7231871356900223533078))) (node (node (node (lf 40133315338247) (lf 111058862653514) (lf 40133315338247) (lf 40133315338247)) (lf 8389107771) (lf 2105599) (lf 725164211797442572)) (node (lf 26939175854093) (lf 13490512009) (lf 3342667) (lf 1157532867514368038)) (node (lf 8043618172539877081226) (lf 14564368581) (lf 7822230218754297856024) (lf 6125012663782550487052)) (node (lf 11611185293) (lf 2105565) (lf 8043618172535514284062) (lf 738675008666370074))) (node (node (lf 5033271307) (lf 12819325103) (lf 3244301) (lf 88520215904270)) (node (lf 151738242203672) (lf 14027432139) (lf 3187075) (lf 17247928370)) (node (lf 8191210140627843104918) (lf 14564384921) (lf 9150296715071022415900) (lf 675618016813301774)) (node (lf 168229171789875) (lf 16644964520) (lf 9372026945722454507560) (lf 747687706016137252))) (node (node (lf 42333143965709) (lf 2105533) (lf 3244315) (lf 891801246972297238)) (node (lf 118209782210711) (lf 61028197523471) (lf 5829873768000938803216) (lf 111061479882826)) (node (lf 94569275629700) (lf 8389369947) (lf 8043600157037493141532) (lf 78073244827662)) (node (lf 30239992635415) (lf 68727597867061) (lf 9371900852629469298742) (lf 909818392113397798)))) (node (node (node (node (lf 882795696314450053) (lf 107760327753796) (lf 882795696314450053) (lf 882795696314450053)) (lf 16711622839) (lf 140754468700348) (lf 1157515273314795528)) (node (lf 81604190059559036492267526) (lf 14362935495) (lf 3473729) (lf 891802896977936420)) (node (lf 50031738740763) (lf 14027432137) (lf 8043483061248158040088) (lf 675614719083724808)) (node (lf 12550791341) (lf 14966972575) (lf 8043537107742221467678) (lf 882787994900512790))) (node (node (lf 40134926016521) (lf 8389107741) (lf 3162371) (lf 88520081686540)) (node (lf 82209907429036952849055752) (lf 1486237360290627659) (lf 3473761) (lf 141298385141798)) (node (lf 846764701413228684) (lf 14564384967) (lf 7527091320773662916632) (lf 747674511339733004)) (node (lf 11745419407) (lf 2105553) (lf 9371783745845017919518) (lf 747682208457998362))) (node (node (lf 9597722763) (lf 12819226783) (lf 3244303) (lf 909815644944941070)) (node (lf 30238650343447) (lf 112713566560397) (lf 3342715) (lf 107762944950340)) (node (lf 270365) (lf 16711884953) (lf 6862945485923151052828) (lf 693632415322816526)) (node (lf 3557187621) (lf 16980517037) (lf 9150548926545760272430) (lf 909817292601770020))) (node (node (lf 9887797121271134789642) (lf 2105521) (lf 3408159) (lf 141297311449110)) (node (lf 963870386419851410) (lf 122609439695047) (lf 7822122127965194256400) (lf 111061479931978)) (node (lf 11678318759) (lf 8389369933) (lf 8043618171436002656284) (lf 909805197436993550)) (node (lf 93696104730989123407855654) (lf 69827109511255) (lf 9150566947541339553850) (lf 91267384901670))))) (node (node (node (node (node (lf 17314168838) (lf 108859570569266) (lf 17314168838) (lf 17314168838)) (lf 104465954168982) (lf 13872528070710125068344) (lf 9372026971011221946454)) (node (lf 112711552835717) (lf 178126521434181) (lf 3391789) (lf 88521021210650)) (node (lf 972865490711134344) (lf 936862535504150670) (lf 6641584550441164013584) (lf 6124958618387998687240)) (node (lf 26940786647049) (lf 16980353243) (lf 8043681221830785957916) (lf 78073513803790))) (node (node (node (lf 2617368583) (lf 108859839332422) (lf 2617368583) (lf 2617368583)) (lf 1531963) (lf 17181958366) (lf 909815644542287880)) (node (lf 113811198713999) (lf 114912455614661) (lf 3227973) (lf 141298250973220)) (node (lf 120409073885339) (lf 1794263) (lf 8043492068447412797464) (lf 891787500392595464)) (node (lf 12483674250) (lf 106390194915959185433296928) (lf 7600869293167915466782) (lf 891795197779296278))) (node (node (lf 900803498022609028) (lf 12685058221) (lf 3318163) (lf 88520082243596)) (node (lf 1237139) (lf 119860593524939) (lf 3457393) (lf 107762944606258)) (node (lf 34636696870935) (lf 5973385289) (lf 8043735262827291246616) (lf 891789699818504204)) (node (lf 7583703057) (lf 909351) (lf 8855419026968287068190) (lf 909811794506760218))) (node (node (lf 1171595) (lf 1564857) (lf 3293461) (lf 725164212468531222)) (node (lf 47832447049751) (lf 13758931085) (lf 3539325) (lf 107762945048644)) (node (lf 1319065) (lf 121510733373595) (lf 8043564128240474112028) (lf 738668412401909774)) (node (lf 103366442524836) (lf 16913105068) (lf 9371765743541136310324) (lf 91266847490086)))) (node (node (node (node (lf 9799024772) (lf 8188182578) (lf 9799024772) (lf 9799024772)) (lf 3825655833) (lf 68727731871803) (lf 88520753422358)) (node (lf 7527046286980976582788) (lf 112163609419908) (lf 3309875) (lf 88521021702170)) (node (lf 1269787) (lf 5436448785) (lf 7379517363785671557136) (lf 639585922064695304)) (node (lf 11342766245) (lf 8523604059) (lf 8043708243428550230044) (lf 738672809643114518))) (node (node (node (lf 4765048839) (lf 111058594152522) (lf 4765048839) (lf 4765048839)) (lf 104466222637210) (lf 1056893) (lf 725157614727577612)) (node (lf 927837190414786698) (lf 14027399367) (lf 3244363) (lf 91270270042150)) (node (lf 8043618172539944263826) (lf 1744981) (lf 6715425574329711493144) (lf 6124958620587021942796)) (node (lf 1417381) (lf 2105567) (lf 8043600158137004769310) (lf 82471291830294))) (node (node (lf 1138699) (lf 8523341883) (lf 3482023) (lf 738678859104550926)) (node (lf 5704687641) (lf 1679437) (lf 3408249) (lf 10805428274)) (node (lf 122606218076311) (lf 14564384981) (lf 7526983236581629083676) (lf 6051207674188580175886)) (node (lf 16174686353) (lf 16712081577) (lf 9372026940224896368670) (lf 84670583521306))) (node (node (lf 1663115) (lf 1548473) (lf 3408153) (lf 88520752775190)) (node (lf 118207768879251) (lf 61028197556295) (lf 6641512492847125954576) (lf 108862456643654)) (node (lf 160532187676709) (lf 14698504347) (lf 7822230220953321111580) (lf 747675611388231694)) (node (lf 103366442524836) (lf 8523735087) (lf 7822347327737772490804) (lf 891803993067012134)))) (node (node (node (node (lf 11074117765) (lf 891820486278299716) (lf 11074117765) (lf 11074117765)) (lf 12416639157) (lf 2072701) (lf 725162012505718792)) (node (lf 25840603766799) (lf 118211393167559) (lf 3350935) (lf 747687708901818404)) (node (lf 50031738724379) (lf 14027448521) (lf 6641530511643681980440) (lf 7231799291609604079624)) (node (lf 12416524453) (lf 14967070927) (lf 9298140883638609985564) (lf 747680008897871894))) (node (node (node (lf 40133852209159) (lf 7919796334) (lf 40133852209159) (lf 40133852209159)) (lf 8389107765) (lf 2105597) (lf 738678858970333196)) (node (lf 26939175854089) (lf 13490495625) (lf 3318163) (lf 891803996489564198)) (node (lf 1946378253) (lf 14832804037) (lf 7896017195049270280216) (lf 693631315811188748)) (node (lf 1433647) (lf 1810593) (lf 8855274911780210950174) (lf 738675009203240986))) (node (node (lf 1812062219) (lf 12819325087) (lf 3260685) (lf 882794047180668942)) (node (lf 151738242203676) (lf 114912724082829) (lf 3219847) (lf 17247944754)) (node (lf 8191210140627843104910) (lf 14564368585) (lf 9297870667660967264284) (lf 675618017350172686)) (node (lf 168229171806259) (lf 16107765928) (lf 7896026214343152943150) (lf 891802893555384356))) (node (node (lf 42334217707533) (lf 1515681) (lf 3277083) (lf 909815645481811990)) (node (lf 819742003801809042) (lf 61029271330831) (lf 6641530507245635469328) (lf 111058593857569)) (node (lf 98967590576260) (lf 6241869853) (lf 9371765730346996776988) (lf 78073513263118)) (node (lf 65424633258023) (lf 1675407239156768820) (lf 9372062982216054931510) (lf 91267250634790)))) (node (node (node (node (lf 1006706695) (lf 909835983762571334) (lf 1006706695) (lf 1006706695)) (lf 12416622761) (lf 69827243729007) (lf 747686057956655112)) (node (lf 81605370723237347941498886) (lf 14362984647) (lf 3506497) (lf 909817295487451172)) (node (lf 10404224882845128286218) (lf 14027432081) (lf 6641539518842936737816) (lf 693629117324804104)) (node (lf 12550774923) (lf 778333) (lf 6862963501421172195358) (lf 82470754467862))) (node (node (lf 110512261111941) (lf 12685107381) (lf 3195139) (lf 1157532865769537548)) (node (lf 79724190736521) (lf 1486230763086635018) (lf 3490145) (lf 91270270582822)) (node (lf 990895282853224602) (lf 119311441649815) (lf 9371765728147973521432) (lf 747674511876603916)) (node (lf 855780697969049742) (lf 1712289) (lf 8043681222930297585694) (lf 84669777723418))) (node (node (lf 10403029131) (lf 516145) (lf 3457297) (lf 88520216395790)) (node (lf 47830836387863) (lf 14832738507) (lf 3391869) (lf 141300398407748)) (node (lf 270361) (lf 1794139) (lf 8043537106642709839900) (lf 693632415859687438)) (node (lf 64324987412517) (lf 16174915757) (lf 9371909855430677545006) (lf 90167873224740))) (node (node (lf 95117487743115) (lf 2105505) (lf 3178789) (lf 141297311465494)) (node (lf 1677910025) (lf 113813078204559) (lf 8043483056850111528976) (lf 17247928430)) (node (lf 12215189671) (lf 6241755165) (lf 8855274910680699322396) (lf 909805197973864462)) (node (lf 93696104730989123407757334) (lf 69827109511223) (lf 9298140900131284402234) (lf 91267653353510))))) (node (node (node (node (node (lf 1138821) (lf 111058056986674) (lf 1138821) (lf 1138821)) (lf 101167352037526) (lf 140754200232120) (lf 9372063014101892137072)) (node (lf 6346382602072256233604) (lf 178126521466949) (lf 3162419) (lf 882794047985975322)) (node (lf 972878685320454294) (lf 999913480378728590) (lf 7600869285471334072336) (lf 639585917232857096)) (node (lf 31338833158153) (lf 14832804045) (lf 7822338307344378200092) (lf 78073513820174))) (node (node (node (lf 4764852231) (lf 108859570946118) (lf 4764852231) (lf 4764852231)) (lf 67623924949019) (lf 140754602934462) (lf 88519813791752)) (node (lf 113811198828687) (lf 119310502125765) (lf 3293509) (lf 141298250989604)) (node (lf 120409073868947) (lf 1761427) (lf 6641584554839210524696) (lf 891787500929466376)) (node (lf 1417261) (lf 1827037) (lf 7822230222052832739358) (lf 909809595483504662))) (node (node (lf 900812294115631236) (lf 12684992669) (lf 3326211) (lf 88520082276364)) (node (lf 1269907) (lf 113263389532298) (lf 3482023) (lf 141300398063666)) (node (lf 52228882915343) (lf 5973385241) (lf 9372026936926361485336) (lf 891789699952721932)) (node (lf 11879702697) (lf 974919) (lf 9150566932148176764958) (lf 909811795043631130))) (node (node (lf 13624270987) (lf 1564849) (lf 3326229) (lf 738678859641421846)) (node (lf 10256777031044749778950) (lf 8117504253868195217548) (lf 3359103) (lf 909835987185123398)) (node (lf 1319057) (lf 14967070923) (lf 6715425576528734748700) (lf 7231871352502177021966)) (node (lf 12617973941) (lf 8523751535) (lf 7822257255745224917044) (lf 91267384360998)))) (node (node (node (node (lf 9463472261) (lf 8188248114) (lf 9463472261) (lf 9463472261)) (lf 8120639541) (lf 69827243499579) (lf 111061479989322)) (node (lf 1171471) (lf 116561655931012) (lf 3326259) (lf 88521021751322)) (node (lf 17044376608779) (lf 5436416017) (lf 9372026932528314974224) (lf 6051207670890045292552)) (node (lf 12416524455) (lf 6376087583) (lf 8043735265026314502172) (lf 738672810179985430))) (node (node (node (lf 1122313) (lf 111058862587978) (lf 1122313) (lf 1122313)) (lf 4094124077) (lf 1056889) (lf 725162012774154252)) (node (lf 927837191354310794) (lf 14564270279) (lf 3260747) (lf 141298384650278)) (node (lf 8043618172539944263818) (lf 6241820741) (lf 6862999526919656341528) (lf 7453124193896525578252)) (node (lf 1548461) (lf 1826977) (lf 7527109338470707314718) (lf 82471560265750))) (node (node (lf 1006739467) (lf 4228309023) (lf 3514795) (lf 1157515273717448718)) (node (lf 5704687645) (lf 42336231399437) (lf 3449251) (lf 17247879218)) (node (lf 105014031999119) (lf 14564384969) (lf 8043492070646436053020) (lf 6124994650483552600078)) (node (lf 1378133375436881971) (lf 16174882985) (lf 7822230227550390878248) (lf 84670315135002))) (node (node (lf 1155085) (lf 1548465) (lf 3424537) (lf 141297310908438)) (node (lf 118208171548823) (lf 43435743043599) (lf 7526956208386795044880) (lf 141300532691014)) (node (lf 99517413531813) (lf 999920078253801626) (lf 9297969746852769595420) (lf 747675611656667150)) (node (lf 1499191) (lf 13577380161132323012656) (lf 9298113875234985246772) (lf 891803993603883046)))) (node (node (node (node (lf 13221601413) (lf 891820486546735172) (lf 13221601413) (lf 13221601413)) (lf 12416639145) (lf 14020102025499227422780) (lf 725164211529007112)) (node (lf 43432789811215) (lf 117661570236615) (lf 3408193) (lf 90170758414372)) (node (lf 32437673615371) (lf 16174948559) (lf 6862891440528599253016) (lf 675614718278418440)) (node (lf 11342749833) (lf 14967038159) (lf 9371927859933582409756) (lf 747680009434742806))) (node (node (node (lf 22541666230281) (lf 8188231790) (lf 22541666230281) (lf 22541666230281)) (lf 4094009373) (lf 2105593) (lf 1157515273583230988)) (node (lf 82209907429036952849072140) (lf 7969930299079227113608) (lf 3375457) (lf 909818394999078950)) (node (lf 51129237069837) (lf 120960776315076) (lf 9297969744653746339864) (lf 693631316348059660)) (node (lf 11879702695) (lf 2105561) (lf 9150422816960100646942) (lf 7231871359099246788634))) (node (node (lf 5033287691) (lf 12819292335) (lf 3293453) (lf 1157532865903755278)) (node (lf 1237015) (lf 121509793849541) (lf 3244411) (lf 891820489163980868)) (node (lf 8191210140627843072142) (lf 14564368537) (lf 9371657643955939688476) (lf 675618017618608142)) (node (lf 1482805) (lf 16644636840) (lf 8855256906177794457646) (lf 891802894092255268))) (node (node (lf 9887797112474236461066) (lf 2105529) (lf 3293467) (lf 88520753266710)) (node (lf 963857191877664914) (lf 114912858300615) (lf 6862891436130552741904) (lf 111061479899210)) (node (lf 1368103) (lf 6241820749) (lf 7379535384781250838556) (lf 891790798927478798)) (node (lf 65424633258007) (lf 1675405039931916340) (lf 9372080996614564446262) (lf 91267384852518)))) (node (node (node (node (lf 1543577607) (lf 909835984299442246) (lf 1543577607) (lf 1543577607)) (lf 12416524441) (lf 69827243663455) (lf 88519813251080)) (node (lf 81605370723245044522893318) (lf 1646665) (lf 3522881) (lf 90170758905892)) (node (lf 10404368998033204142090) (lf 16174948497) (lf 6862900447727854010392) (lf 747672312316477448)) (node (lf 12483674284) (lf 778329) (lf 7527046288075924013086) (lf 82471291338774))) (node (node (lf 110512261177481) (lf 12685107373) (lf 3227907) (lf 891801246301208588)) (node (lf 7674638256168252850316) (lf 1486237360156401674) (lf 3514795) (lf 141298385190950)) (node (lf 8117414157133615939724) (lf 14967038151) (lf 8043618169236979400728) (lf 747674512145039372)) (node (lf 3288719377) (lf 9445732885817342951584) (lf 8043699237328807100446) (lf 84670314594330))) (node (node (lf 1155211) (lf 499761) (lf 3490065) (lf 88520216444942)) (node (lf 30238247673863) (lf 121509793849485) (lf 3416479) (lf 141300398456900)) (node (lf 270353) (lf 67626072629275) (lf 6862963500321660567580) (lf 738668407570071566)) (node (lf 7852171315) (lf 16980222125) (lf 9372062977818008420398) (lf 90168141660196))) (node (node (lf 112709673787531) (lf 9445588753034933305504) (lf 3260709) (lf 88520753365014)) (node (lf 3825410057) (lf 122609439662223) (lf 6862900443329807499280) (lf 17247944814)) (node (lf 12215238823) (lf 8389369885) (lf 9150422815860589019164) (lf 78073111101454)) (node (lf 101717107859607) (lf 66528440148023) (lf 9371927876426256826426) (lf 107759522054194))))) (node (node (node (node (node (lf 1204357) (lf 111058593857586) (lf 1204357) (lf 1204357)) (lf 104465886920854) (lf 69827377979483) (lf 9372081028500401651824)) (node (lf 7526974222789667537028) (lf 117111747322053) (lf 3227955) (lf 891801247240732698)) (node (lf 7969822190145161576584) (lf 999913480378695822) (lf 7822230214356251344912) (lf 639585921259388936)) (node (lf 97318121824421) (lf 14832803997) (lf 8043699236229295472668) (lf 693636813369327638))) (node (node (node (lf 2617434119) (lf 108859839381574) (lf 2617434119) (lf 2617434119)) (lf 12685107355) (lf 2105473) (lf 88519813808136)) (node (lf 783713206245908618) (lf 13490512069) (lf 3342661) (lf 90170759004196)) (node (lf 6862900449933387776138) (lf 1794195) (lf 7527046284777389129752) (lf 909801899438981128)) (node (lf 1351112876781576204) (lf 1827033) (lf 7896017198347805163550) (lf 909809596020375574))) (node (node (lf 900812294652502148) (lf 4228341815) (lf 3350935) (lf 725162012908371982)) (node (lf 3557007385) (lf 119860459298954) (lf 3178869) (lf 108862456250418)) (node (lf 86441664369572614550765582) (lf 8120901705) (lf 6346391615862070296604) (lf 891789700221157388)) (node (lf 11879702673) (lf 974887) (lf 9298140884738121613342) (lf 84670180868122))) (node (node (lf 1269899) (lf 1564833) (lf 3211543) (lf 747686058896179222)) (node (lf 10256777044239291965446) (lf 1695823) (lf 3383707) (lf 108862456578118)) (node (lf 160531650773029) (lf 14967070875) (lf 6862999529118679597084) (lf 7453232281387094294542)) (node (lf 12349513892) (lf 7584210991) (lf 8043618184630142189620) (lf 882796794349125670)))) (node (node (node (node (lf 11074084997) (lf 891820485741428804) (lf 11074084997) (lf 11074084997)) (lf 3825541145) (lf 1702428837122097210) (lf 1157502079175065608)) (node (lf 17043571204107) (lf 116561924366468) (lf 3506487) (lf 141297579884570)) (node (lf 32437673631771) (lf 7583965201) (lf 5829873772398985314328) (lf 6124994647185017716744)) (node (lf 11342766217) (lf 8523604055) (lf 8855419025868775440412) (lf 747680004871340054))) (node (node (node (lf 13745036271623) (lf 111058594201674) (lf 13745036271623) (lf 13745036271623)) (lf 4094124061) (lf 1056881) (lf 1157507577001721868)) (node (lf 9346855575561) (lf 119310502125705) (lf 3293515) (lf 882796797234806822)) (node (lf 8043618171440365453450) (lf 7852433477) (lf 7600869289869380583448) (lf 675616917301673996)) (node (lf 1417357) (lf 1810641) (lf 7822257243650597011486) (lf 82471560314902))) (node (node (lf 1812045835) (lf 12819325111) (lf 3547567) (lf 747686058359308302)) (node (lf 151738242007064) (lf 114912724082885) (lf 3539321) (lf 10805477426)) (node (lf 8191075032088930599054) (lf 16711885015) (lf 8855148809891132719132) (lf 675618012786769934)) (node (lf 168228903354419) (lf 16644964552) (lf 7379517376979811090472) (lf 747687705479266340))) (node (node (lf 24740957921293) (lf 1548449) (lf 3195163) (lf 882794047717539862)) (node (lf 118209782161559) (lf 61028197556239) (lf 7822104113566684741648) (lf 111061479833674)) (node (lf 98967590600869) (lf 6241869901) (lf 9371756723147742019612) (lf 78072707956750)) (node (lf 34638307680279) (lf 1657395039200477232) (lf 9372026952319524274228) (lf 909818391576526886)))) (node (node (node (node (lf 13221798021) (lf 909834884787814468) (lf 13221798021) (lf 13221798021)) (lf 12416639129) (lf 14020102025498824769596) (lf 738678858701897736)) (node (lf 43432789794823) (lf 13826064583) (lf 3440961) (lf 1157532867380150308)) (node (lf 50029859659787) (lf 14027448465) (lf 7526974227183351070744) (lf 675614718815289352)) (node (lf 6789194545579406164104) (lf 17114587351) (lf 9372026939125384740892) (lf 747680009703178262))) (node (node (node (lf 40133852274697) (lf 8188248174) (lf 40133852274697) (lf 40133852274697)) (lf 8389107757) (lf 2105585) (lf 747686058225090572)) (node (lf 82209907429036952849072136) (lf 1663051) (lf 3440993) (lf 91270270533670)) (node (lf 121506572230797) (lf 1761367) (lf 7379517368183718068248) (lf 747674507313201164)) (node (lf 12819226791) (lf 1777825) (lf 9297996769550045495326) (lf 747682207921127450))) (node (node (lf 5033385995) (lf 12819292319) (lf 3211535) (lf 891801246435426318)) (node (lf 17044108140551) (lf 13758980293) (lf 3309947) (lf 909834887673495620)) (node (lf 1318945) (lf 14564270233) (lf 6641584557038233780252) (lf 6125012664882062114830)) (node (lf 33538661834789) (lf 16980517069) (lf 9150404811357684154414) (lf 909817292064899108))) (node (node (lf 9887797121270329483274) (lf 1450145) (lf 3326235) (lf 88520753315862)) (node (lf 963870386017198226) (lf 114912858267791) (lf 7600761199080276983824) (lf 111059332415562)) (node (lf 100617059377319) (lf 8389369941) (lf 7527109337371195686940) (lf 891790799464349710)) (node (lf 65424633159703) (lf 8523817079) (lf 8043699252721969889338) (lf 91267653287974)))) (node (node (node (node (lf 2617319431) (lf 108859436679238) (lf 2617319431) (lf 2617319431)) (lf 16711622825) (lf 69827243663423) (lf 1157532865501102088)) (node (lf 96216999387275) (lf 40136939708425) (lf 3547567) (lf 141298250924068)) (node (lf 10404369013426366930954) (lf 14698602709) (lf 7526983234382605828120) (lf 747672312853348360)) (node (lf 11678351498) (lf 761937) (lf 8043555122140730982430) (lf 882787997719232534))) (node (node (lf 110512261243017) (lf 12685107357) (lf 3260675) (lf 909815644810723340)) (node (lf 7674638256168252833928) (lf 1486237360290619402) (lf 3539297) (lf 91270270599206)) (node (lf 990895282853224588) (lf 14430036119) (lf 7822338305145354944536) (lf 76973196328972)) (node (lf 3288702993) (lf 974959) (lf 8043708244528061857822) (lf 891797395997245466))) (node (node (lf 13624254603) (lf 466993) (lf 3522833) (lf 88520216461326)) (node (lf 47832447000599) (lf 13758980237) (lf 3441021) (lf 107762945015876)) (node (lf 1319071) (lf 14832853195) (lf 8043555121041219354652) (lf 738668411596603406)) (node (lf 7852171301) (lf 16913400012) (lf 7896026217641687826484) (lf 90168141725732))) (node (node (lf 95118293049477) (lf 1613893) (lf 3309861) (lf 738678859909857306)) (node (lf 5972893705) (lf 999913480378728646) (lf 7526983229984559317008) (lf 10805526644)) (node (lf 1384489) (lf 14832853205) (lf 9297996768450533867548) (lf 78073245319182)) (node (lf 855785096552431766) (lf 69826975031351) (lf 9372026963314640552008) (lf 107760327360562))))))
set_option maxRecDepth 524288 in
private def p13443 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x73a24ec4a10005126e0f6817f02f51266220848b039d061e0c38178892f02bc03b449582fe059a249c1ed02f9123619b82e7053511e600e844088ef0a741404475853a0b9c14b4473803602bc21e844300ed11960ed8463839e05ae422816a8877074c22e84b08183004c0604429898610ea1c0c069070108e62158238846710b41194421842a12ea200c42d0801057621484208173057405c40b582ba02d2080c15b02011056215841487db10bc1f644278926109a22ec49309191166249847688ab124c2324451896611d2227c4b308c511262598454888b130423944438992114221fc4d1098d0e8e25f83a2887712e41d14439896a0e8a130c49b04c110c624c8260800710e40014427888a000a1a0c43b000502de0ae80b680ff01fc1a04147802a051a20bc42f082d1096009884e817f059405f40bd82ca02f209cc161027105560af815482a3057c0a8410982c60422081c163020504160b18104880b10d4202414f82be053a0a9c15f02a5108e2188424883310c42114403886610621f8c05d07e10ffe03582c8875309841d184e509390c26130849f09390c0e18483a906050fee033812687f30fe437483bf0dd90fe61e083c50df90836031820c87e306bc0d043ef887e000a1cec1b902f907ce36681f30df90d1e029834687030dac164431980ae0d7415f41f783ee19a433d81f50d5907de33d81f303ee19b209ec43508620c6409e83fb07f2174a09ec431086a0c6409e83fd0bb50d1e0a08021013a000c2ee84588683091409f43198bae0ffc2ec42a986320e041de413f82c204fa11cc239082909ee008886a84b7000c221811a841b06e40d141eb886e10d4424415985620f3a0a3c2d900be021a09dc4bd08b904b619f80f481df03bc2ca858102321552077c0ef0b7204442fe4107898a0fba077c113021e172201fc43708620ec413d8271025a00fc09f859681db0aa4021403f807e035421b8431076a09ec13a8271020a151406380ec807f00fc22484db086610c421b860706fa10d4302842704ea09c411980ed83ca17ba058c06b001500fe2188437007e14ec2f7403f892a11e42198431086e181c11c8159025a10d43028427077209ec13c820d018e151409d839d06820d1c30185ff0cf203b407785cb027a09341308147011a02f428681eb086e10c41da827504b6070405885d1028e00fc2e580ed020d07ae2188437086a181409d83470bfe0d04301839d018e1514106849508f210cc303823902b204b4213862f01da03bc2e5813d049a09840a381c10166174401f860e827710c421b84350c0a0834219860707e2132c2138402825b10c421b812d0bde07ac2278545018e165c09d83d180b61a8a09dc3b104f609c409d412d87a209d4138885303c10306060812c89230984080849708db133423641eb886210dc2278545002600542188437076a0ec413a827103d50f4624883d100ba030c005449184ea09c40f28437086217bc2198431086e181c21a860507e212da1e8c437086a09e413a8013001a065c1e841eb866a07ac30080cb0bdd113e33c80c30d7907ee26781fb089e124235ec6a9076a09ec13a800d021119e613d8275076a0412119c3f1046512de36886bd04ea09a433c81ff10cd116e1d1846d099a12da225c44b08b519ee369867b0d8121ae159828a90d310dc21a818f07a1219e0f8813c90cb06e40bc445f889e117a01ec3b904f609e401e80be90a710dc21a818b07a1211e0f9813c8be30a042f881668987112c261407b80f6002a351c0c500151a3e006800a8c8306540b8416d82da07aa041c083001517d602f800a882f070c18783ee846708cc20b44dd89ba136a09ec13d0be710d421b83d08be311fc252c4b3094904f621b843307c210c421a85f30bea09d442985e307e210dc21983e1035e04f22b9c03b001514ee138827503c904f621883b104f609d4138853b0be204f229dc64108621a3c29d85728d1f0ec413d8271027d14ee3478431076a09ec13a82710182079408285e3018e14ea347c1330d1d04f6347864108620ec4138827b027a04cc2b945f1827e15cc033800b0be21a8c0f585e303b21b422f8c431076a09ec13a8847001e17c408480c90a75218e02a82ba90c30cfc14d485f818a0184005485d83be05aa42dc437086a059c0bf83d08ac3216c118822d0ac1216e2ae82370afd21660b0813a825b016c005412b825a00240954857892a0982273c05b0109139622784be897705dc0ff448389ba120a226c44d09760e8a269c4e709c9119e269846690ab05f40cb46a980ba002a319c6350c6609f2353c6a70d5209f2429c16d0486078a083c163020d21462648458898b098426184c50931135626484d4909f01740d4808488d31304234447190820afa21ec43d0005110e2ee84708883000c221844088df0504090809d08de115e2698456909b0cfc07c44ab8022002a240c4c90955111e223848085af10dc21982d6909710dc219884a907b000c41e816a88c31344230411f809e04cc08f484b83560f82424c2a7079d0b5e16b83de81a704cc0694847876a0ec400b83348cf707c433d4845890a11ee268847a9087076c0e8448989821222420c00309561776264843c87ff0ffc2ee44af896612ba254c4a909431344250483f82d2000c41ec47b09a210e241dc13300f120e600680590015) (q (ReplayFast.packedGroup 6 0xbbc23840018002033a2c9c2a707a515fe0b2815f07920f0424686b68ae709cc137827704ce18cc026864a88df012c23740f384e6057c133816301e5107e20f804d00a618c220fc62b009e19221a1c3c70d650cb61e483c50d7d06161e186e682b3012c0ac81850aae0cb20c2c159030a013c026841e830b0d0c0ac862b00a60612227c16502be02a2196c34302ca057c025832d00a6013c227862a865b0d0c0ac816502be012c0c2832d009a107c246836b0541113e246844e8aaf05940af82fb0151107e1b58648883b1a2c1df8690868705640258572865b0dac34342b9830217c2150c3c90d0106161b5863083071a1c14f861482b3155c0b2815f02c2012c1ad82b90cb21bbc02680530c7e1a2421280c50d361be409382230d9218340ab859f0596164c00680150c461b5c0ec81d10afe122c2428487094a11ec26a8285050205a4208840f06860cb415081850306107c20e81588b2705940b0804b0b2602122cfc16502c2022c2c9c1a503b215fe0b581d08573155c0af81610096015c02a86490cb60314330812704461944025805500a218ac0b28161084a192c1d9835b01120b2c0ec81d10916121c25784d505720fa420845578b26012c24b857f00a2155c0b283b30111164e0b2804b02be02a417382cb06b6125c2bf80570b260ae425684890b3e1a041e1868a8b3f05940b0842502be012c06281270446167c1e186930b361aaa2cfc69d0d96166e0ec81d08b2f184c0c086648b2701442ab457f8d6a0f0c377412d82be058c061812c889f113c31b457382ca0ecc16f80888a6f186c1e386268a1705940b185cf0a6e00d428545578c6e0f1c321444f879218f2051c3170145086e10d821302f500ce22784a50882034401982828363004c0d88172877b0ac414b435386a60d2c14c41c588aa129a0d4c1a903890e460078195035605c20e2c19f03420ef40e240a3838e028c05e42a9852e0a6c1c882a8840306ac1f141c5802606a41008557038a05ca2b6c1a1033e05c40b9856d047615ca0e2c23b038915ce12881c5838a07a209fc389027d15b60b9821b02e1155e0d480130402086c0b9445988b212c22aac38504f9085603582c4841b0854106423d834608f40cf434d831e05e2154c34d0551072617782be824705e40e481a2811306bc1f88089047e048c42c454785aa0a9413e430380d608dc10ac1790393067c1278215039103c612b839906060c140aa831301e20a620e4c1c9047a07a229fc32f050514d60c583d489831994309818982ca058c00781890081125e0b2815f091b06e4053447385960a12237c46f08e61942241c0c5024d11ce0298683018a058402a86c900a61a0c0af836b025111be23781b90d560f0c365446f82ca057c05341a78d8e0f2435540758906069a000c001005e01d21acc359020910de29285cd0192155a1dec05d033e09440d0409d8042115c233809d091a039a01ec03d09810aa601e82a884fb00f41de41e9807a09f20f3c1e904d6079a21ac0c504550ee61dc85c6886717b429a80c90ad90ffe088857e87f30bec16443eb8b0e16f408785f687cf151c2cf81130b350f9605d804287c3031c29f43df801a0f421dcc5fb021e164a1dac489039d0ec6029802108dd0eae03582c685af01a41b582c684eb101c2dc427180a61312134c06b034108de03581a2840306a4009817082b308dc1d4403d82b200f20fbc1df02d100f601e85ca83d706bc172417785960a0201ec2d703d61b6c01e843708660ee41da83b107560f0c35885f310d20f7c1f081770c3e0b2c16f81a5073a18ec13c855483d710dc21a81eb053a0f3a0f5c43708660f840d28433086e0f7c42581ea83e70a6c19183fe83d70b2c0f5869f0502129c223885a83d70efc16585f302fe17c4352413d80a6110201fc1af00ba067a01ec1f3007a0fac1f3803e807b0fe40f5813d02fa07b401e843708660f840d286dd10a61b14232869682b307ac1fc413d807a0fe40fb813d007a0fe40f586b104ea09a410088470d8904f613a826904020fe40ac833f07f200f409e81f783d61b820acc1f3086e07dc1f2403d886610dc1ef85d105be0f840d282cb07f209c413485f3007a06ac03581a302b208ac239829902fe0a7406285730502128c2538443088e059c31a864d0c32013424b4473867e165a01ec06505f602ac01e829684f301342394159886e10d413c827502b221522e8c27f0b9710cc21b83df07720ec417281af07c10f961f285d483e710cc21b83e103e6172c1e386fc8b971b3437d81a50d721194429869e83e707b40be81f30d71165e13a82690405165602f82df058906360c6817a8b0309640a945558ca619541de4545838e02fa249c1b3092514ee0f6817a8a1b062c0bd44e585320aac18244db87de111408e40ad82a202b21aac3550209134618a8296899f065415883d281e7080407944b7856612da266c021084d11d621e84c5090211d2265c1d3099312241f7408b81160014044426383660d1a10cc2190809081e0fa81d2840b081c1318204893b1274142447588ea0aea259c3c70965131e003828e898b127414041fd831a07f40bd44c18252058409b83bc893f07d424f44bf85460a5a25ec2a7052d12ee0c0816689730efc3c944b780220a3225ac3bf0f9d12ce1e283bf0fd512861538298869f0d3c202449f83b6) (ReplayFast.packedGroup 6 0xab419d829882bb11fc0b4415b86fe0e14163415780ae109a0a2c32f0cb9050e158829882771324421413585ba09f2096c2c505520b22095c29d098904560ad8114807b016c01e408980ba0222091c2a30a8d0466091817c82270c0c0be4111836a061a083c00d07c9041603184968203018c24640ef80ca155a05cc22106b101fe1c3807e816f05c400281a0816b0874082409583b205a203ac241080501ce095816102be174c04a812b00ea01cc089815f02c6058408c850f04220d240b284f1085a055c206838b049602d42a983710462105427084e3089a0c24185830f037e152c2a783db07cd02d6039824b00ea0254095811302be058c0b081190a1e08440b284f1085a055c05a836f0a960f5c1ee854f07ce08b408340b5825601d40398113023202d4125838b081a02540af816302c2143c1a4842d02ae10e4269815c816b05840b2815f09e20c2c187854b07ae153a039c075025609bc1d9807306e204b2039c16502c201d409580b5022213d4039857b071a025428a8349085a055c20b407382c201d409580b502220e3404a8515069210b41d6815f02ae099c09d80b70ab204d41d1844d08be138405c855d00e615dc1eb814302020ffa05cc13b02c209cc13783d907fe08cc0b6856680e705940b084f5037e01cc05c803701dd050e09d816107b60f5c2b0841507fd04d603a812b016a04440b080b70ab2059427a830d01df0f342ba40b7825601d4088813b02ca058427a838d012a14541088349085a0eb40af815704ce02dc185857707ae0ffc0778101880e04d2077c11102c2059427a81570a2a0e3409d80b7061615dc1eb83ff07b6158401a81c101de10540a184df08da040209dc16106e20dbc1ff83d70aed02de01a81c102760e8c22f80b681df05940b084f502ae0e7c185857707b60f5c2b083ff0612138c20a40b5825601d428a83b702ca057c0b083b309fa15242e780ef028a02d4185830f0b5a16cc1ed83e700de191406482e3066a16ba0a2c12b00ea057c0b080ef016a0e2c2a48373012a14541a4842d02ae09bc1d9844d09c208e4096c40307fd02d613783b3080616da04ac12b00ea0254089815f0222175c2da409580ea04ac2eb815f02c2147408c855080eb04ac0b2816100ea15e427d80950382070c2ad858f045e01d404a812b02c215e40b284fb0386163c09681c10ab606f42b1825f02be15340b1851904ce0d2405a810101aa03642108570816b01d404a8429077205840b284fb037e157c09585790386163c1ed858706f2097423584dd016a105209dc141028a116c080412d82c2059427d81c10ab6058c28c8037079a160a08ac3490422124204ac09504de0ecc20140958416058403a85790256057c2a6811502ca13ec1dc827506f20ddc1f5858d016a025409d812d016d04ee0b181610a32059427d8037005e160c26282870dc504b60b080750af20ee4118842b02be153412481630a320edc13981570276083c130409582be058409580b500ea15340b284fb075a0eec0468141012a19f42c5812d060d09d61dc8275016b0eb4133815f02c204ac1dc8075016a15e213ac16100ea15e4118842b02be153412481630a320edc1398157082a138c184820f8422101420e420b82c201d42bc815f0a9a09240b1851902ca13ec095815707420e7c185830f07d6163c1ed83d707721584105841509c60c2410782110ab608be1e5841c841704ac1d6815f02c2099c05ac409026901d6095853d016a082c2ea8074841705940af812b0a7a043c2808161085e10ac2c785c707ae0f642de808b00e2182205ac3ad04ce108c0b2815f025614f408785010386163c0b081bf07ce0f6c2de807107b20ee413a83f10c8901d6095853d0a4601d41a485d7083901d60af812b0a7a043c2918075041608442d585d1083901d60b2815f025614f40878501045e148c0ab81610862215c13084c30b8a01d42be80b5071e0ea41be837b07d60f5c083858e871f04ac29e810f02be16642dd838f07da0f342c7438f811a057c095853d021e0eb40b083bb04ce0bcc2df8307052617041c78135884603ba05ac1570a7a08bc42b80750612138c218844b02ca057c095810f0a020eb40b08267026a02d41cd806f00e20f9c1f583dd0772102c20a407582ca057c095853d021e1404117816106160c3c1f5858f07b60f9c0378074826b10c41d4844b026a02d229ec1630a7a164406385e68b2309cc13781e4820f070c1878106885305840b284fb0af204ac0df81c30abe0f642c74417861e10a420b458f82be05842c7810f0b851076095841d0bf10ee6095815f02c20ee20cec1ab033910760af81610b2104ae0af816102561072238c02108e1176602f82df058d17260d281a08b63060c15c440b884609d613a840b0812172213ac2750b61171609d85c48baf0edc13984048bab057c0b0824b0ba7173c077457d841e070401a8261027615f22e8c3b70431173e1d682670845171601b830d0afb04cc05c415d87ee057228ec15f02c216d4088857c87ff057c0b083fe8a2b057c0b081630a2a044428e45918b22043c2e2437d821e0df42e3452382be05840b18523021e14622dbc15f02c2101c1ffc3ff0b6d17361a9827c819b033414245cb86b60b222dcc053084d00ae0158426819f0154067431385320c4c14d459f858e0c4416440cf8036))) (q (ReplayFast.packedGroup 6 0x159203cc27304ee065c07d82590d7601de0b08163030212ec288852508fe1294066403982ca057c08081a5008600e430986470cd6006c06280770cc500e60b2815f020206940b0816300f211bc30e8479003a11fc21384c5107a12740b384a7019a032c01c84e880f30314139815f02c209bc0b180790c22192400e81e101f6076441e851b021a144a03cc02104e605940af826f02c6078403c861501f60764275883d011e146a03cc02100ef014c13a404384e6057c0b0826f02c6185c332864b018a078433f80fb062e050428d84a7019a143a020c00702ca057c0b1804300820a7406280c30cfe199403b810104e2192a03bc693056207ea018c31d00d606ac0d282cb02be0584018807700f201cc094819901e6088c0b2815f00160034053841f023a025c09e864f004e191a09ec0230042199a08ec41f04e609bc13b82670d26192c33f86650c66008c0a0813304b5025e0b28163098a000c14e847b092a012203cc31d058201dc035844f00d609bc13b8267070208ac1214077835600c418e806b001601dc0b2815f0202192c006857304ce09bc13b82730c660694165813d06b60b0403c83810cfd01e60b28161026601e42298443088a10f408e8091012e13da09ec26f00d6057c0b08267010701cc094822a80ef00c418e806b001600340b2815f02020694165816100ee0b0403981290446066420f817902fa05fc0f6816708fe11f4224848903a618e441d868280ef01ac164827302be099c0b1832301ea080c1104031834a06ac18e819b02b20b0404183db059601dc035816502be00c430b80a90c2209e41e9829702fe188409e816684f309fc1db83bb082d00c613f82cb076e0eec13c8415006211fc0b3817f07a6105e0f982b4882b01ac227427980d609cc137827704ce18cc13c864b01de15fc34c4077834a105c1c0863100ee09e4324407782ca057c0778101082900c622484a508820a0400d803100ee18aa20bc3810c29020e18e806b0105105634086150b6219fa206c657060619c218ec27f03d70eec1d981ea833701cc0cd8083063910062bf86b2830b0f240c2431d835609fc00c80b085ff18a423c867c84af0eb40b2815f07760bfc054422d86b6088c03941fb87921a62020c16502c601020a7c1fb080103de12b80f7029d072e18e81ca81bf084c11640db81be036a205c0f1073216040be43ff8b9a0c1a1eec06b033d072e0e580bc879f014416682bc86d30e54182434b851a0a2c1a5855486c70aac26883ce826b016c09a424980be09220dcc3c907b903b600880ec835b019c0d64135826a0da4124413584920d8c09a419d83660672082c10500c606e21eac2b107a90fb61e0882a8353088c2e4883c82af01740d441218242055a118c02704610e9e03181a0839f073c231848b034a12941d343eb903a0efc40d43e7904a0efc40f4383878a0f0440442df8faa0efc3e9407585be0fc42ec838300e90b7e0d782de811302242ec43e589660f743f643e3877e200a1eec3c3078e208216ec2dd0f610f661e187e4835b06b411381a0872f0e5c20c43d7870a1f8a0aec15d08210f3602a844085bf0b7c1f143b9878e0ee21e5c053044a086a1dcc3c30fb50ed625a87d0874f11cc1f142af877e1fda075c3bf0fe502e61578294813b050404e40478172050c0ca80eb008d0e8e1df87a687430b3423a421b804e086a1cfc04d0e650e760038009035615b21cdc1ab02e50e3e1df87e2871b20141c5c3bf100d0cee19d83c3078e20aa19dc33b0fdd0d6611282070042014c264434986920d643e4420f841e07421c2c3bf0fc90dfe0ec8865073a05fc0f6816886fb0efc40640e780a600840a080e707dd0c0e029802102820c0c1f740e788d2039a1bdc22507610de632781a90e550dde115807286e70efc3ec4371878e1eaa05cc195056202e4023436f86ba0af205cc0b907a90d661e387b686a30efc3de434987860efc3dc4121824203840e9433b877e1fc218bc01b0b710c3e3b883bf0edd0c361df879c846307c424c421b83e2132a038c0710ad507160ef832f059a07120e6c2310436078204ac1cd01290c2e17e82f704f90c26027872c84e300841384303888a0482124c2c904920b1a16ec3bf0f650b4e197849c845f0774117424585da0afa0e6c49b039907160e280d2827304e411f824503410aa60ed81c285471104106428783660b9c1a3413d827a11fa13ac1d9107904f6012813c841b07640e141b9837208341ce40418086010414e817f0be109860c7853a81a30774068415d88ba1362083c47902b902ee1a88102816b02ec0038107016a011212fc3a5075e0bfa12cc1df065e03440e2c1c50509054612c815084bb0cfc14c423984721daa09ac05f026a09f417a82c4849f0f1c125c3c30efd092617c8134848706ec0d14239877e1da2023c0070562011a044c2df01121652042c16102ca0212119c029088102261c98089075e0c1a118c243047609a2117c4c903a108b612781e8826b0b4c09a4221831e05ea071c3a5074e0cd206dc5df0b42036c29540df81be169c06c853281bf038c06f851a843b0ce4156829882d305a41da847c81130e4c0448317060d08461e083c50efd083e0d2822304d106f6253844708ba06f2105c1db0379070e23f81c1891606f60b4817f0a76073a0c3c18f008d05c61e3877e82db) (q (ReplayFast.packedGroup 6 0xd6133826f04560eb41d9807306da08dc0d98269034a01ac10a815906b6059c1db827300b201b402f8645019200bc0f182ff066a11fc01a405f800208dc0d98269034a0854173806b00e605641ad83b704e609bc1d9805f00e2032401781e3066a01e430a867f003a077441e4079800208941a380cd028a1792038c0010c620dec315406d842a0b9c000868d0dfe08941d8805f0cb90166000826704de08ac1d683b300e60db411b81b305ce05640b2815f00b21a3437f8347044a197410d81010d750166000826704de08ac1d683b300e60db411b81b305ce056402c805f0c920084220843d08fe122c428809b015e185403686810312082c33f406d84ee099c0ba81ba80bf03bc0c2806b02ca057c08080ef080101661db827302c209bc1d9813303ba0cbc0f283350ad500d60ee832f10ba03cc2f24015818a0052017c00d005e090a019c36d06ed00060b380010ced00ae0628196800309bc000827303c900560af8161051900060b3801500b2000432380330c5a00ac1cd8167076e0ecc00783350c2602bc13f402b82ce19940b380330c5a00ac02c8015076e05841d9833503be01c413f4033802a00ac01a82cb02ce000432380590cde0edc0b2815f02c20ecc02f808b066a032412181a504fe199430981df10ba169423f808f006500d616581670cde05940b08673059a18b4016c1af011500ae0b380010c8e016400a866f076e057c1dd83b3005a09d419a827f00560a1417284a7036219940ef85a50122109a016c05902ce005433783b70766058c19a827f00560a1401884a7088e00b4316805f010a032400686650c26077c0fb80350a6100b60b38059076e0ecc00a833504fe0004323815f009a02bc213813d0122096c260400180b2059c00a83b707760ecc016806d066a021c01582e501de19c403c8000805705840b185e907c21612000c167002a19bc02c802d010e0a1425384550946110c331804f01a604cc169802b03be0004068408782ce0054337802d059a19cc0778671078219d202cc167002a0cbc337402d82ce18b4064866503be00b2017c031010900b600a83b707660cd40b381b10cca01640b2815f020206bc3338085001a032c309401582ce05940b0802d0c8e00bc316801500b20b8c043402f82ce00b4323802f00a2013c33980790cc500be0b3802d0c8e00bc1d683b3011a031c039832106da057c0b082ea818f059c01680c70c8d03462608666811b0ae40b3802d0c8e01e43318133018e059c0b085670cd6089433e4079818a0dac021402d82ce09e40b3866b011a043c08e802f0656059c30583ad02ca057c0b083bb02c600b430980ed0ce201e43168147019219cc180866505da20f42d1852f0a0a15a40018499046a06fc126843f022a0fd203cc16702be0584001844108c2122c06981d10cc6088c06283fa805b059c046810f023a057c0b0802d0c5a01e43318441018a122c0e8822307f500b60b3802d011a043c08e802f0656059400184990882118423d843f091603440e880fd01fe088c1238073063e032433281f707ea165c01a814f07fa1422064c16102ca1092017c167005e19ac08681dd0c8e043c08e822f096e184c1648271019202bc3168015012d03260b2816102c613ac06484f28593059c0b28161028e0dac31680790cc509c60b386710c8e0eb40b083bb02c619cc18082ed0a5e03242b4411d82ce05940b1801b004a184c0768670821f059c323816502c2013413a81470c590436017816702be05840b1866b03ba043408e80c90a36043c296411d82ce0eb40b0826f0766099c0b185670cfa100c2118433081215ba086c26f04ce031c21a811c818f059c33581dd04460744245816502be0b24220801104e20404333402f82ce057c0b0816304fe031c32382b90ad61694298866b05e2088c0e8848b021a1104164802f0022184a086c167023a0434062866285e3057c2d281610ad6059c2f2810f821e198c06282eb80c2049a164c26f04ce217c11542b982ce09e60ee866a818f059c046827904ea19cc0b18165018e03b4309801b045e0d6c0678674845f059c0398223045e19aa13cc16702ca05840a382790c590a361b58069025109e60b3827f015e09e2063c1670ce202341d681610776058c339830105da15042c480c70bd509fe0b2816102c6141c27c80c709dd09e625b861284eb059c32380550ce509c60b3801f004e184a12dc1df0b49090e0b28161001a021a021c15f02c2010a0fdc2cb0989066e1df86e68107057c0b0826f04ce0c8c041419782be05840cb41678186057c0b0826f04ce059c039822b032f019c09441678186057c0b1832301e904760af816104de099c0258159010503ce139826f04ee099c35382250cfd03360ec864a819709cc0b0827702c605d40c08197086d029e18284bc812f0a9c146407982ca0584057813309e501de36481dd0de1010e03081288073010c37280390dcd010e17682f10ddd00de01b86ae80730bac1778656806f0f2436a4031859606ac18e803101860694020827f076e09cc1dd827704ce00e40cb81ff006e185c332869500861a4c0f880ef056a1a6414f850a806f09dc139819702ca09bc0f080790c26199c2cb866b057201dc0ec80370a0501e6139826f03c209cc13381ff02be058403c861d0c3603140ec81f1004e185441e85a1021a) (ReplayFast.packedGroup 6 0x1d5c02b8766803f007c011c02701bd007e011874d003e1c02011c02300420382001c01b0005038600d870e81bf008400e870281bb015400d82a28007000c220847b038103661af802a8053064c0c8802880ef030c03b40d780ae0dba021c0430015034e0b8876881a3076424c40cd82d6210a055c15d040d0276029809c80030a9c00040a98152054405540cb889a0ea424781d703f1032621f83f2818f0b3c015409f85ea12fa049c33d066600aa03ec2bf095a12c422284890241000614c8001052d01960ed84988023063c008405f80aa0722022c06507f1005611d805e802305e41598011096e09ec00a80450636002c04f807d012502f61cc8380815f04c4094823f027d029e17782cd10c5020e0948083025d026e03381a1033e08a411381b50051025e3d3833f1039024e0e380bc811f0e4c182408d845609440cf408b85de0154238408786660a240438293051e0014163825e810f131c19440859092164c10f834f0941020e129815480f7018c0a68149014a068c11e822a80ef167c19f82fb05f20ca40ad805880e70f0c3d5407181ee054a000c39505160c440004047801a01bc0ca804700f601b61588044800300041a5405f8002037a02cc00107fd013e0008134808700041ce40418002055a01cc001025900de000830a8067000412440318002048a017c001022500b600081188057000413e4029800207a200ac221030e03a410b8354802703d410b8108800300ac033802f002a004c1658001005200b421384b10882122c0188223006601043644033805603140cb835b005a0af2018c0590055005600a802a802700ac0af816100e2004a017c02b00ce00b4000815f02c200540628197024e0d6c111801300521104213802f091612c40188033006e01dc0e84037800200ac062819706b6004c014802d084e12c41224033802600b412286c8805f00ac062819706b6004c0338015005d00c6000802b018a065c1ad801302be05840338127044600b432886610466122c26b81d1081e03342098200805f0a4412b402d82b200ac0af8161009601b2009c02b002a000401680130dca195c0108055084e12c401c82be8027004c1d683bb014d00b6015806104ae004c250802b018a0c8c021402b875a09bc1d982670066004c0b08165028e00bc3218691009e00ac375802d00ca15fa017c02b078a066a016c643005a197a015c0130056001c0028083094100ae137826706ee004c250831f012d004e0098015002600ac1378267006200bc115807305820c8c14a402f802600ac01880ef005e00dc165829d0562017c2624049868e124c0734031810e01243758343002600ac01b803102ce0eb40b2815f077601ac13481010446103418385ca80930004017816502c600a421384a7010a022c14e8049031e0cb2045c03702ee00aa042c08b000200a401b802f0882122c042829f0c4e189430b849f0c39022e01783bb076e0ad401b8273080a021429a829f0a6d021e01b802b00021a1c014802f059605940b180870542063c0958048810f00dc343802f030602160008029006e07ec015402f82b2022c0394013805e02140ac8087011a00dc1d983bb00560b9406483b700260cd4165800102be058c19780fb04b2150c29081170cfd023630a80570c4502160098037005e00ac165808f05a501e600e813a802705841d983bb00560b94046805b010e02140b280370062139c009827304de0784000816702be099c0b180830d421b3c1018078811f00040b2815f004e007402f81010c3502361dd83b300560b941f8808b84de099c115405f80be0002017c3bb076600ac172803700ba00ba043c02b076e0eb40b2815f02c20eec1d982e503d600f400384e6810b04941f8402d8266000401083ef088a00b203cc1d901b500b60a0811b045a00b2037c00f0c81017e00e80210c2100d61ae8302805b00840a084da805700d4033802b04460162015c035005a00ac0ac801500021b240b2815f04361ad40808659004211042458041840e1bd2016c03500ce057c0b0802d02b201b2016c041000205940af805f005a18e410d81d30c6e122c0808441004218aa016c16502c200b202fc16502c200b4000863903ea190a020c03500ce016401b816502be05840b182cd00be02140f680790a2e147c276806f0a4e066402080930a5101e60b2815f059a017c0808001010e035c03c408782ca057c166805f020200040b084ff0a9601bc020802100f3019c2658078808305940af810100ce00040b0865103a6122c2578479057a18441ad8189008204a2042c16502be00d401b82cd00be019c02c800102c2021404580d909fe152c03780870b39022e0b2816102c6145c276806f0a4e021e0cc817c80f3000403c8651099a12c202fc06702ce09cc13381ff00be00043558079004e2102042c0670002057c0b185a90a72035c21e848100f301e415e405f8002057c0b1805f00f20af4258842701ba038428f407982be0584038c35b00db0314094405f8002057c0b181d30b5214e424580d7088101660af8161090500de36c83bf0dbd00d600083ad02ca057c13783b304ce08ac039835b06da085411b82e7036600d436186850dc608941d88653020203bc01b403584ce09bc11583ad076601cc1b6823703660854173800102ca057c01a8683068e194408080ef034d)))) (q (q (ReplayFast.packedGroup 6 0x30c000807900e20084220807f10620894025c1d90129002e000800b071a019c025800100e6044c3d340738002044c039404b800201c4025800100421104154882f077e20a203bc0010d52030c03b807987461e9203bc6a907a20284000832505360b9c0388347036600fa039c3bf0f4901c63bc8065877e1dea02ac33f02850006000824f024e01c4039800100ca015411881d50436088c0d581a1000a05ca039c11500010196093806500e30004037c3c700e50196000806f078e092c013806480df07c408a406580aa0f0c023c809106601943ed402d86ae01c2011c2630059000615b80790002007e1c880468003008c03c801f00021f82011c023003e0adc07f878e804701e41c88023003e01e403e804107421cda00fc07907220adc00f8047843a143401480f110c100a6286818b02f209541018213035605ba00fc079008e007c15b80ff00021e4200fc0790722011c0378029024e007a037c2b700a20154395874d0182037a014c3ef0912109c258804700f200a4020806f0e561db404d875680df109c25384b10082022c03787970e7a0974166847680df0c6417382ef10c21e4a014c067035606b40d08223045207440ea802902dd011e02380790722008c03e807700021fa43b280f70f69011e06a807900fa011c0d5806f003e0fbc244842709620d0403c80410116024c3b6872b01370b3406b4093812603dc3fd409383ea081c04e82230339022e1d0873080fb012c028805506f1011e03c80c500fa003c023800a80fb035400f807787de12240d580670342088c10381d103ba1fe2034c07710c10186198809280af0dac034403d8412032a00cc13d00f20adc00c80a1076a08941ae808b1086122c24384af09aa104401e831907d21e4a01ec057007a0b9c1de84790e3a0efc38f403d80ae01f200cc3b50256217c10280c50116026c19c833d072e02fc1b081e7003220e41de82e7007a1f9c39d82cd00a20cbc08b82ba807b076c0fa849f0bc6178424283f7080e032200cc3af03b6018405d8019007a04dc09782231086033424581a5094a029414e80ab0a7e1f9a055c1f5077e14ac07d871c814b0a5c052819e8137076c062806102860a6c14c831305fa0ab401583610652079c081838701b604bc05282230232067a042c22508760c6203cc2b700f202142508079856e01e419f80c3024901e603c82b70136028411c813d07ae089401a812a813708e403383b507ae04ac01080550202022e07587f880ff07d401080d080f30adc07e821d056e01fc050810700f2022c3ae874b0ec61d843af822506ba02aa045c079043a04c4087809b06ba04a40458225006a1e2c067870c8137026c3ef407980ae08740918131021e01e43b987850eaa1c2c3c181f5003a019203cc057061e089409d812d077e1c2403c8780825b1c1c03c877c8247015c10e8131021e05240918145025a00840a3c3cd041905161be880a8247015c1ae808b044a00d40a3871500061ea2045c35d00ae048c0a28035011611d411182cd07e21cfa0a4c05702521c843ff80031031051e1df80cf0e2d05163ce83bf0f3504a61ae8129044a00d438980cf0f3d04a63fe808b0f3103de112803480ff0adc033807f00b5026e1df87dc80b7087402d407f818a019c005833f05360c4c0fe8305011e026c0a5812900fe03da02dc13106c6043c062800b00b60cf41b380ae80b700ac02d8018827f0cfc092c125053504f615787fa82771d441df8752825704ac3c941258626049209ac0af060904c62028219031904b638c80030f5d04ae1df8794824f0cfc189886101860cfc15b84a1024b0c1404780ae8247048c38280210e21048e00d801d0e9d021625e833d060a0c54042405b80b603141d2813706c2020a090c2f7097d047606187a0817f0cf405f4119834a03360ed80cc822f12a41424115878e0f0c404410980ae014c18441018882122c0ed81a9108503f604284a1097a0c541b4400383b6000a050c0a101f303e407e409588fe122c04a40f9877e0f143df40a186920b7408080f90f9a1ef40ed81050eb6015405081ed022604243c44113843a041e19f88610286102c00940a181f21f343de81db020a1d6c02a817b014208840bf8789020e1c6a087c18f07a9040616e834901f204141df87c70f761d640ed805502021eec3c3810d83ea042601084988203041407fc21d067e2184050814301e303c400940fd8f820f043e440bf80560aac01b40a18142218405f833f07321392050c86100f602fa01bc037053101b60ed80fc808f003c0ca83bd008e133c03680a1039500de01b82968003005c00040f981f21f1207ec18103e205a207cc3bf0f8503de19f80c3065103d6194836b0119038e028821a806f0ce401b407180e203d2063c1ab074d004e19f80c30025027e13681ba810f027c04340bf8186213204fc331054a0a22043c09f017e036417c80868027004c07c40ab883602aa057c0e3065101a616c8069018a02ba056c0ad067a0ce406382f50526024c14440ad897e0cf419c80c7015902fe04f80ad81b20b0a054c0a9017e151413280ac818f0b5406340ef81da038407782c481e708541d580ef85ea0362043c087005503661b280d881db0b6c168802a81d303a41e383c30e9103a639d83bf0e71017602e868e801b00342fa40e18b3e0b1c16d802a81bf) (q (ReplayFast.packedGroup 5 0xf6440440018002001400f833a800b001400380fd0009001e056808705320a6c17c8030800b002c187800b001200040028007100a00ec3cd4007801a0014005800900760c32002c00b001200bc08a8007000a000440280d50fc6006c01087ba805f0024006800b0786001c00280d5003601f41c2402180ee07ca006c0010716002e0048001001600343bc802100761d42010c00d0016034c004800b001a0354002875f00b61dfc0fa80d500021de401781b70efa076c2328169034a05fc134817b045609ac101400d801600240038005000200343eb87db004200ec3c5402180021f5c3ee80d506b2006c3d8400d801600240038021007a003401d8370801b00240058021000a001c01e804900761e4c006801b86d60b5c01c859f05f200ca006c007000a1e1c02982250096006c38a800d0e5e0764099809508a200bc0f981cd0272046c051809109e5012601d87ac807b000409f87a48043002c0048007000a0354010803d009207c41e3883707961f241c0836b05ae0be40418081009e011a024c00b007a00240248007000a008406a88370fea01e43e4836b05ae00e441982f90552020c2208081009f01343a440498012002c01e802101aa01241ac8007000a013c3db836b05ae07cc17c80830fe60204080804d0e71013e002805b0f8e01d41cf81008093002400280d500161fdc024805b0f950126029810d03b620d201ec00106760024005800110560354002882d06b200f2005c00b004708740f980f305f203b2005c00b00020192005c0090016008c03883bf00761e32011c3c3000a01c406a83bf0fa200bc0f981b305ce0d1c02d87b280170f0c00480050016008a01dc007000a00b619f831304ba218417c806906d600b406c402380460024003800105220efc3d380970626218401d81348047002400380010042008c19d83bf00920134029873b0f72013c1b5833906a60ca2024c00502021fe2019c0830712016401583390651008e06a8009000a008c1df805b03e60bd401781b305ce0d1c01080050f9a04040268735043a03640194023801203540028023007b016c050403b86460a6c189808e80470024002800100760cdc14d82e7004500ee0108053028216e402480e70682129c17382f305d207b40fa81ef08ae119c14b817b02fa205c37b86f301ca0a740bf803b03660a0c140883f0e4e02641ba8345016600f203ec02f03e606cc173834706a1002e10e80ef05f200e2004c00b0162002401c821d064e0be407040798042014c025c2250882012a03bc287005d01ce112859a8017000419d800100161f5c038c00106e5002e0008077001603140508109071a) (ReplayFast.packedGroup 4 0x76000800705bd006e3a08019877e1d1200bc723077e1c92006c00d101d003e00783c107c5003e007880080270f141f6400f878a2022006c3bf1025002603380010011002e1e78459023d001e1e08006801303141b5838105ae167c18380bd072a015c0574007878a1f6a002c4af038500060038001000a05b4430807b0025001e02a8005800a00240038105000100261e38005000204141c74005801600140378023000205d402080c701d2088c071833a800b002c037800b0002018c004817506760014005800d07860ee4394806d10650036002800b004e07c40ba800d078603a40288046801700140008063001604143ca80410086002439d800f002e1fc4028871f0fce007416682d30ff100161e380050002041425c4005878e0004011800b020a00041c88041018e088c10383bf09161fbc38e80050e71002e0058001020a008c00c833a8013000417d838100110036000821d056202d441c400b8002048415384a100c20a24170803680130b14022859505a20d9406c80a9067202e2002c05108f10006000806b001a002c0048349000201ac002836b05ae03141c0859f05f2020c1c481ab005606b4134833906a603d2005c00100d6002c006c0c30059002e0028001021600240d5806b07ba09a4128809f011900260148004800f))) (q (q (ReplayFast.packedGroup 3 0x7c05080c500ce12ac006402980520f7c0628067103e12ac40881d90e86001600280a6805300a4050400b80161d0408e805c80570bbc13080848053207c00fc35d00be12b42448072803700844138823003602841ef80c500ce1d1c2558815065e007a00dc82305de004440a81c50e8e017401f80c303660d1c3d140178002006c06e80168037000c0008020800700040448003069a088412a81ed002200041f381db08ca0694134800904560904006832f039d000e00180010035000e000804d002e000c1f34027888220f4245820e8047000416f401f859a045c053401d803e0dfc00e402180260faa00fc001001d) (ReplayFast.packedGroup 2 0x51c0094005800600240058004801b0844001400b80a60a4407c400583b20094013400380460004007800100061dd41df87768007000400180170042006c01481db001a0014197800b01420f7c3a082cd037a0a12005c22506ba00d40054005801a00a40ed8005005602841ef8018801b0034008880e801b)) (q (ReplayFast.packedGroup 1 0x140038002800b06e40024007831604440d580b70a1a00540b74005800a1fac1e287f4800b0f041f24003803a000c003800d00060e0c0028003004a) (ReplayFast.packedGroup 0 0x2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13443 : (runProg 6 (evenMask 217) (s13443,get4 s13443 0) p13443).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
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
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h9 h10 h50 h51 h57 h67 h74 h85 h89 h105 h116 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u114 := (R u118 (R u116 (R u113 Z2549 113) 116) 118)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u118 (R u113 (R u85 Z2714 85) 113) 118)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have u121 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115) u117 117)
  have u122 := (R u121 (R u113 (R u105 Z2927 105) 113) 121)
  have u123 := (R u121 (R u113 (R u105 Z2933 105) 113) 121)
  have u125 := (R u121 (R u113 (R u105 Z2936 105) 113) 121)
  have good : Claims4 f s13443 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z7701 u89 89) u119 119),(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1408 u89 89) u123 123),(R Z3077 u52 52),Z5849⟩,⟨Z291,(R (R (R Z1735 u2 2) u33 33) u50 50),Z3496,Z6298⟩,⟨Z590,Z2025,Z4779,Z6732⟩,⟨Z992,(R u112 Z2376 112),Z5147,(R (R Z7170 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z7792 u119 119) u123 123),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u96 Z1458 96),Z3234,Z5994⟩,⟨Z330,Z1831,Z3632,(R Z6390 u122 122)⟩,⟨(R Z644 u9 9),(R u105 Z2116 105),Z4930,(R Z6847 u125 125)⟩,⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),(R u48 Z2468 48),Z5235,(R Z7366 u119 119)⟩⟩,⟨⟨(R Z188 u67 67),(R u96 Z1549 96),Z3325,(R Z6092 u122 122)⟩,⟨(R u65 Z443 65),Z1899,Z3823,(R Z6444 u123 123)⟩,⟨Z735,(R u48 Z2248 48),Z5029,(R Z7005 u119 119)⟩,⟨(R u32 Z1218 32),(R u51 (R u49 Z2587 49) 51),Z5298,(R Z7459 u123 123)⟩⟩,⟨⟨(R u65 Z231 65),(R u32 Z1642 32),Z3412,(R Z6166 u125 125)⟩,⟨Z529,(R u118 Z1967 118),Z3878,(R Z6564 u123 123)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u105 Z2328 105),Z5100,(R Z7093 u123 123)⟩,⟨(R (R Z1354 u74 74) u89 89),(R u118 (R (R Z2782 u114 114) u117 117) 118),Z5593,(R Z7578 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z7728 u89 89) u119 119) u123 123),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u32 Z1414 32),Z3109,Z5879⟩,⟨Z297,(R (R Z1759 u97 97) u114 114),Z3559,Z6318⟩,⟨(R Z617 u74 74),(R Z2029 u119 119),Z4832,(R Z6746 u123 123)⟩,⟨Z1018,(R u112 Z2389 112),Z5165,(R Z7305 u123 123)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z7812 u119 119) u122 122),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1506 85),(R u48 (R u32 Z3274 32) 48),(R Z6026 u125 125)⟩,⟨(R Z348 u67 67),Z1848,Z3661,(R Z6400 u125 125)⟩,⟨Z666,(R u105 (R Z2131 u97 97) 105),Z4970,(R (R Z6879 u119 119) u123 123)⟩,⟨(R u85 Z1127 85),(R u112 Z2474 112),Z5249,(R (R Z7392 u119 119) u122 122)⟩⟩,⟨⟨(R Z192 u67 67),(R u32 Z1575 32),Z3331,Z6110⟩,⟨(R u10 Z472 10),(R (R Z1923 u97 97) u117 117),Z3854,(R Z6502 u89 89)⟩,⟨Z761,(R u48 Z2261 48),Z5062,(R (R Z7032 u119 119) u123 123)⟩,⟨(R u96 Z1238 96),(R u51 (R u49 Z2591 49) 51),Z5306,(R (R Z7484 u119 119) u123 123)⟩⟩,⟨⟨(R u65 Z238 65),(R u96 Z1647 96),Z3427,Z6244⟩,⟨Z541,Z1987,Z4733,(R Z6588 u119 119)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z2336,Z5119,(R Z7103 u119 119)⟩,⟨(R (R (R Z1358 u74 74) u89 89) u122 122),(R u51 Z2804 51),Z5618,(R Z7596 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z7738 u122 122),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u32 Z1432 32),(R (R Z3131 u53 53) u57 57),Z5958⟩,⟨Z305,Z1765,Z3579,(R Z6342 u123 123)⟩,⟨Z622,(R u112 Z2058 112),Z4905,(R Z6768 u89 89)⟩,⟨(R u116 Z1028 116),(R u112 Z2428 112),Z5184,Z7322⟩⟩,⟨⟨⟨Z148,(R (R Z7817 u123 123) u125 125),Z148,Z148⟩,(R u32 Z1523 32),(R u112 (R u96 Z3300 96) 112),Z6042⟩,⟨Z356,(R u116 Z1854 116),Z3670,Z6412⟩,⟨Z670,(R u105 Z2164 105),Z4984,Z6933⟩,⟨(R u118 Z1140 118),(R u112 Z2479 112),Z5263,(R Z7407 u119 119)⟩⟩,⟨⟨(R u1 Z201 1),(R u96 Z1600 96),Z3375,(R Z6126 u89 89)⟩,⟨(R u10 (R (R Z483 u2 2) u9 9) 10),(R u118 Z1953 118),Z3866,(R (R Z6524 u89 89) u122 122)⟩,⟨Z773,(R u112 Z2275 112),Z5070,(R Z7064 u119 119)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R u116 (R (R Z2676 u114 114) u115 115) 116),Z5414,(R Z7499 u123 123)⟩⟩,⟨⟨Z262,(R u96 Z1651 96),Z3445,Z6258⟩,⟨Z557,Z1996,Z4751,(R Z6618 u122 122)⟩,⟨(R (R Z932 u81 81) u114 114),(R u48 Z2351 48),Z5133,(R (R Z7126 u89 89) u123 123)⟩,⟨Z1374,Z2959,Z5692,(R Z7610 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),(R (R Z7767 u122 122) u125 125),(R Z87 u74 74),(R Z87 u74 74)⟩,(R u96 Z1446 96),(R (R Z3207 u122 122) u125 125),Z5976⟩,⟨Z321,(R (R (R Z1815 u67 67) u97 97) u115 115),Z3617,Z6366⟩,⟨Z634,(R u112 Z2067 112),Z4916,(R Z6778 u125 125)⟩,⟨(R u85 Z1070 85),(R u112 Z2436 112),Z5203,(R Z7343 u89 89)⟩⟩,⟨⟨Z160,(R u32 Z1535 32),Z3317,(R Z6058 u89 89)⟩,⟨Z379,(R (R Z1892 u33 33) u53 53),Z3761,(R Z6436 u119 119)⟩,⟨(R Z718 u74 74),(R u105 Z2217 105),Z4993,(R Z6967 u119 119)⟩,⟨(R u85 Z1186 85),(R u112 Z2484 112),Z5267,(R Z7421 u123 123)⟩⟩,⟨⟨(R u65 Z221 65),(R u96 Z1606 96),Z3385,Z6138⟩,⟨Z518,Z1957,Z3872,(R Z6554 u119 119)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u112 Z2287 112),Z5077,(R Z7078 u119 119)⟩,⟨(R u10 Z1315 10),(R u118 Z2775 118),Z5574,(R Z7544 u123 123)⟩⟩,⟨⟨(R Z272 u2 2),(R u96 Z1656 96),Z3462,(R Z6284 u122 122)⟩,⟨(R Z564 u67 67),Z2014,Z4761,(R Z6626 u125 125)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R u48 Z2362 48),Z5143,(R Z7148 u119 119)⟩,⟨Z1382,Z3005,Z5744,(R (R Z7630 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R Z7703 u89 89) u123 123),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,(R (R Z1409 u89 89) u123 123),(R Z3078 u52 52),Z5859⟩,⟨Z292,(R (R (R Z1736 u2 2) u33 33) u50 50),Z3528,(R Z6306 u89 89)⟩,⟨(R Z613 u74 74),(R Z2026 u119 119),Z4786,Z6735⟩,⟨Z1001,(R u112 Z2377 112),Z5152,(R (R Z7171 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z7793 u119 119) u125 125),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1466,(R (R (R Z3258 u119 119) u123 123) u125 125),Z5998⟩,⟨Z336,Z1845,Z3635,(R Z6392 u122 122)⟩,⟨Z654,(R u121 (R u105 Z2121 105) 121),Z4932,(R Z6852 u119 119)⟩,⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),(R u48 Z2471 48),Z5239,(R Z7369 u125 125)⟩⟩,⟨⟨(R Z189 u67 67),(R u96 Z1556 96),Z3326,(R Z6094 u123 123)⟩,⟨(R u105 (R u65 Z447 65) 105),(R (R Z1918 u97 97) u117 117),Z3829,(R Z6494 u89 89)⟩,⟨Z736,(R u48 Z2253 48),Z5037,(R Z7006 u122 122)⟩,⟨(R u32 Z1221 32),(R u51 (R u49 Z2588 49) 51),Z5303,(R Z7464 u119 119)⟩⟩,⟨⟨(R u85 (R u65 Z232 65) 85),(R u96 Z1644 96),Z3418,Z6234⟩,⟨Z531,(R u118 Z1969 118),Z3879,(R Z6566 u125 125)⟩,⟨(R u112 (R u96 Z822 96) 112),Z2330,Z5110,(R Z7094 u125 125)⟩,⟨(R (R Z1355 u89 89) u122 122),(R u118 (R (R Z2785 u114 114) u117 117) 118),Z5597,(R (R Z7584 u89 89) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R Z7729 u89 89) u119 119) u125 125),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,(R u32 Z1419 32),Z3115,Z5891⟩,⟨Z299,(R (R Z1761 u97 97) u114 114),Z3560,(R Z6334 u119 119)⟩,⟨Z618,(R u48 Z2045 48),Z4839,(R Z6747 u125 125)⟩,⟨(R u116 Z1019 116),(R u48 Z2404 48),Z5167,(R Z7316 u119 119)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z7813 u119 119) u123 123),(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1515 u89 89) u125 125),(R u48 (R u32 Z3280 32) 48),Z6030⟩,⟨(R Z349 u67 67),(R u116 Z1850 116),Z3665,(R Z6406 u89 89)⟩,⟨Z667,Z2136,Z4979,Z6888⟩,⟨(R u118 (R u85 Z1128 85) 118),(R u112 Z2475 112),Z5253,(R (R Z7393 u119 119) u123 123)⟩⟩,⟨⟨Z194,(R u32 Z1576 32),Z3335,Z6114⟩,⟨(R u10 Z475 10),Z1924,Z3859,(R (R Z6518 u89 89) u119 119)⟩,⟨Z763,(R u112 Z2269 112),Z5064,Z7054⟩,⟨(R u96 Z1247 96),(R u116 Z2672 116),Z5309,(R (R Z7485 u119 119) u125 125)⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),(R u96 Z1648 96),Z3433,(R Z6250 u89 89)⟩,⟨Z542,Z1989,Z4738,(R Z6594 u123 123)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R u105 Z2339 105),Z5120,(R Z7105 u123 123)⟩,⟨(R (R Z1359 u74 74) u122 122),(R u51 Z2805 51),Z5625,(R Z7601 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z7739 u123 123),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u96 Z1440 96),Z3158,Z5966⟩,⟨Z308,Z1796,Z3613,Z6350⟩,⟨Z628,(R u112 Z2061 112),Z4908,Z6769⟩,⟨(R u116 Z1030 116),(R u112 Z2429 112),Z5185,(R Z7328 u119 119)⟩⟩,⟨⟨⟨Z150,(R (R (R Z7849 u119 119) u122 122) u123 123),Z150,Z150⟩,(R u32 Z1532 32),(R u112 (R u96 Z3306 96) 112),Z6046⟩,⟨Z359,(R u116 Z1860 116),Z3756,Z6414⟩,⟨(R u10 Z676 10),(R u105 Z2167 105),Z4985,(R Z6942 u119 119)⟩,⟨Z1148,(R u112 Z2480 112),Z5264,(R Z7409 u123 123)⟩⟩,⟨⟨(R u1 Z205 1),(R u96 Z1601 96),Z3376,Z6130⟩,⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z1954,Z3868,(R (R Z6528 u89 89) u123 123)⟩,⟨Z774,(R u112 Z2279 112),Z5071,(R Z7066 u123 123)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R u116 (R (R Z2677 u114 114) u115 115) 116),Z5526,(R Z7535 u119 119)⟩⟩,⟨⟨Z263,(R u96 Z1653 96),Z3446,Z6262⟩,⟨(R Z559 u67 67),Z1997,Z4755,(R Z6621 u123 123)⟩,⟨(R (R Z934 u81 81) u114 114),(R u48 Z2352 48),Z5137,(R (R Z7127 u89 89) u125 125)⟩,⟨Z1375,(R (R Z2968 u50 50) u57 57),Z5706,(R (R Z7627 u119 119) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z7772 u119 119),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u96 Z1450 96),Z3222,Z5978⟩,⟨Z323,(R (R (R Z1817 u67 67) u97 97) u115 115),Z3618,Z6370⟩,⟨(R Z639 u9 9),(R u112 Z2071 112),Z4924,(R Z6791 u123 123)⟩,⟨(R u85 Z1076 85),(R u48 Z2456 48),Z5211,(R (R Z7349 u89 89) u119 119)⟩⟩,⟨⟨Z183,(R u96 Z1546 96),Z3319,Z6064⟩,⟨Z380,(R (R Z1894 u33 33) u53 53),Z3762,(R Z6438 u122 122)⟩,⟨(R Z720 u74 74),Z2224,Z5001,(R Z6969 u123 123)⟩,⟨(R Z1199 u119 119),(R u112 Z2485 112),Z5272,(R (R Z7440 u89 89) u119 119)⟩⟩,⟨⟨(R u65 Z225 65),(R u32 Z1629 32),Z3395,(R Z6154 u119 119)⟩,⟨Z519,(R u118 Z1958 118),Z3874,(R Z6556 u119 119)⟩,⟨(R u48 (R u32 Z796 32) 48),Z2295,Z5083,(R Z7080 u123 123)⟩,⟨Z1316,(R u118 Z2776 118),Z5576,(R (R Z7562 u119 119) u123 123)⟩⟩,⟨⟨Z276,(R u96 Z1657 96),Z3488,(R Z6288 u123 123)⟩,⟨(R u10 Z567 10),Z2016,Z4763,(R (R Z6692 u119 119) u122 122)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R u48 Z2363 48),Z5144,(R Z7150 u123 123)⟩,⟨Z1385,Z3006,Z5745,(R (R Z7632 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7708 u89 89) u119 119),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R Z1410 u89 89) u123 123),(R (R Z3101 u122 122) u123 123),Z5870⟩,⟨Z294,(R (R (R Z1737 u2 2) u33 33) u50 50),Z3553,Z6310⟩,⟨(R Z614 u74 74),(R Z2027 u119 119),Z4830,(R Z6737 u89 89)⟩,⟨Z1003,(R u112 Z2385 112),Z5158,(R (R Z7172 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z7794 u122 122) u123 123),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1485,(R (R Z3260 u123 123) u125 125),(R Z6018 u122 122)⟩,⟨Z346,Z1846,Z3639,(R Z6396 u123 123)⟩,⟨Z663,(R u121 (R u105 Z2125 105) 121),Z4939,(R Z6854 u123 123)⟩,⟨Z1095,(R u112 Z2472 112),Z5240,(R Z7373 u119 119)⟩⟩,⟨⟨(R Z190 u67 67),(R u96 Z1559 96),Z3327,(R Z6098 u125 125)⟩,⟨(R u105 (R u65 Z450 65) 105),(R (R Z1920 u97 97) u117 117),Z3830,(R Z6496 u89 89)⟩,⟨Z739,(R u48 Z2255 48),Z5053,(R Z7007 u123 123)⟩,⟨(R u96 Z1232 96),(R u51 (R u49 Z2589 49) 51),Z5304,(R Z7466 u123 123)⟩⟩,⟨⟨(R u65 Z233 65),(R u96 Z1645 96),Z3420,Z6238⟩,⟨(R Z534 u9 9),Z1972,Z3880,Z6570⟩,⟨(R u112 (R u96 Z823 96) 112),(R u105 Z2332 105),Z5115,Z7097⟩,⟨(R (R (R Z1356 u74 74) u89 89) u122 122),(R u51 Z2792 51),Z5601,(R (R Z7586 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R (R Z7732 u89 89) u123 123) u125 125),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u32 Z1426 32),Z3121,Z5923⟩,⟨Z300,(R (R Z1762 u97 97) u114 114),Z3561,(R Z6338 u122 122)⟩,⟨Z620,(R u48 Z2048 48),Z4900,Z6765⟩,⟨(R u116 Z1024 116),(R u48 Z2405 48),Z5173,(R Z7318 u123 123)⟩⟩,⟨⟨⟨Z141,(R (R Z7814 u119 119) u125 125),Z141,Z141⟩,(R u32 Z1521 32),(R u48 (R u32 Z3283 32) 48),Z6038⟩,⟨(R Z352 u67 67),(R u116 Z1852 116),Z3666,(R Z6408 u89 89)⟩,⟨Z668,(R u10 Z2154 10),Z4980,Z6893⟩,⟨(R u118 (R u85 Z1130 85) 118),(R u112 Z2476 112),Z5259,(R (R Z7394 u119 119) u125 125)⟩⟩,⟨⟨(R u1 Z195 1),(R u32 Z1578 32),Z3337,Z6116⟩,⟨(R u10 Z478 10),Z1931,Z3861,(R (R Z6520 u89 89) u119 119)⟩,⟨Z767,(R u112 Z2273 112),Z5068,Z7055⟩,⟨(R (R Z1275 u9 9) u17 17),(R u116 Z2673 116),Z5345,(R (R Z7486 u122 122) u123 123)⟩⟩,⟨⟨Z247,(R u96 Z1649 96),Z3434,(R Z6252 u89 89)⟩,⟨Z545,Z1990,Z4742,(R Z6596 u123 123)⟩,⟨Z920,(R Z2345 u125 125),Z5125,(R Z7106 u125 125)⟩,⟨Z1360,(R Z2864 u54 54),Z5636,(R Z7603 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z7740 u125 125),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u96 Z1444 96),(R Z3182 u54 54),Z5970⟩,⟨Z309,(R (R Z1812 u97 97) u115 115),Z3615,(R Z6358 u89 89)⟩,⟨Z632,(R u112 Z2064 112),Z4910,(R Z6775 u119 119)⟩,⟨(R u116 Z1031 116),(R u112 Z2432 112),Z5186,(R Z7330 u123 123)⟩⟩,⟨⟨⟨Z158,(R (R (R Z7850 u119 119) u122 122) u125 125),Z158,Z158⟩,(R u32 Z1533 32),(R u112 (R u96 Z3309 96) 112),Z6048⟩,⟨Z377,Z1866,Z3758,Z6418⟩,⟨Z680,(R (R Z2188 u74 74) u122 122),Z4989,(R Z6944 u123 123)⟩,⟨(R u85 Z1175 85),(R u112 Z2482 112),Z5265,Z7413⟩⟩,⟨⟨(R u1 Z207 1),(R u96 Z1603 96),Z3378,Z6132⟩,⟨Z512,Z1955,Z3869,Z6534⟩,⟨Z775,(R u112 Z2281 112),Z5072,(R Z7067 u125 125)⟩,⟨Z1307,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z5528,(R Z7537 u123 123)⟩⟩,⟨⟨(R Z269 u2 2),(R u96 Z1654 96),Z3447,(R Z6278 u119 119)⟩,⟨(R Z560 u67 67),Z2004,Z4757,(R Z6622 u123 123)⟩,⟨Z936,(R u48 Z2359 48),Z5138,(R Z7141 u119 119)⟩,⟨Z1376,(R (R Z2970 u50 50) u57 57),Z5707,(R (R Z7628 u119 119) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z7774 u123 123),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u96 Z1456 96),Z3225,(R Z5986 u89 89)⟩,⟨Z326,Z1818,Z3619,(R Z6386 u119 119)⟩,⟨(R Z640 u9 9),(R u112 Z2076 112),Z4926,(R Z6814 u119 119)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R u48 Z2457 48),Z5213,(R (R Z7351 u89 89) u123 123)⟩⟩,⟨⟨Z186,(R u96 Z1547 96),Z3321,Z6066⟩,⟨Z403,(R (R Z1896 u33 33) u53 53),Z3763,(R Z6440 u122 122)⟩,⟨Z721,(R u105 Z2226 105),Z5007,(R Z6970 u125 125)⟩,⟨(R u32 Z1209 32),(R u112 Z2487 112),Z5280,(R (R Z7442 u89 89) u123 123)⟩⟩,⟨⟨(R u85 (R u65 Z226 65) 85),(R u32 Z1633 32),Z3397,(R Z6158 u122 122)⟩,⟨Z520,Z1959,Z3875,(R Z6560 u122 122)⟩,⟨(R u48 (R u32 Z797 32) 48),Z2315,Z5091,(R Z7084 u89 89)⟩,⟨(R u10 Z1317 10),(R u118 Z2780 118),Z5585,(R (R Z7563 u119 119) u125 125)⟩⟩,⟨⟨Z277,(R u96 Z1658 96),Z3493,(R Z6290 u125 125)⟩,⟨(R u10 Z579 10),Z2021,Z4773,(R (R Z6696 u119 119) u123 123)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R u48 Z2364 48),Z5145,(R (R Z7167 u119 119) u122 122)⟩,⟨Z1394,Z3009,Z5746,(R (R Z7693 u89 89) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7710 u89 89) u123 123),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1412 u89 89) u123 123),Z3108,Z5871⟩,⟨Z295,Z1749,Z3557,Z6314⟩,⟨Z616,(R Z2028 u119 119),Z4831,(R Z6744 u119 119)⟩,⟨Z1016,(R u112 Z2387 112),Z5160,(R Z7303 u119 119)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z7795 u122 122) u125 125),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1500 85),Z3264,(R Z6022 u123 123)⟩,⟨(R Z347 u67 67),(R u116 Z1847 116),Z3641,(R Z6398 u125 125)⟩,⟨Z665,(R u121 (R u105 Z2128 105) 121),Z4957,(R Z6861 u123 123)⟩,⟨(R (R Z1119 u21 21) u54 54),(R u112 Z2473 112),Z5241,(R Z7375 u123 123)⟩⟩,⟨⟨(R Z191 u67 67),(R u32 Z1573 32),Z3328,Z6106⟩,⟨(R u10 Z471 10),(R (R Z1922 u97 97) u117 117),Z3842,(R Z6498 u89 89)⟩,⟨Z749,(R u48 Z2259 48),Z5058,(R Z7008 u125 125)⟩,⟨(R u96 Z1235 96),(R u51 (R u49 Z2590 49) 51),Z5305,(R (R Z7483 u119 119) u122 122)⟩⟩,⟨⟨(R u85 (R u65 Z237 65) 85),(R u96 Z1646 96),Z3424,Z6242⟩,⟨(R Z538 u9 9),Z1977,Z3881,(R Z6586 u119 119)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u105 Z2334 105),Z5116,Z7099⟩,⟨(R (R (R Z1357 u74 74) u89 89) u122 122),(R u51 Z2794 51),Z5603,(R Z7595 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z7737 u119 119),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u32 Z1430 32),(R (R Z3130 u53 53) u57 57),Z5956⟩,⟨Z302,(R (R Z1763 u97 97) u114 114),Z3578,(R Z6340 u122 122)⟩,⟨Z621,(R u48 Z2050 48),Z4904,Z6766⟩,⟨(R u116 Z1025 116),(R u48 Z2407 48),Z5183,(R Z7321 u89 89)⟩⟩,⟨⟨⟨Z146,(R (R Z7815 u122 122) u123 123),Z146,Z146⟩,(R u32 Z1522 32),(R u48 (R u32 Z3284 32) 48),Z6040⟩,⟨Z354,Z1853,Z3668,Z6410⟩,⟨Z669,(R u10 Z2156 10),Z4983,(R Z6928 u119 119)⟩,⟨(R u118 (R u85 Z1131 85) 118),(R u112 Z2478 112),Z5261,(R (R Z7396 u122 122) u125 125)⟩⟩,⟨⟨(R u1 Z199 1),(R u96 Z1599 96),Z3339,Z6118⟩,⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z1951,Z3864,(R (R Z6522 u89 89) u122 122)⟩,⟨Z772,(R u112 Z2274 112),Z5069,(R Z7057 u89 89)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R u116 (R (R Z2675 u114 114) u115 115) 116),Z5353,(R Z7497 u119 119)⟩⟩,⟨⟨Z261,(R u96 Z1650 96),Z3443,Z6254⟩,⟨Z548,Z1993,Z4744,(R Z6614 u119 119)⟩,⟨(R (R Z931 u81 81) u114 114),(R u48 Z2350 48),Z5126,(R (R Z7124 u89 89) u119 119)⟩,⟨Z1372,(R (R Z2866 u52 52) u54 54),Z5649,(R Z7608 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R Z7746 u123 123),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u96 Z1445 96),(R Z3184 u54 54),Z5974⟩,⟨Z318,(R (R (R Z1814 u67 67) u97 97) u115 115),Z3616,Z6364⟩,⟨Z633,(R u112 Z2065 112),Z4912,(R Z6777 u123 123)⟩,⟨Z1036,(R u112 Z2433 112),Z5189,(R Z7331 u125 125)⟩⟩,⟨⟨⟨Z159,(R (R (R Z7851 u119 119) u123 123) u125 125),Z159,Z159⟩,(R u32 Z1534 32),(R u112 (R u96 Z3310 96) 112),Z6050⟩,⟨Z378,Z1871,Z3760,(R Z6434 u119 119)⟩,⟨Z706,Z2189,Z4992,(R Z6960 u89 89)⟩,⟨(R u85 Z1185 85),(R u112 Z2483 112),Z5266,(R Z7419 u119 119)⟩⟩,⟨⟨(R u1 Z212 1),(R u96 Z1604 96),Z3384,Z6134⟩,⟨Z517,(R u118 Z1956 118),Z3871,Z6538⟩,⟨Z777,(R u112 Z2286 112),Z5075,Z7069⟩,⟨Z1312,(R u118 Z2774 118),Z5529,(R Z7542 u119 119)⟩⟩,⟨⟨(R Z270 u2 2),(R u96 Z1655 96),Z3449,(R Z6282 u122 122)⟩,⟨(R Z562 u67 67),Z2010,Z4760,(R Z6623 u123 123)⟩,⟨Z967,(R u48 Z2360 48),Z5139,(R Z7143 u123 123)⟩,⟨Z1380,(R u51 Z3004 51),Z5720,(R (R Z7629 u119 119) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z7791 u119 119) u122 122),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u96 Z1457 96),Z3226,Z5992⟩,⟨Z329,Z1822,Z3620,(R Z6388 u119 119)⟩,⟨(R Z643 u9 9),(R u105 Z2110 105),Z4928,(R Z6816 u123 123)⟩,⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),(R u48 Z2462 48),Z5217,(R Z7358 u119 119)⟩⟩,⟨⟨Z187,(R u96 Z1548 96),Z3323,Z6070⟩,⟨Z405,(R (R Z1897 u33 33) u53 53),Z3764,(R Z6442 u123 123)⟩,⟨(R Z723 u74 74),(R u105 Z2230 105),Z5022,(R (R Z6988 u89 89) u119 119)⟩,⟨(R u32 Z1215 32),(R u51 (R u49 Z2586 49) 51),Z5287,(R Z7457 u119 119)⟩⟩,⟨⟨(R u65 Z227 65),(R u32 Z1636 32),Z3399,(R Z6162 u123 123)⟩,⟨Z522,(R u118 Z1960 118),Z3876,(R Z6562 u123 123)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u105 Z2326 105),Z5097,(R Z7091 u119 119)⟩,⟨(R u10 Z1327 10),(R u118 (R (R Z2781 u114 114) u117 117) 118),Z5592,(R (R Z7566 u123 123) u125 125)⟩⟩,⟨⟨Z290,Z1712,Z3495,Z6294⟩,⟨(R u10 Z580 10),(R Z2024 u119 119),Z4775,(R (R Z6706 u122 122) u125 125)⟩,⟨Z989,(R u112 Z2375 112),Z5146,(R (R Z7168 u119 119) u123 123)⟩,⟨(R Z1407 u89 89),Z3018,Z5785,(R (R Z7696 u89 89) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13443 ok13443)
