import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s19962 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 141296371138568) (lf 1204357) (lf 1204357)) (node (lf 16577405111) (lf 9002956946363166375958) (lf 16577405111) (lf 16577405111)) (lf 14564384921) (lf 3375385)) (node (node (lf 5301854223) (lf 17247584298) (lf 5301854223) (lf 5301854223)) (node (lf 17114325179) (lf 4966465578) (lf 17114325179) (lf 17114325179)) (lf 106390194915959185433296928) (lf 3441009)) (node (node (lf 972878685320454294) (lf 945832893064839180) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 14564270277) (lf 1098993765584617546) (lf 14564270277) (lf 14564270277)) (lf 1974481) (lf 963882483530252364)) (node (node (lf 1384613) (lf 738675003700232212) (lf 1384613) (lf 1384613)) (lf 133605361377491) (lf 139105067163867) (lf 9371729710346070769708))) (node (node (node (lf 1188972293469110281) (lf 141296640016396) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 16711622839) (lf 1071941381091835930) (lf 16711622839) (lf 16711622839)) (lf 138003542139035) (lf 3457325)) (node (node (lf 79724190736521) (lf 1157562556342026308) (lf 79724190736521) (lf 79724190736521)) (node (lf 1548473) (lf 1098987168514752554) (lf 1548473) (lf 1548473)) (lf 1990891) (lf 3195259)) (node (node (lf 1286173) (lf 76969169731596) (lf 1286173) (lf 1286173)) (lf 13758931085) (lf 139104664330421) (lf 9372080975723843518480)) (node (node (lf 11611185293) (lf 130849266024468) (lf 11611185293) (lf 11611185293)) (lf 134704470319301) (lf 139105067245789) (lf 9371783759039157452854))) (node (node (node (lf 900812294652559497) (lf 1157509776696098838) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1126004373065261210) (lf 882795691481841700) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 6241755165) (lf 3178821)) (node (node (lf 1243039680132481045) (lf 9002641686692668473352) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 5704851525) (lf 1126034055449444394) (lf 5704851525) (lf 5704851525)) (lf 16846282987) (lf 900827137522073616)) (node (node (lf 87421577519247) (lf 945832893065281548) (lf 87421577519247) (lf 87421577519247)) (lf 1071971074416623758) (lf 136905775308983) (lf 9297978751853001097240)) (node (node (lf 11879702697) (lf 693636809342795798) (lf 11879702697) (lf 11879702697)) (lf 135804250415315) (lf 9445881518900173848766) (lf 9371927876426256826426))) (node (node (node (lf 95118293082253) (lf 1157562553523453978) (lf 95118293082253) (lf 95118293082253)) (node (lf 12685058205) (lf 8781532974780047196196) (lf 12685058205) (lf 12685058205)) (lf 8523604047) (lf 3227987)) (node (node (lf 100615985488019) (lf 1071931485487185928) (lf 100615985488019) (lf 100615985488019)) (node (lf 963883583378350274) (lf 1098993765584617522) (lf 963883583378350274) (lf 963883583378350274)) (lf 69826438094895) (lf 900827139132686376)) (node (node (lf 1351717) (lf 891790796242894862) (lf 1351717) (lf 1351717)) (lf 14027432137) (lf 16712130777) (lf 9371909845535072895004)) (node (node (lf 64324987412517) (lf 1071939182068580374) (lf 64324987412517) (lf 64324987412517)) (lf 9076798002144061571222) (lf 3178761) (lf 9372062995410194464846)))) (node (node (node (node (lf 9463472261) (lf 88519813447688) (lf 9463472261) (lf 9463472261)) (node (lf 16577388695) (lf 7231862351899992031258) (lf 16577388695) (lf 16577388695)) (lf 16711885001) (lf 3490073)) (node (node (lf 95668115996815) (lf 141303216980010) (lf 95668115996815) (lf 95668115996815)) (node (lf 12819226783) (lf 135247849472042) (lf 12819226783) (lf 12819226783)) (lf 2105567) (lf 3211639)) (node (node (lf 32437673631771) (lf 7231799293808627335180) (lf 32437673631771) (lf 32437673631771)) (node (lf 7969930299079227113608) (lf 1108016358136594506) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16443662547) (lf 1135023667417153620)) (node (node (lf 1515689) (lf 90163309215764) (lf 1515689) (lf 1515689)) (lf 8929206032956583854226) (lf 9372081034555501134042) (lf 9372026947921477763116))) (node (node (node (lf 110510650499205) (lf 141296774234126) (lf 110510650499205) (lf 110510650499205)) (node (lf 16711622825) (lf 882790193923768346) (lf 16711622825) (lf 16711622825)) (lf 138003407855771) (lf 3227955)) (node (node (lf 7674638256168252850312) (lf 1126008769299300422) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1515697) (lf 130849266286634) (lf 1515697) (lf 1515697)) (lf 958501) (lf 3375485)) (node (node (lf 85837127663781805736230924) (lf 945832893065019404) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 61028197556295) (lf 1135041812513849524) (lf 6420178589958019465240)) (node (node (lf 11879702671) (lf 4966465556) (lf 11879702671) (lf 11879702671)) (lf 990910679573217476) (lf 16980549853) (lf 9150512902146787754038))) (node (node (node (lf 614413) (lf 1098966829831716886) (lf 614413) (lf 614413)) (node (lf 4094124085) (lf 1071946878649974820) (lf 4094124085) (lf 4094124085)) (lf 14832853197) (lf 3227975)) (node (node (lf 47830836387863) (lf 693629114372014088) (lf 47830836387863) (lf 47830836387863)) (node (lf 112713432342661) (lf 945863679390810162) (lf 112713432342661) (lf 112713432342661)) (lf 15772262573) (lf 878304192119652376)) (node (node (lf 122606218043535) (lf 1125976880844455948) (lf 122606218043535) (lf 122606218043535)) (lf 5436465229) (lf 140204310192311) (lf 9371909843336049639448)) (node (node (lf 11879686289) (lf 7305649325995941199894) (lf 11879686289) (lf 11879686289)) (lf 135804250415255) (lf 1056889) (lf 9372081006510169096264))) (node (node (node (lf 112710479093893) (lf 90170758610980) (lf 112710479093893) (lf 112710479093893)) (node (lf 16980091037) (lf 9002902910864219226148) (lf 16980091037) (lf 16980091037)) (lf 14967070927) (lf 3424597)) (node (node (lf 963857191877664914) (lf 1098953083654127624) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1646665) (lf 945863679390859332) (lf 1646665) (lf 1646665)) (lf 1648386740299874350) (lf 900827140072210486)) (node (node (lf 94569275629700) (lf 1098956382188945422) (lf 94569275629700) (lf 94569275629700)) (lf 14027399313) (lf 2056315) (lf 9372080982320913285148)) (node (node (lf 134702859460773) (lf 882787994900512790) (lf 134702859460773) (lf 134702859460773)) (lf 5973401685) (lf 3440913) (lf 9372081013107238862932)))) (node (node (node (node (lf 13221601413) (lf 1157559253780561928) (lf 13221601413) (lf 13221601413)) (node (lf 8120639543) (lf 8781388854094412939290) (lf 8120639543) (lf 8120639543)) (lf 52232909905995) (lf 3359007)) (node (node (lf 1187857) (lf 10805133362) (lf 1187857) (lf 1187857)) (node (lf 466993) (lf 945863679390810154) (lf 466993) (lf 466993)) (lf 2105565) (lf 3375481)) (node (node (lf 102814874558611) (lf 693631311247785996) (lf 102814874558611) (lf 102814874558611)) (lf 1679437) (lf 1126035163149394130) (lf 1144052856904466556)) (node (node (lf 11342749833) (lf 1098968476816801812) (lf 11342749833) (lf 11342749833)) (lf 46734814781461) (lf 9298289549712696230074) (lf 9371864819434403758126))) (node (node (node (lf 92919001391241) (lf 17247387668) (lf 92919001391241) (lf 92919001391241)) (node (lf 32439015923739) (lf 9224254827052323602458) (lf 32439015923739) (lf 32439015923739)) (lf 1126020867820241050) (lf 3391797)) (node (node (lf 14161240211) (lf 141303619682378) (lf 14161240211) (lf 14161240211)) (node (lf 2105521) (lf 1071972167417741354) (lf 2105521) (lf 2105521)) (lf 16711753897) (lf 3473789)) (node (node (lf 846764701413228684) (lf 1125976880844193804) (lf 846764701413228684) (lf 846764701413228684)) (lf 131405666967751) (lf 69827109511223) (lf 9371657641756916432920)) (node (node (lf 1071961176731410574) (lf 1071964470836232212) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 1098999269854716100) (lf 69827243729007) (lf 9372062982216054931510))) (node (node (node (lf 352283) (lf 141297579278362) (lf 352283) (lf 352283)) (node (lf 4094009373) (lf 882795691481907236) (lf 4094009373) (lf 4094009373)) (lf 16980353237) (lf 3539273)) (node (node (lf 1252047977422454807) (lf 9002749773083725561864) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 918844288368394372) (lf 1126007667169984562) (lf 918844288368394372) (lf 918844288368394372)) (lf 138554573144236) (lf 878304192388087836)) (node (node (lf 270367) (lf 882783596853755918) (lf 270367) (lf 270367)) (lf 5436448785) (lf 1144050661371592886) (lf 6715326497336932417564)) (node (node (lf 16174686353) (lf 9002749780780306956310) (lf 16174686353) (lf 16174686353)) (lf 135804116164807) (lf 2105585) (lf 9371927886321861476428))) (node (node (node (lf 918828891648401540) (lf 1157560355171254308) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4228309023) (lf 1071946878650236964) (lf 4228309023) (lf 4228309023)) (lf 17114587351) (lf 3440993)) (node (node (lf 1253401) (lf 1071931485487448072) (lf 1253401) (lf 1253401)) (node (lf 114912455614661) (lf 1126007667170033732) (lf 114912455614661) (lf 114912455614661)) (lf 1144046262788374734) (lf 900827140340645946)) (node (node (lf 1425576) (lf 882783597256802318) (lf 1425576) (lf 1425576)) (lf 1522266157846528083) (lf 69827243499579) (lf 9371783745845017919518)) (node (node (lf 134152768102564) (lf 7748515298953851863062) (lf 134152768102564) (lf 134152768102564)) (lf 5973385289) (lf 3195157) (lf 9298239996915272777818)))) (node (node (node (node (lf 22541666230281) (lf 738678858970333196) (lf 22541666230281) (lf 22541666230281)) (node (lf 8120639513) (lf 882790193923702810) (lf 8120639513) (lf 8120639513)) (lf 67626072694811) (lf 3244331)) (node (node (lf 44531361882121) (lf 141304022384690) (lf 44531361882121) (lf 44531361882121)) (node (lf 1564857) (lf 1126007667169984554) (lf 1564857) (lf 1564857)) (lf 1777825) (lf 3473785)) (node (node (lf 981871590655615122) (lf 9076491715581447454732) (lf 981871590655615122) (lf 981871590655615122)) (lf 14027432133) (lf 68727597867061) (lf 9371630615761105649680)) (node (node (lf 11068316686594672459788) (lf 107756703268884) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 119311307530437) (lf 114852675792889672658288700) (lf 8043618184630142189620))) (node (node (node (lf 756688309946753156) (lf 141303216979988) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 138001394393243) (lf 1107970178647932954) (lf 138001394393243) (lf 138001394393243)) (lf 6241820749) (lf 3408193)) (node (node (lf 46732801155093) (lf 1157560360539963508) (lf 46732801155093) (lf 46732801155093)) (node (lf 1630403) (lf 1099009158747635754) (lf 1630403) (lf 1630403)) (lf 16644636840) (lf 878287698908119056)) (node (node (lf 1302559) (lf 7305793435686459179020) (lf 1302559) (lf 1302559)) (lf 131405532684431) (lf 1684412239320891446) (lf 7822230218754297856024)) (node (node (lf 3288670225) (lf 134148203823124) (lf 3288670225) (lf 3288670225)) (lf 65426781003799) (lf 140204578693311) (lf 9298086856935755857978))) (node (node (node (lf 1946296333) (lf 945844442769276954) (lf 1946296333) (lf 1946296333)) (node (lf 12685107373) (lf 1107975676205875236) (lf 12685107373) (lf 12685107373)) (lf 1826911) (lf 3408207)) (node (node (lf 100615582834835) (lf 882780298319052808) (lf 100615582834835) (lf 100615582834835)) (node (lf 179225630408775) (lf 130849266286642) (lf 179225630408775) (lf 179225630408775)) (lf 1957999) (lf 878294296917508126)) (node (node (lf 1319071) (lf 693632410759413774) (lf 1319071) (lf 1319071)) (lf 14027448525) (lf 13872528070710125068344) (lf 7822338307344378200092)) (node (node (lf 1482805) (lf 882787994900447254) (lf 1482805) (lf 1482805)) (lf 135804653068439) (lf 3482023) (lf 9150548944137946316878))) (node (node (node (lf 2080514063) (lf 107762944606250) (lf 2080514063) (lf 2080514063)) (node (lf 8523341855) (lf 9002956954059747770404) (lf 8523341855) (lf 8523341855)) (lf 778329) (lf 3244399)) (node (node (lf 84628054252200188107194376) (lf 639588116256112652) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 14027399367) (lf 945864778902487110) (lf 14027399367) (lf 14027399367)) (lf 1974385) (lf 1135014320964337722)) (node (node (lf 10920724719606218129416) (lf 738672804676943892) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 120410953392339) (lf 140204713140467) (lf 9372026945722454507560)) (node (node (lf 65425170161715) (lf 1071939182068842518) (lf 65425170161715) (lf 65425170161715)) (lf 8120901657) (lf 3211543) (lf 9372063014101892137072))))) (node (node (node (node (node (lf 1597573) (lf 725164211529007112) (lf 1597573) (lf 1597573)) (node (lf 135802102669463) (lf 9076897045045469675542) (lf 135802102669463) (lf 135802102669463)) (lf 14564368585) (lf 3408153)) (node (node (lf 43433863667727) (lf 115459526115370) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819292335) (lf 115454224252970) (lf 12819292335) (lf 12819292335)) (lf 1827037) (lf 3457393)) (node (node (lf 7969822190145161576584) (lf 1071933684510261260) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 13490495625) (lf 1108000964973576266) (lf 13490495625) (lf 13490495625)) (lf 1974449) (lf 1135019269370642508)) (node (node (lf 11879653513) (lf 84665214124052) (lf 11879653513) (lf 11879653513)) (lf 8929206034056162730178) (lf 140204578791643) (lf 9371765739143089799212))) (node (node (node (lf 1188989885655154697) (lf 1157540562351046668) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 12416622761) (lf 1098962979258712090) (lf 12416622761) (lf 12416622761)) (lf 138003676356819) (lf 3506477)) (node (node (lf 114908697059465) (lf 108862456283206) (lf 114908697059465) (lf 114908697059465)) (node (lf 1548465) (lf 1107994367903711274) (lf 1548465) (lf 1548465)) (lf 1990851) (lf 3219847)) (node (node (lf 15944730714125) (lf 882782497342308364) (lf 15944730714125) (lf 15944730714125)) (lf 14832738445) (lf 1135043461982863572) (lf 5829873772398985314328)) (node (node (lf 12684992653) (lf 134148203560980) (lf 12684992653) (lf 12684992653)) (lf 134704738771141) (lf 139105067245757) (lf 9371846809433940754486))) (node (node (node (lf 122893) (lf 141297310908438) (lf 122893) (lf 122893)) (node (lf 1126004373065261210) (lf 891802890870800420) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 8389369885) (lf 3342661)) (node (node (lf 1243039680132513813) (lf 1098953083653881864) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 5704884293) (lf 1126035154961088554) (lf 5704884293) (lf 5704884293)) (lf 16175161549) (lf 954870333050617872)) (node (node (lf 122606218076311) (lf 1071933684510703628) (lf 122606218076311) (lf 122606218076311)) (lf 1071978771065200782) (lf 140204310421719) (lf 9371765728147973521432)) (node (node (lf 11879702673) (lf 693636810953408534) (lf 11879702673) (lf 11879702673)) (lf 119311441748119) (lf 2105473) (lf 9372026955618059157562))) (node (node (node (lf 112710479126669) (lf 90170758348836) (lf 112710479126669) (lf 112710479126669)) (node (lf 16980091061) (lf 9224254832549881741348) (lf 16980091061) (lf 16980091061)) (lf 6375989279) (lf 3277139)) (node (node (lf 118208171532435) (lf 1098953083654062088) (lf 118208171532435) (lf 118208171532435)) (node (lf 113263121064130) (lf 1099009158747635762) (lf 113263121064130) (lf 113263121064130)) (lf 1648386740367253582) (lf 1135014319756378152)) (node (node (lf 99517413531813) (lf 78070291972110) (lf 99517413531813) (lf 99517413531813)) (lf 16174948557) (lf 16712130745) (lf 9371927859933582409756)) (node (node (lf 64324987412501) (lf 1098960780235456534) (lf 64324987412501) (lf 64324987412501)) (lf 9076770979996205891734) (lf 3211529) (lf 9372081009808703979598)))) (node (node (node (node (lf 11074084997) (lf 141296371580936) (lf 11074084997) (lf 11074084997)) (node (lf 1107989974287310998) (lf 7305649328194964455450) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 14564270233) (lf 3522841)) (node (node (lf 113260302041231) (lf 141303619682346) (lf 113260302041231) (lf 113260302041231)) (node (lf 17114325167) (lf 137447141163050) (lf 17114325167) (lf 17114325167)) (lf 1826977) (lf 3252619)) (node (node (lf 50029859676187) (lf 675616914885754892) (lf 50029859676187) (lf 50029859676187)) (node (lf 6107537483) (lf 1108019656671526986) (lf 6107537483) (lf 6107537483)) (lf 16846348531) (lf 1135024766928781398)) (node (node (lf 1384585) (lf 891802890870751252) (lf 1384585) (lf 1384585)) (lf 8929206034056095482002) (lf 9372081034555501134010) (lf 9372080991117006307372))) (node (node (node (lf 92919001325701) (lf 141297310679060) (lf 92919001325701) (lf 92919001325701)) (node (lf 16711622809) (lf 84667361804314) (lf 16711622809) (lf 16711622809)) (lf 1126021967399051474) (lf 3277107)) (node (node (lf 7674638256168252833928) (lf 115459526115402) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1515681) (lf 134148203823146) (lf 1515681) (lf 1515681)) (lf 565285) (lf 3391869)) (node (node (lf 103914386186381) (lf 1071933684510441484) (lf 103914386186381) (lf 103914386186381)) (lf 43435743043599) (lf 1135043461982617780) (lf 7379409281792660979736)) (node (node (lf 12819226767) (lf 130849266090004) (lf 12819226767) (lf 12819226767)) (lf 1098999269854716114) (lf 16980549821) (lf 9371900852629469298742))) (node (node (node (lf 221199) (lf 1157559254720086038) (lf 221199) (lf 221199)) (node (lf 4094124061) (lf 1098968476816850980) (lf 4094124061) (lf 4094124061)) (lf 16980353243) (lf 3260743)) (node (node (lf 47832447000599) (lf 738665108498317320) (lf 47832447000599) (lf 47832447000599)) (node (lf 117111478853765) (lf 1071964470836232242) (lf 117111478853765) (lf 117111478853765)) (lf 16980517037) (lf 900827138058944536)) (node (node (lf 8191210140627843104918) (lf 9002956940865608237068) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 5436465225) (lf 1144050661371822294) (lf 9372026936926361485336)) (node (node (lf 16174686381) (lf 738672807227195414) (lf 16174686381) (lf 16174686381)) (lf 122609976631495) (lf 2105599) (lf 9371873843126332932172))) (node (node (node (lf 112711552966797) (lf 141298250629156) (lf 112711552966797) (lf 112711552966797)) (node (lf 1564735) (lf 9076689887159191650340) (lf 1564735) (lf 1564735)) (lf 17114587355) (lf 3178845)) (node (node (lf 963870386017198226) (lf 882780298721918984) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 48933166964805) (lf 1071964470836281412) (lf 48933166964805) (lf 48933166964805)) (lf 140203907735759) (lf 963877534855512118)) (node (node (lf 98967322140804) (lf 1107963581577904142) (lf 98967322140804) (lf 98967322140804)) (lf 16174948497) (lf 69827377979483) (lf 7379517371482252951582)) (node (node (lf 103366442524836) (lf 82468338548758) (lf 103366442524836) (lf 103366442524836)) (lf 5973401673) (lf 3490065) (lf 9372026971011221946454)))) (node (node (node (node (lf 13221798021) (lf 1125988426656464904) (lf 13221798021) (lf 13221798021)) (node (lf 8120639541) (lf 9002749782979330211866) (lf 8120639541) (lf 8120639541)) (lf 52232909840411) (lf 3408159)) (node (node (lf 9346855575561) (lf 17247584306) (lf 9346855575561) (lf 9346855575561)) (node (lf 1056817) (lf 1071964470836232234) (lf 1056817) (lf 1056817)) (lf 1810593) (lf 3408249)) (node (node (lf 120407060603027) (lf 693631313395269644) (lf 120407060603027) (lf 120407060603027)) (lf 42336231399437) (lf 2007157) (lf 5829855753602429288464)) (node (node (lf 1342104577880981547) (lf 1107975676205760532) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 64327135158293) (lf 9372076526007534436538) (lf 9150539919346505515054))) (node (node (node (lf 110511187435657) (lf 141300532297748) (lf 110511187435657) (lf 110511187435657)) (node (lf 67623924949035) (lf 891797393581326362) (lf 67623924949035) (lf 67623924949035)) (lf 1126021967331868826) (lf 3359031)) (node (node (lf 115459056910483) (lf 141304022384714) (lf 115459056910483) (lf 115459056910483)) (node (lf 2105505) (lf 1098993765584617514) (lf 2105505) (lf 2105505)) (lf 16644964552) (lf 3506557)) (node (node (lf 990895282853224602) (lf 882782497342373900) (lf 990895282853224602) (lf 990895282853224602)) (lf 114912858267791) (lf 66528440148023) (lf 9371720692151699734552)) (node (node (lf 3288719377) (lf 108856617779220) (lf 3288719377) (lf 3288719377)) (lf 1761367) (lf 69827243728991) (lf 9372080996614564446262))) (node (node (node (lf 614427) (lf 141297579343898) (lf 614427) (lf 614427)) (node (lf 8389107757) (lf 891802890870865956) (lf 8389107757) (lf 8389107757)) (lf 14832803997) (lf 3244363)) (node (node (lf 1252047979033067543) (lf 9076536749378697986056) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 954873085387358340) (lf 108856617779250) (lf 954873085387358340) (lf 954873085387358340)) (lf 131957100478636) (lf 900827138327379996)) (node (node (lf 270365) (lf 78070291791886) (lf 270365) (lf 270365)) (lf 7583965257) (lf 1144050111280234678) (lf 9371756723147742019612)) (node (node (lf 168228903354419) (lf 9076536757075279380502) (lf 168228903354419) (lf 168228903354419)) (lf 118211661586583) (lf 3350935) (lf 9372026965513663807564))) (node (node (node (lf 918828892453707908) (lf 1157562554194542628) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8523341879) (lf 1098968476817113124) (lf 8523341879) (lf 8523341879)) (lf 17114587343) (lf 3514795)) (node (node (lf 13745439023113) (lf 9003083039456151584776) (lf 13745439023113) (lf 13745439023113)) (node (lf 119310502125765) (lf 9076743947946906239044) (lf 119310502125765) (lf 119310502125765)) (lf 1144046262788374702) (lf 918841538850160698)) (node (node (lf 1491112) (lf 891790796511559694) (lf 1491112) (lf 1491112)) (lf 185823237144659) (lf 1702429936701104218) (lf 9372026940224896368670)) (node (node (lf 134153036538020) (lf 9002893895968383074326) (lf 134153036538020) (lf 134153036538020)) (lf 8120901717) (lf 3293461) (lf 9372026973210245202010)))) (node (node (node (node (lf 40133852274697) (lf 1157515273583230988) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416639157) (lf 891797393312661530) (lf 12416639157) (lf 12416639157)) (lf 67626072629275) (lf 3309867)) (node (node (lf 82209907429036952849072140) (lf 107762944655428) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1564849) (lf 108856617779242) (lf 1564849) (lf 1564849)) (lf 2105553) (lf 3506553)) (node (node (lf 981886983952629915) (lf 738667307521572876) (lf 981886983952629915) (lf 981886983952629915)) (lf 14027432077) (lf 66528305913909) (lf 9371765723749927010320)) (node (node (lf 11879686309) (lf 108856349114388) (lf 11879686309) (lf 11879686309)) (lf 134704738771155) (lf 14020102025499227422780) (lf 9371864822732938641460))) (node (node (node (lf 900803498022609028) (lf 141303619682324) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 138001528610971) (lf 1125984577425850394) (lf 138001528610971) (lf 138001528610971)) (lf 8389369941) (lf 3440961)) (node (node (lf 46732801187861) (lf 1157562559563251828) (lf 46732801187861) (lf 46732801187861)) (node (lf 1728707) (lf 1108016358136594474) (lf 1728707) (lf 1728707)) (lf 136355549610152) (lf 878288798419763216)) (node (node (lf 86441664369572614550798358) (lf 882782497745174540) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 131406606491791) (lf 1684415537855774774) (lf 7379517368183718068248)) (node (node (lf 7583703081) (lf 137447141359636) (lf 7583703081) (lf 7583703081)) (lf 65427317907479) (lf 9445881521099734106334) (lf 9371873833230728282170))) (node (node (node (lf 24740957921293) (lf 1157540563290570778) (lf 24740957921293) (lf 24740957921293)) (node (lf 12685107357) (lf 7305793448880598712356) (lf 12685107357) (lf 12685107357)) (lf 6376087583) (lf 3440975)) (node (node (lf 118207768879251) (lf 891787497708011528) (lf 118207768879251) (lf 118207768879251)) (node (lf 179226167279687) (lf 134148203823154) (lf 179226167279687) (lf 179226167279687)) (lf 69826572574799) (lf 927848736225869854)) (node (node (lf 1319069) (lf 738668407033200654) (lf 1319069) (lf 1319069)) (lf 14027448521) (lf 16712130805) (lf 9298077833243826683932)) (node (node (lf 31339638579221) (lf 891795194289405974) (lf 31339638579221) (lf 31339638579221)) (lf 135804116066455) (lf 3514795) (lf 9371909873022863589454))) (node (node (node (lf 25840603766799) (lf 141300398063658) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819325111) (lf 9003083054849314373668) (lf 12819325111) (lf 12819325111)) (lf 761937) (lf 3285391)) (node (node (lf 119307280507017) (lf 639588117866725388) (lf 119307280507017) (lf 119307280507017)) (node (lf 14564270279) (lf 1098987168514785350) (lf 14564270279) (lf 14564270279)) (lf 1657395039200477232) (lf 954873085252239432)) (node (node (lf 11879653541) (lf 82466190835732) (lf 11879653541) (lf 11879653541)) (lf 118211795902611) (lf 140204713140443) (lf 9372080988917983051816)) (node (node (lf 65424633258007) (lf 1098960780235718678) (lf 65424633258007) (lf 65424633258007)) (lf 14564384981) (lf 3277079) (lf 9372081028500401651824))))) (node (node (node (node (node (lf 1597587) (lf 88519813185544) (lf 1597587) (lf 1597587)) (node (lf 12819292311) (lf 9224470997635414523926) (lf 12819292311) (lf 12819292311)) (lf 16711885013) (lf 3424537)) (node (node (lf 113811198713999) (lf 141301337702442) (lf 113811198713999) (lf 113811198713999)) (node (lf 12819292319) (lf 130849266090026) (lf 12819292319) (lf 12819292319)) (lf 1827033) (lf 3482023)) (node (node (lf 972878685320454280) (lf 1098955282677137420) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 14027399305) (lf 1126015363751493706) (lf 14027399305) (lf 14027399305)) (lf 16577896691) (lf 963883583041880142)) (node (node (lf 1450153) (lf 84667361607700) (lf 1450153) (lf 1450153)) (lf 8043744303020015894674) (lf 138005018534075) (lf 8855364991469339918380))) (node (node (node (lf 1188989886728896521) (lf 1157559254048997388) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 16711622837) (lf 1107970178647670810) (lf 16711622837) (lf 16711622837)) (lf 122610245066907) (lf 3162419)) (node (node (lf 114908697043081) (lf 1098987171535028294) (lf 114908697043081) (lf 114908697043081)) (node (lf 1548449) (lf 1126008766681628714) (lf 1548449) (lf 1548449)) (lf 16242262210) (lf 3244411)) (node (node (lf 85837127663781805736280084) (lf 891789696731267084) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 990906280989720716) (lf 1135043461982863540) (lf 6715317487938654404632)) (node (node (lf 846773498580074636) (lf 135247849406484) (lf 846773498580074636) (lf 846773498580074636)) (lf 134705007206597) (lf 16980599005) (lf 9371864823832450269238))) (node (node (node (lf 221197) (lf 945844442500841494) (lf 221197) (lf 221197)) (node (lf 137451571470490) (lf 90164919877668) (lf 137451571470490) (lf 137451571470490)) (lf 105181121517887267174711324) (lf 3162439)) (node (node (lf 1237015) (lf 6051207670890045292552) (lf 1237015) (lf 1237015)) (node (lf 1459212463857270853) (lf 891820483057057842) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 16175161517) (lf 963877532305375248)) (node (node (lf 105014032031887) (lf 1098955282677579788) (lf 105014032031887) (lf 105014032031887)) (lf 8781650092566125265038) (lf 140204310421687) (lf 9371783742546483036184)) (node (node (lf 16174686383) (lf 738672805079711766) (lf 16174686383) (lf 16174686383)) (lf 135804250415303) (lf 1056895) (lf 9372080998813587701818))) (node (node (node (lf 112711552868493) (lf 141298250367012) (lf 112711552868493) (lf 112711552868493)) (node (lf 12684992669) (lf 891802891139465252) (lf 12684992669) (lf 12684992669)) (lf 8523603999) (lf 3293523)) (node (node (lf 118209782210711) (lf 1125974681820938248) (lf 118209782210711) (lf 118209782210711)) (node (lf 117661167575234) (lf 1108019656671526962) (lf 117661167575234) (lf 117661167575234)) (lf 1648386740367253550) (lf 963877534318641198)) (node (node (lf 99517413499013) (lf 945833992576647182) (lf 99517413499013) (lf 99517413499013)) (lf 14027432081) (lf 16712114393) (lf 9372026939125384740892)) (node (node (lf 93091568025198314593222676) (lf 1107967979624415254) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 9076798002144061472918) (lf 3260681) (lf 9372026969911710318676)))) (node (node (node (node (lf 13221568645) (lf 1157540562082611208) (lf 13221568645) (lf 13221568645)) (node (lf 3825655849) (lf 738675006250450970) (lf 3825655849) (lf 3825655849)) (lf 16711884953) (lf 3391773)) (node (node (lf 113261375783055) (lf 141303753916458) (lf 113261375783055) (lf 113261375783055)) (node (lf 17114325151) (lf 891820483057057834) (lf 17114325151) (lf 17114325151)) (lf 1810649) (lf 3277175)) (node (node (lf 50031738724379) (lf 9002686724887965515788) (lf 50031738724379) (lf 50031738724379)) (node (lf 6107553867) (lf 1126034055449444426) (lf 6107553867) (lf 6107553867)) (lf 16577880275) (lf 1144031966183538774)) (node (node (lf 11879653541) (lf 90164919828500) (lf 11879653541) (lf 11879653541)) (lf 1744981) (lf 9372081034555501002938) (lf 7822230230848925761582))) (node (node (node (lf 110511187370117) (lf 10804871188) (lf 110511187370117) (lf 110511187370117)) (node (lf 1531963) (lf 882790194326568986) (lf 1531963) (lf 1531963)) (lf 999920078253867162) (lf 3309875)) (node (node (lf 10403111059) (lf 141301337702474) (lf 10403111059) (lf 10403111059)) (node (lf 2105529) (lf 135247849668650) (lf 2105529) (lf 2105529)) (lf 16712081609) (lf 3416479)) (node (node (lf 121506572230797) (lf 1098955282677317644) (lf 121506572230797) (lf 121506572230797)) (lf 61028197523471) (lf 2023543) (lf 7600770210677578252312)) (node (node (lf 16040583343) (lf 134148203626516) (lf 16040583343) (lf 16040583343)) (lf 1098997070630109380) (lf 9445872513900345000124) (lf 9371909859828724056118))) (node (node (node (lf 352271) (lf 1157560354231730198) (lf 352271) (lf 352271)) (node (lf 8389107771) (lf 1107975676205809700) (lf 8389107771) (lf 8389107771)) (lf 14832853149) (lf 3293511)) (node (node (lf 47832447049751) (lf 738665109035188232) (lf 47832447049751) (lf 47832447049751)) (node (lf 117111747289221) (lf 1098986069003108402) (lf 117111747289221) (lf 117111747289221)) (lf 16174915757) (lf 963877532842246168)) (node (node (lf 8191210140627843104910) (lf 9224470992137856385036) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 7583965263) (lf 1144050661371822262) (lf 9372062965723380514840)) (node (node (lf 11879653521) (lf 7748371183765775745046) (lf 11879653521) (lf 11879653521)) (lf 135804653068499) (lf 2105597) (lf 9298113888429124780108))) (node (node (node (lf 774704907479523460) (lf 1157555957124677668) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4228341815) (lf 9224263839749136498724) (lf 4228341815) (lf 4228341815)) (lf 14967070879) (lf 3318163)) (node (node (lf 963870386419859607) (lf 891787497976676360) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 40136939708425) (lf 1098986069003157572) (lf 40136939708425) (lf 40136939708425)) (lf 132507191861423) (lf 1135014320695902262)) (node (node (lf 98967590576260) (lf 1125977980355821582) (lf 98967590576260) (lf 98967590576260)) (lf 1728595) (lf 69827377979451) (lf 7600878300367170224158)) (node (node (lf 1098981675520925860) (lf 1098960780235522070) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 8120901719) (lf 3522833) (lf 9372062999808240975958)))) (node (node (node (node (lf 882795696314450053) (lf 141296639574028) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 3825541145) (lf 9076536759274302636058) (lf 3825541145) (lf 3825541145)) (lf 67626072694859) (lf 3522847)) (node (node (lf 26939175854093) (lf 141303619682354) (lf 26939175854093) (lf 26939175854093)) (node (lf 96718788214909369626001440) (lf 1098986069003108394) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1777873) (lf 3424633)) (node (node (lf 120409073868947) (lf 7748326142271943819276) (lf 120409073868947) (lf 120409073868947)) (lf 100344237589254090412032012) (lf 8389599349) (lf 6420151563962208682000)) (node (node (lf 1417261) (lf 1125990074983677972) (lf 1417261) (lf 1417261)) (lf 64327135043605) (lf 2072701) (lf 9298140893534214635566))) (node (node (node (lf 110512261177481) (lf 10805133332) (lf 110512261177481) (lf 110512261177481)) (node (lf 67623924949019) (lf 945840589646675994) (lf 67623924949019) (lf 67623924949019)) (lf 1810525) (lf 3408183)) (node (node (lf 29139004497941) (lf 1157562557281550418) (lf 29139004497941) (lf 29139004497941)) (node (lf 9445588753034933305504) (lf 1108000964973576234) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 16644964520) (lf 3383707)) (node (node (lf 8117414157133615939724) (lf 76970780409868) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 131406606491847) (lf 69826975031351) (lf 7600842268271616311320)) (node (node (lf 3288702993) (lf 115454224449556) (lf 3288702993) (lf 3288702993)) (lf 65426781003847) (lf 140204578889967) (lf 9371864826031473524794))) (node (node (node (lf 614443) (lf 88521021407258) (lf 614443) (lf 614443)) (node (lf 8389107741) (lf 90164919943204) (lf 8389107741) (lf 8389107741)) (lf 14832738461) (lf 3391821)) (node (node (lf 1252047979033116695) (lf 9224110701968642834440) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 954875284410613892) (lf 1098987168514752562) (lf 954875284410613892) (lf 954875284410613892)) (lf 138554170245292) (lf 963877533110681628)) (node (node (lf 270361) (lf 675618012249899022) (lf 270361) (lf 270361)) (lf 5436416017) (lf 2039929) (lf 9371765730346996776988)) (node (node (lf 168229171789875) (lf 9224110709665224228886) (lf 168229171789875) (lf 168229171789875)) (lf 135804116164759) (lf 3416479) (lf 9372062994310682837068))) (node (node (node (lf 7527046286980976582788) (lf 10804936746) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 4228243487) (lf 1107975676206071844) (lf 4228243487) (lf 4228243487)) (lf 14966972575) (lf 3539297)) (node (node (lf 84628054252200188107210772) (lf 6051171644292049518604) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 13490512069) (lf 9224317900536851087428) (lf 13490512069) (lf 13490512069)) (lf 1080995317913600174) (lf 927848738104918074)) (node (node (lf 1491118) (lf 945833992576909326) (lf 1491118) (lf 1491118)) (lf 185823505580115) (lf 1702428837122097210) (lf 9372080983420424912926)) (node (node (lf 1098981675520925860) (lf 891795194558070806) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 8120901705) (lf 3326229) (lf 9372063002007264231514)))) (node (node (node (node (lf 40134926016521) (lf 88520081621004) (lf 40134926016521) (lf 40134926016521)) (node (lf 12416639145) (lf 84667361738778) (lf 12416639145) (lf 12416639145)) (lf 138003542139091) (lf 3326251)) (node (node (lf 82209907429036952849072136) (lf 141300398112836) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1564833) (lf 945864778902454314) (lf 1564833) (lf 1564833)) (lf 1712289) (lf 3539321)) (node (node (lf 981886983818403986) (lf 738667309669056524) (lf 981886983818403986) (lf 981886983818403986)) (lf 14832738501) (lf 68727329169461) (lf 9371864802941729341456)) (node (node (lf 11879686285) (lf 4966400020) (lf 11879686285) (lf 11879686285)) (lf 121510330785989) (lf 14020102025498824769596) (lf 9372026952319524274228))) (node (node (node (lf 900812294115631236) (lf 141303753916436) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 104466222637210) (lf 9076897047244492931098) (lf 104466222637210) (lf 104466222637210)) (lf 6241820701) (lf 3473729)) (node (node (lf 1243022086335823893) (lf 630578717441228808) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 1613893) (lf 1126030756914511914) (lf 1613893) (lf 1613893)) (lf 1958123) (lf 878294295977984016)) (node (node (lf 86441664369572614550798350) (lf 891789696999931916) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1071978771065200838) (lf 140204444672215) (lf 7600878297068635340824)) (node (node (lf 7583703057) (lf 6051225692985136201750) (lf 7583703057) (lf 7583703057)) (lf 65426780905495) (lf 9445881521099733975230) (lf 9371909862027747311674))) (node (node (node (lf 42333143965709) (lf 1098966830100152346) (lf 42333143965709) (lf 42333143965709)) (node (lf 16980091067) (lf 882795691884707876) (lf 16980091067) (lf 16980091067)) (lf 6376054863) (lf 3162451)) (node (node (lf 118208171548823) (lf 74771757088776) (lf 118208171548823) (lf 118208171548823)) (node (lf 179226167328839) (lf 135247849668658) (lf 179226167328839) (lf 179226167328839)) (lf 69826572574767) (lf 963877533244899358)) (node (node (lf 1319065) (lf 738668409180684302) (lf 1319065) (lf 1319065)) (lf 16174948559) (lf 136905775554777) (lf 9371864809538799108124)) (node (node (lf 33538661834773) (lf 82468338483222) (lf 33538661834773) (lf 33538661834773)) (lf 9076798002144061571270) (lf 3547567) (lf 9298140911126400680014))) (node (node (node (lf 43432789811215) (lf 108862456250410) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819325103) (lf 107756703334442) (lf 12819325103) (lf 12819325103)) (lf 729169) (lf 3342703)) (node (node (lf 828750302635278472) (lf 76968632680460) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 13490512009) (lf 1126008766681661510) (lf 13490512009) (lf 13490512009)) (lf 1974511) (lf 963880284506996808)) (node (node (lf 12416524453) (lf 82466727706644) (lf 12416524453) (lf 12416524453)) (lf 120410819158163) (lf 139105067229403) (lf 7600842279266732589100)) (node (node (lf 11437512784544570728470) (lf 1107967979624677398) (lf 11437512784544570728470) (lf 11437512784544570728470)) (lf 14564384969) (lf 3293463) (lf 9372081032898448162936))))) (node (node (node (node (node (lf 13020315780) (lf 141296371384328) (lf 13020315780) (lf 13020315780)) (node (lf 16577454263) (lf 738675004102967322) (lf 16577454263) (lf 16577454263)) (lf 14564368537) (lf 3473689)) (node (node (lf 113811198828687) (lf 130852689133610) (lf 113811198828687) (lf 113811198828687)) (node (lf 17114325175) (lf 134148203626538) (lf 17114325175) (lf 17114325175)) (lf 1827025) (lf 3506545)) (node (node (lf 1269787) (lf 675616912738271244) (lf 1269787) (lf 1269787)) (node (lf 14564270217) (lf 1099009158747635786) (lf 14564270217) (lf 14564270217)) (lf 16846332147) (lf 963886881576763476)) (node (node (lf 12416524425) (lf 90162772344852) (lf 12416524425) (lf 12416524425)) (lf 8929188018558074372242) (lf 138004481663163) (lf 9371873825534146887724))) (node (node (node (lf 1188989886728962057) (lf 141296773791758) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12416524441) (lf 1125984577425588250) (lf 12416524441) (lf 12416524441)) (lf 138003676356763) (lf 3195187)) (node (node (lf 7674638256168252850316) (lf 1157559257941311558) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 2105533) (lf 115454224449578) (lf 2105533) (lf 2105533)) (lf 958533) (lf 3342715)) (node (node (lf 85837127663781805736280076) (lf 76970780344332) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1695823) (lf 1117027414004367540) (lf 9371648634557661675544)) (node (node (lf 1433647) (lf 137447141097492) (lf 1433647) (lf 1433647)) (lf 9003002018649834406084) (lf 16980598973) (lf 7896134305132256542774))) (node (node (node (lf 352269) (lf 1157540563022135318) (lf 352269) (lf 352269)) (node (lf 137451705688218) (lf 945846087204552740) (lf 137451705688218) (lf 137451705688218)) (lf 14832853205) (lf 3211591)) (node (node (lf 30238650343447) (lf 6051225685288554807304) (lf 30238650343447) (lf 30238650343447)) (node (lf 117111747322053) (lf 107757106135090) (lf 117111747322053) (lf 117111747322053)) (lf 16980467917) (lf 1135014318145765392)) (node (node (lf 122606218076303) (lf 1107962482066538508) (lf 122606218076303) (lf 122606218076303)) (lf 1071978770998018190) (lf 135805995245751) (lf 9371864807339775852568)) (node (node (lf 11879686313) (lf 7231862349700968775702) (lf 11879686313) (lf 11879686313)) (lf 119311441649815) (lf 1056893) (lf 9372026963314640552008))) (node (node (node (lf 95118293049477) (lf 1157533966891794468) (lf 95118293049477) (lf 95118293049477)) (node (lf 16980091053) (lf 7748524313849688014884) (lf 16980091053) (lf 16980091053)) (lf 14967070935) (lf 3342675)) (node (node (lf 819742003801809042) (lf 74771757154312) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 117661570228418) (lf 891820483325509700) (lf 117661570228418) (lf 117661570228418)) (lf 1648379043718479918) (lf 1135014320159031342)) (node (node (lf 98967590600869) (lf 1071934784022069262) (lf 98967590600869) (lf 98967590600869)) (lf 16174948553) (lf 9445854497302812229816) (lf 9372062967922403770396)) (node (node (lf 134702591025317) (lf 1125982378402332694) (lf 134702591025317) (lf 134702591025317)) (lf 9076798001593970114710) (lf 3375377) (lf 9372062998708729348180)))) (node (node (node (node (lf 11074117765) (lf 1098966828892192776) (lf 11074117765) (lf 11074117765)) (node (lf 3825655833) (lf 7748371185964799000602) (lf 3825655833) (lf 3825655833)) (lf 1794139) (lf 3490077)) (node (node (lf 113261375897743) (lf 141304022384682) (lf 113261375897743) (lf 113261375897743)) (node (lf 516145) (lf 107757106135082) (lf 516145) (lf 516145)) (lf 1810641) (lf 3309943)) (node (node (lf 87421711769747) (lf 9076473701182937939980) (lf 87421711769747) (lf 87421711769747)) (node (lf 1486237360290627659) (lf 9076897078030818508882) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 16846315731) (lf 1144046259834699888)) (node (node (lf 12416524453) (lf 1071946878649925652) (lf 12416524453) (lf 12416524453)) (lf 64327135158341) (lf 9372081034554964132026) (lf 9150395804158429397038))) (node (node (node (lf 110512261111941) (lf 17247322132) (lf 110512261111941) (lf 110512261111941)) (node (lf 67624193450035) (lf 7748515301152875118618) (lf 67624193450035) (lf 67624193450035)) (lf 1126021967399051418) (lf 3326259)) (node (node (lf 14161207443) (lf 141303216980042) (lf 14161207443) (lf 14161207443)) (node (lf 1450145) (lf 137447141359658) (lf 1450145) (lf 1450145)) (lf 16712081577) (lf 3441021)) (node (node (lf 121508719730843) (lf 1107962482066276364) (lf 121508719730843) (lf 121508719730843)) (lf 100949364644900102929465358) (lf 69827109511255) (lf 9297870665461944008728)) (node (node (lf 16040452239) (lf 107757106135060) (lf 16040452239) (lf 16040452239)) (lf 1098999269653364932) (lf 2089087) (lf 9372026953419035902006))) (node (node (node (lf 614415) (lf 88521021145114) (lf 614415) (lf 614415)) (node (lf 8389107765) (lf 1125990074983727140) (lf 8389107765) (lf 8389107765)) (lf 14832804045) (lf 3342663)) (node (node (lf 1252030385236410391) (lf 738665110645800968) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 954875284611965122) (lf 1107993268392067122) (lf 954875284611965122) (lf 954875284611965122)) (lf 138554573144268) (lf 1135014318682636312)) (node (node (lf 8191210140627843072142) (lf 78068144308238) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 7583965261) (lf 1117028513516011702) (lf 9372080980121890029592)) (node (node (lf 16174686377) (lf 8781388851895389683734) (lf 16174686377) (lf 16174686377)) (lf 122609976631447) (lf 2105593) (lf 9371900864724097204300))) (node (node (node (lf 918820095555379332) (lf 1157559255659610148) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 4228341791) (lf 945846087204814884) (lf 4228341791) (lf 4228341791)) (lf 14967038159) (lf 3408225)) (node (node (lf 963870386419851410) (lf 945830694042025992) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12101460473106039078920) (lf 1107993268392116292) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 140203773255855) (lf 1144021519950659638)) (node (node (lf 12282355881) (lf 78070292037646) (lf 12282355881) (lf 12282355881)) (lf 50033618231379) (lf 68727731871803) (lf 9297978755151535980574)) (node (node (lf 134153036562613) (lf 882787995303313430) (lf 134153036562613) (lf 134153036562613)) (lf 5973401625) (lf 3178773) (lf 9372081014206750490710)))) (node (node (node (node (lf 1122313) (lf 1157507577001721868) (lf 1122313) (lf 1122313)) (node (lf 8120639529) (lf 84665751126042) (lf 8120639529) (lf 8120639529)) (lf 50033349713947) (lf 3457321)) (node (node (lf 26939175854089) (lf 141303753916466) (lf 26939175854089) (lf 26939175854089)) (node (lf 1564861) (lf 1107993268392067114) (lf 1564861) (lf 1564861)) (lf 2105561) (lf 3449251)) (node (node (lf 837756402579759250) (lf 9002704739286475030540) (lf 837756402579759250) (lf 837756402579759250)) (lf 12249052440094493409292) (lf 68727597867093) (lf 7600743184681767469072)) (node (node (lf 24741897609229) (lf 3355787284) (lf 24741897609229) (lf 24741897609229)) (lf 102762974726248130400632852) (lf 14020102025499227619420) (lf 9371765743541136310324))) (node (node (node (lf 110512261243017) (lf 141301337702420) (lf 110512261243017) (lf 110512261243017)) (node (lf 67623924883483) (lf 1098962979258974234) (lf 67623924883483) (lf 67623924883483)) (lf 8389369947) (lf 3350935)) (node (node (lf 46731190542357) (lf 1157559260625666158) (lf 46731190542357) (lf 46731190542357)) (node (lf 1614019) (lf 1126015363751493674) (lf 1614019) (lf 1614019)) (lf 16107765928) (lf 878285499884830736)) (node (node (lf 990895282853224588) (lf 1098955282677383180) (lf 990895282853224588) (lf 990895282853224588)) (lf 122609439662223) (lf 1684415537923154006) (lf 6862999526919656341528)) (node (node (lf 7583703085) (lf 130849266286612) (lf 7583703085) (lf 7583703085)) (lf 47834326425623) (lf 140204578824383) (lf 8043708259921224646714))) (node (node (node (lf 1155085) (lf 141297579540506) (lf 1155085) (lf 1155085)) (node (lf 12685107381) (lf 1098968476816916516) (lf 12685107381) (lf 12685107381)) (lf 16980353181) (lf 3490125)) (node (node (lf 87421443301523) (lf 74770146476040) (lf 87421443301523) (lf 87421443301523)) (node (lf 1630279) (lf 115454224449586) (lf 1630279) (lf 1630279)) (lf 138554572898476) (lf 1135014318951071772)) (node (node (lf 270353) (lf 675618014397382670) (lf 270353) (lf 270353)) (lf 7583965201) (lf 113643749955258445950812216) (lf 9371783744745506291740)) (node (node (lf 168229171806259) (lf 82466727870486) (lf 168229171806259) (lf 168229171806259)) (lf 135804653068487) (lf 3449251) (lf 9372081008709192351820))) (node (node (node (lf 1171471) (lf 17247387690) (lf 1171471) (lf 1171471)) (node (lf 8523341871) (lf 1125990074983989284) (lf 8523341871) (lf 8523341871)) (lf 17114587295) (lf 3211631)) (node (node (lf 84628054252200188107210760) (lf 639588115719241740) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 110514274869385) (lf 9224471022924181962820) (lf 110514274869385) (lf 110514274869385)) (lf 1144046262788145326) (lf 963877535123947578)) (node (node (lf 1384489) (lf 1098956382189207566) (lf 1384489) (lf 1384489)) (lf 185823505596499) (lf 1702429936633724986) (lf 9371765736944066543656)) (node (node (lf 1499191) (lf 945838390623420438) (lf 1499191) (lf 1499191)) (lf 5973286937) (lf 3162391) (lf 9372081016405773746266)))) (node (node (node (node (lf 40134926082057) (lf 88520081883148) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416639129) (lf 945840589646413850) (lf 12416639129) (lf 12416639129)) (lf 121510733439131) (lf 3391789)) (node (node (lf 82209907429036952849055752) (lf 1157559257807093828) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 2105535) (lf 1071965570347876394) (lf 2105535) (lf 2105535)) (lf 9445732885817342951584) (lf 3187075)) (node (node (lf 981886983952621714) (lf 7748371178268217606156) (lf 981886983952621714) (lf 981886983952621714)) (lf 121509793800333) (lf 139104933028021) (lf 9372026932528314974224)) (node (node (lf 12684992677) (lf 115454224187412) (lf 12684992677) (lf 12684992677)) (lf 134705007206611) (lf 16980599029) (lf 9372080995515052818484))) (node (node (node (lf 900812294652502148) (lf 725164212468531222) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 137451705696443) (lf 90163309264932) (lf 137451705696443) (lf 137451705696443)) (lf 8389369933) (lf 3547567)) (node (node (lf 1243039678521868309) (lf 630578719588712456) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 5167980613) (lf 1108019656671526954) (lf 5167980613) (lf 5167980613)) (lf 2056427) (lf 878301992559493136)) (node (node (lf 86441664369572614550765582) (lf 7748524300655548481548) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 999913480378695822) (lf 140204444672183) (lf 7896026202248525037592)) (node (node (lf 11879702701) (lf 693636808805924886) (lf 11879702701) (lf 11879702701)) (lf 119311441748167) (lf 9445881521099197104318) (lf 8855419042361449857082))) (node (node (node (lf 86321394720901) (lf 1107974029354909722) (lf 86321394720901) (lf 86321394720901)) (node (lf 12685058221) (lf 7748515306650433257508) (lf 12685058221) (lf 12685058221)) (lf 6376054815) (lf 3195219)) (node (node (lf 118209782161559) (lf 945830694041763848) (lf 118209782161559) (lf 118209782161559)) (node (lf 118211393167559) (lf 137447141359666) (lf 118211393167559) (lf 118211393167559)) (lf 62129856700463) (lf 878297596123529256)) (node (node (lf 1319057) (lf 882783596853936142) (lf 1319057) (lf 1319057)) (lf 14027448465) (lf 136905775554745) (lf 9298113862040845713436)) (node (node (lf 29140480991253) (lf 945838390623158294) (lf 29140480991253) (lf 29140480991253)) (lf 8191327264458147414166) (lf 3383707) (lf 9371927887421373104206))) (node (node (node (lf 43433863553039) (lf 10805133354) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819325087) (lf 108856349179946) (lf 12819325087) (lf 12819325087)) (lf 1056857) (lf 3408241)) (node (node (lf 972865490711134344) (lf 76970780164108) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 14027399365) (lf 1071972167417741386) (lf 14027399365) (lf 14027399365)) (lf 16175194289) (lf 1135017070347386952)) (node (node (lf 11342749833) (lf 82468338319380) (lf 11342749833) (lf 11342749833)) (lf 133604958691475) (lf 139105067229371) (lf 8855220876281263800364)) (node (node (lf 12416639127) (lf 1125982378402594838) (lf 12416639127) (lf 12416639127)) (lf 16711885015) (lf 3326231) (lf 1157502079175065608))))))
set_option maxRecDepth 524288 in
private def p19962 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17442e5849b16e613da58ecb83170e02b458e4b87970e17442e5870f000d2e2635a8632970f125c15982ad001204125c1c2b3055a125c08046238c46049a5bfc69b0ce6182244fc81105da227a094c25502510d4e28c835296ab17442e785cd0a4612842684b338d6a1842590c0f900fe04a258bc53b115b189c344c6a30d1120962e785cd0b9614142a5854d0a4a0ecc0fb81d90fab0dcc3e9cb2703a51f462e785cb0a991f2e20a8b808f63128429147af8e9a14cc3a447ad8b9e17342e587fd0a661fba3d5c5d10b9e12ea3d2c5d10b9e126c24b830909651e8e28c8b208f370ab415381ea8f2f17442e7818b09691e462ee85ec8ebb173c2e6849709221494295850907511c762e186930ab11a1e24d82b3056200d4055410d8ba2173c0c084b480c31a1c03085cd0ba2135c2e7810d02c612d2343c0610f4604342f5c18102d504362e685d10f2e135a04dc5d10b9e173429284a1099d01fe30686ad0c0501862e785cb0faa17343eb80610a321e943cd40618b9a174426b80570b961f4c2e1849b09120ac414f84cf16fe12fc086875d00c21c740ab81bd06ae13ec34385db0bd6026c03b81b106861e4403f87ca821b172c2e687d70b86124424482a7053e054c22182550b3a1acc2ed860f024e041c121842f0f6a04343e847a58b9a174426b81a1055a0a9c28981f48f4717342e884d70b9e172c3ea87d70b86125c15982ad054e1e8c033875d001204143d287470f360fe410c86b10a26003c0fa47a58b9e172c3ea82130b9a1f5c28c85c3092e0acc15687a300ce1d7408286b107f21d1a3d1c5cf0b961f542e687d70b86125c24882b3055a0a9c3cb800b02ca1e6c08281370a32084c3a3875d0f430fe4358479785620a9c0d247838ba2173c25a803709651d4e05c80b70ea51dde00780068eab173c2e682ad054e14ac16a801303d51c6e0b181f48a2b156428983b0852306f41ab809e833306642e585cf0f6217442e684970922133c28a829107e60fd43d587a3058e0ea2377c41b115919fe0de835709f50d4e127859c852314542e885cd0332133c26885cb09220acc15386ef05221d5403581368523172c2e787b10ba21ebc2e687b30b86125c15982ad088609542ce86b10d560a4410b82190baa1ddc3a1867f020a13ec01b83530f451bbe2e585cf0f6217343d984970922144c28b8b328d63095422185590b3a1886349861f8d5a1aaa28ac5d10b9a066426784d10b96173c3d887af0f66170c24882b3054e187c3bb82170376145431085590d261a542ea85d70d561a0427d847b06ae167438d825500ca2e0a310c5cb0b9e1ec4377849705660ab41f683f307ea0fe43d687ab0f461d0c1bd8b168a2b17342e585cf0f6214543d9461f8ba217340cc84d10b96173c3d887b30dde0ab4153829f0c1612942878b550f2e146444a87a08c17142425245d98bba182a0ccc2a703320ab42e784a10b9a2e1c0f58524805f00bc00341998b96173c3d885cd0f6614543d281610b9617443d785cd0f66170c02b81a10f0606dc12981990c3e18842ea85d90cfe1ac42ce847b09f51e965c484a10b96173c2e887af0b9a1ecc2e1849b09220acc15381370eaa110c12a859d0d56175433f88250a462c645b384d70f4a058c1a78777037613ea5c4c4a10b96173c3d885cd0f661e5c2928519171220925c5c5d109651e8611f87a0912b22ec445823311292e2602b85cb0b9e1ec42e887af0b9a1ecc2e1849709222e1c0b081a10f06135c0db825303320c8431083b10bb21eac3588517087616725c3c5cb0b9e1ec42e687b3055a0a9c0fa87970a3221be437883b03be225259fcb3f0d252096412804711152e1624882b3054e04da5c1c1370ea92e061198b2896ff17442e684bd099d2df60a081188bc31a7c2f04b7b87a60b9a5bcc0b1000d2dde20a837496eb172c239849e85cf0ae41734b6b86c22daa5b9c489067d0446088800696e3056c0994b6f82b6096c13d82b48e5301fc03e872896db141c2524b6b858e0c22323c64705b52da620183aa96cf0b1c22783248e6b1cb403d873496cb0e141c3850f085d0b4e15b82d296c70adc16a4b258572001a32bc23303ad17e659285f88c47120430686ad0cdd0c5e21f8199062e188c339865696c31a8c2fc46318d5a18c25afc23514f9206e25f84d49033071c12f81631036206415a4b5d838e097c0b181a496b70574081849705692d66258852296af142c2524b5582c6097c0f64b53856e2d3a5a8c25f038e0ad207ec15d01f92d3e25f84a4969b21dc43a82b4969716dc2794b4984f608f25a3c377166b2cd42fc482f905a20bc15a410382ba040a5a2c2b709492d0e32986609683156c2a742e185720b8259fc6ad0c191a96330864d8d161a922fdc67b0bf51876336864c8ba7174c30e4b3d966e0b7259dc3b516730b741bb8b378c8e2cd6351865e8ca71a2c3294b3387561eaa2f7c69f0bdd2cc60ea8b2f964e0dd2332c66d0cc92cb6153829f0479198e33d866296570bd42594b2986ee075c593c6650cda18b2592c6a30c4d2c8e0088006964302e441d48b1895222c2315c67b0c552c7e43584ab11391f8629987e0963b2c74428805311012c76028805510ad190634f86409637173c2e583d10a952c662e885cf09652c5e003802d02092c5635186468c331a2c30c4b1387a60e2a588c32905b9) (ReplayFast.packedGroup 6 0x95422181530b86125c24485130f46167435585d50cde1a4c2ab852d07c21fac1dc83bb1046203404c8480812f17342e585d10ff6173c3fc85c302761d2c1fc8219012e144c35840978b9a172c2e887fb0886095400b81030fca025c09d874b0b9e1fe41fc8219036a02d43ce82ad054e07ba0dac1530369025e04a80c50ba2172c24b849109120acc156829f020e052c3b9810902161f0c3f9842f0b0e025a081c095018a17342e585d10ff6095422185cf0ff2170c24b849109120acc156829f0a2e0fcc0fc810702961dcc08587f3085e10b42b4836d0b321abc2eb8669072e02dc08141f98b96173c2e887f90b9a1fec04a80c504aa110c24b82b3055a040c1f98153043202dc0dac0f900fe049209dc095018a2e0a04bc097020704043a540978b96174414f8489012a0314159814b0ee61c3c24b80c9018e1fac0cc8379012e0f8206ec6210aad035e2e885cd09ad025e2a384a4812b02542ea86ab0b9a172c2e887fb04aa110c2e787f90b860ab415383530b3a1e7428981ee812b17342e585d10ff609540a980e30b9e1fe42e1849b092e124415982b10c061a4c04a879d012e1d2c1fc821901ee03d400b80b701561f9438f801900361de43e380d702c2058c3c4805b0a2a06d415e82c700c20d4418b40d78b860ab41538102812f125c15982ad0202038c2e585cf0ba2126c15982b1012e1c7c0558031006612ea04bc5cb0b9e17443fc80970fd6037410b80d70ef103762e585d1012a1e7404b87eb0b9617442e186930b9e1fe41f6849705660ab4153810501ba002c081c1f50a26156206ec2ad0b96173c2e887f907da1c3c2e182a7000e04ec0f785130aad035e15982ad092e04142e585cf0ba21fe41f6866f0b9a1fec22181530e1e170c01b802b0f8e0d54240845f0ee6035c00340978b96174431c85cd0ff609540a985cf0ff2170c06e80db01be1dcc0cc821104e20a542e585d10b9e125c15982ad020a025c081871f006212ea081c5d10b961c3c0dc87790056001a04bc5d10b9600cc01b871f03721de204ac6390c26180c2e685cb0ba21fec12a815301c6173c3fc85c309360acc158821302521d2c0fc847907da0fd43f587c71706037406f8773033209c414a813f00ee029c38f80970ba2172c24b82ad051e06e404a8779027e00dc3b980dd0205025e2e585d10b9e1fe40fc83f50f8e0fb43f584790c0604a43a582130c72184c2e687fb04aa054c07185c3102e037406f8773033209c414a813f0372025c3bc80370ffd07e62e585d10b9e1fe410985cd0ff6146438e413b8b96173c2e887f901b603643f58533033104a6109815307f202d407a40e38b9a172c2e887fb0b9e1fe402b8b1d0e9605541fc821910de1e740948633025209b42e585d101c61dcc58e874b02aa1c3c24882b3054e04cc083811103f2001c3e186a9022609bc2ef87f30c22116c09d41f98b9a172c2e887fb0b9e1fe4437879d0a32093c136870f0b86044400387c302261fcc21b856f0b3104a62e685cb0ba21fec2e787f910de1e7428c826d01c61dcc58e874b04320fe402b870f0b860ab414f80c50192031c3f58199041614b42a385570d26175430681290eca2c8400380b10a4a07e2094c155088602d40944b2189220acc15381328c0f181c30bc6850c2d227e0aa8b20912f0f44105486f855a0a9c08681ea8f47173c2e683a10a12148a3a9c0ad000d181634b860484db172c2e88b1d0e960ab4153800f002209b431dc1eb0eb909b62e685cb0ba21fec2e787f9092e124415682a71721038e2e885cb0b9a1fec38785cf0ff20ab4153829f01c609b410580e1000e003c00881eb0f3a14643ae886e84db172c2e88b1d0e961c3c15682a704da001c591800f001207ac31d850d16361e92348c89f114d18ee2e785cd092e12440fc83a90a5509b62e585d1053e122415980e30412052c083852d0b9e1fe458e874b04320fe40aa80570b9a1fec2e1810f01621d940fc844304aa144c0938b3f0aad038e2e585d1163a1d2c2e780e30a9a141428681f98b9a172c2e887fb0b9e1fe424b8491055a0a9c0f783ab0f45038e0cc85cb0b9e17443fc8b1d0e9608641fc815500ae17343fd870f09220acc15682a701c6001c0078009002207ac3ce851904da03140fc81330c671d9422180b5025201fc07a41f9818a17342e585d10ff60a9c38780e3000e0ab400781eb0f3a093c31980090b9e1fe458e874b04320fe40aa85c309360acc158814101521c7c34880f51062209c400860503f2025c2eb863b05291a462e885cb0e1e038c00382a7055a003c0f5879d163a1d2c2e680b50eca019c03484d684db1d74425881101e620ea071c5cb0b9e17443fc849709120acc14f826d0a661fac07183e10162052a136c5cb0ba22c743a58497091209b405680b1109a0f845c9426d89120acc14f826d0295043e24882b3054e043c0994633912e17442e582ad054e003c0f58871107a077c3ce426d818a172c2e785d10ff22c743a5821907f217343fd85c309220acc153829f0ea604cc28987650aae110c12a86910d26177c2ea86330d5607f42cc826d0ad209043e147538b9a172c2e887fb0b9e1fe424b849105660ab415380af015a07bc1d581330f3a1f943a9851910752e4e06587ea97230ec40fa87a38fca1e8c3ce4b8f85fa12ca5c6c4bd09e12e1e25e84f296e7)) (q (ReplayFast.packedGroup 6 0x18e08585cd0b960acc24882ad054e04dc0fa8769016a1e7a019c5cd0b96173c3fe8b1901ba2c640dd83030066172c2e681290d061a1434c85cf0ffa170c031877b006e06443a783f9026a1562094c0950b8613ea031c177051d00d62e685d1032a135a019c017021617342e585cf0ffa0254159849b092e1244158847d08f60d5c1a787210fae029c01a803300ca018c02b877b0e9e1e2c3b4821704a2227c05b8128837702542e685cb037606f43bd80350e4106de2e685cb0936122426c832d068a1f8a0b2c10b0b9a172c24b8491057a0e540944135821617342e585cf0ffa125c24882ad054e07d41d8879f0a361fa2094c3b10fd1042e28985cd0b96173c3fe85d10b862c64094810b0e9e08641fc85590d2a1a5c34081350d0e12d209ac0950b9a172c2e1867f0e41042e3c1810a8253042c2e685cb02521e0c3a7412980ae042c00b85130b9a172c2e787fd012a170c0aa821907f2156434a86970bd204a414887208253173c0858b190ba200d425a410b8a2617342e585cf0ffa170c159849b092e0ab415381050e9e2c6408580c5077604a43ae830900c204d400781ea826b172c2e6874f0e220acc24b8491054e1d4c0998769016e1fa41d480af000d04a62e685cb0b9e1ff415982ad092e04143a783f90432144c2e185590d3619cc30481550216031407b8b190d2a1a5c33886930d5a1954388849b09220ac415382bd0f46059409a82c70fae06dc09b80ab0ed21c8409480190f3e1dec5ae80d6836f02541a785cd0b961c442e182b30922122415380570ea604cc3b4844109020c5421687f70822104c42d41358b9a172c3888b1902ca170c28982b3055a125c082874f0b9e1ff408580c50776124415387e905aa02dc3b48133015a04d20b2c2c905961d52085cb190b9a172c2e787fd0a260acc1568497020a1d3c10c85c307f2156434a86970d02059417a828f02160b7c3f18095069a1d742e685cb0b860ab415381eb02c61e2c0db84fa8217172c2e682b3055a125c082874f0b9e042a0b2cb190b9a172c15982ad092e04143a7849b06121e8c0b241f98b9e172c2a54165892e12241ef85cf0b96042e04c85050a9502662e685cb055a0a7c04c40dd842e08643bd80370e9d026610582110f650186030810b057217442e68099015a135c06e81358b9e173415682a7000e0b3400981eb0a55026603080d701320664156829f01ba082c28285cf0b9a148c1638b8a8133018404c87a30b9a174426b80dd89361244192409983ee026415982ad092e04041538491026e018428985cf0b9612241f080dd02ca1d9c3b08533026905960fb8099092e12241f0851300c20a9c24882b3026e0ab408080dd042205540858107057217442e785cd0b96170c0b28397016e1f9c1d481f909ad08462e685cb0f5a04d43f741658b860c5a06ec5cf0b9a172c2e187330e4e1d343a7874904da094c221821107da03742ce40618216144c15c85cf0b9a172c2e184970922122415982b1055a0a9c0d2813702ca001c05680b1049e040421b87270e9a1d3c22182550b3a1aac2ea869300c2066404c821107c21d2413683ed0aad01862e582b3055a0ae408582a70562069424b8165000e02b40808491026e093c21b872702a617343a7844304aa041c28985c30b3a1acc2ed860f024e02c424d829f041609c42828017094a02ac264871900ba0182127c10b05720a9c15881a502ca001c05880ad0b9e1734156829f1086211c23c8497091207dc04c83e102e62d7404d824f0eb910de07882a70562069415c810b02ca001c05680b1086e124415981370a26173c2e685cb0b86125c24480f304e2066404c80cb07c21fbc3f683170ec109c615382b1034a05942e785cd092e1244156829f04161414292852316ba0e341d48271101a209440344378b9e1734156829f106220ac41b843708f306641058505104a0e34291443783ee07ec04c883c8777055410c83f901ea2dfc2ac4397888609542ce812506a71acc339860e862f08643d042f78a0a1292147c5d10b9e12d2138c2f7007d09b62e785cb0f5d093e15c85cf0b9a14ac0fcc2c705c905960b280130eb904d6065884c82172cb42488489021610bc2e685cb0a0e12fc2c5410b821617342e585070b19042e2e580e30f82124415382b3026a07e424b8489055a0a7c085886110ae105442d81b50202052c42087450ee2031c0648199112e1ef2085c5cb0f821224159829f02161dc40a581b5049e22d420b88b2849f10644118123106d06d615c80af0a122c4a071c0e3036a08d411b887683f317342e587690ec61d5c2b780e3036b223c1188898827717342e58491091210bc21684bf0a1e162a081c5dd0c29038e42888610466214a04cc5050fa102562e885cb09220acc15380e3012a04dc3b24097897e163a04ac0e30b96174424d82b305620ab4153829f012a031404b80ab16b61c7c3a5809900c201743ff80f3102902662e585cf0ba21fe4158829f054e0ab404a80c5012e2d6c3a5849b0566038c055871f0b9a1fec04c81030a2e14643f2879d16ce1f1c3d5801b0ffe016c38d87888207172c2e785d10ff20ac414f82a7055a0254062809716b61d2c10c83f90b9a1fec2e186b08133126c0718491064a172c2e785d10ff20ac414f82a7055a0254062809716b61d2c10c83f9056602ac38f85cd0ff6) (q (ReplayFast.packedGroup 6 0x14c61da83b9139114be0a081350a5b022c0d480aa8a2b06bc0b844fb8726078c3ea44e98a0e16842c844e180262d8a26fc2b9001e1d4a26dc5af0a6d132620b837689770aec5b242418ad20902240c7290e69024e2e3809288fb088c5a8447b8b921562093c153024d04960a98124813f055c04f40f982aa03e207ac15501e903de0aa80f688f3171c2ce445b8b8e165a222c6370c5d10de31b85fe882718dc2fa44118cda17f21fcc66d0be50fb635185e287171a7c1c543bb8cea12021cbc66f09010e2e3358444852b18f414a413f856e2c8a09ec151027903760a8813e80cf019c06e40d78b96035a1c4c40316d502ae0af80aa8153057c05442d1856e0b42053c15f014d04c60ad8130829f05640a7414b82b2052a1c3c2bb070d0e1615d838487070aec1c142cf856e0b3a172c2b905c90b8e15c82e286ff0aec1c4437b85760e2a082c15d020903fe0ae80fe82030574080436f8b9617021abc5cf0acd05360ac814c869f172c2df434d8b9616f21a3c5cb0b750d162e685ac80c7057403143418282022a196c33905cd0c5e0508070862b0ed420a8b3885df0d1c24383408483124424482a7053e10bc120811085ab1e5c3d242cb822e10ba159c2b716d904a609488b9095221c20fac2e905b506660fb81d6825306642e785cb03e9044e1168b288223044409485cd0b96044a148cb150c4d0a3e1de82dc84e310641bb41998b9e172c13887e1033109c629785350f5109be43384a9114d09b616e85390c96094e33d868c83eb07d43ed425184a21bbc42d42518832105442b424f846a16c420c87c0812b17442e680950fe215b43df42198d1619e210bc417167508462d8857683eb1e9c29887d8837b15dc3528376837702b40a080ee836f02b40a0811e82cb1a8c32341378b6213a209ac141011d04ce3518676825315c42b78032822704443ef856d0fb904462e685cb0f6e1eec2b587b8821f1dfc26d877c8217138426f809481bb099404c40d788d6170205dc47107b902761b08449093d02660ad8136812709542cd407d8a162d3a031c0df043e018a03bc3fd08de0d6c24f406388020402019c0bb00c600cc03b85cd0b961c4404a82b309220a9c04980170142001c390807d02ae06f41ab809d0ed2179c0998111021e044c35a81070f8a1dd43fb861104de116c09e409382160ab415385cb0b9a125c04c849107621fa42e787fd0126172c2e682b3055a125c082874f0216026424883b10fd2018c38882a7102220ec05b80f30ed2212c3a9813280c70264004800f00c502ee2e685cb170a1da403ec099021617342e5849709220ab415383b10fd2035c05d807c81af17342e5810b092e026424883b10fd2173c3fe82ad054e024c41d40998132042c2e685cb0b9e1ff4159849b092e124415882ad054e00340088013026e02ac0fa81050ed21c843cf874f016a20ec400851b00361fa416587c8813317342e58711000e037408585cd0b96173c3fe82b3092e0ab41538b1910760c0c082874f0132035a06ec5cd0b960acc24b82ad16320c0c082874f01321fa405b80dd0ed10266085849709220eac1bf837b015e07e404c4035834a0c9426b4033806a00cc58c82fd05ea018e08585cd0b960acc24b8491055a0a9c0fa8105026a0ec43cf874f107602e43f4405b85ea2c6201ac0330b9a172c2e785d10566126c15880350e422e3c0544035806600d417e8035001602440c8803c806b00cc08585cd0b96173c3fe849709220ab4153803500ae003c02d87c900c620ec17a83b101af1fa4049c51b00fb07bc3cf40758a1a2c6a031c5cd0b96015c02d87c905660ab424b81050e9e00cc085849101ba1da405b87e905ea0ec202dc5cb0b9a0acc1568497020a1d3c08585cf0ffa025400d81bb1022059440040358b96173415982ad092e04143a7816102161244153813700ea1da405b80b50fd21e7c1d8803500b61e2c0b1828e806b0af42e685cb0b9e1ff404a82ad053e1ffc0dd80190f921dec163881901ad00ce2e685cb0566126c24b82b1055a00cc0548721006a04143a78075021a018a03ac8151002024c4134035806617342e587110566122414f80350eea053c0a681290ea500d62e685cb006a1da402b849b05620acc01980a90e42173c3fe8095092e122415681050e9e04a40db82bd03761f2410880190ef601d4413807d067e1f8a108c0330b96173424d82b1056602a439080350ed206dc24b80950b9e1ff402b82ad020a1d3c15e81bb0f9204a42e8880100ea12d20ddc3f906ae06f40ab801b013e0bbc2f6863f0ca106de2e585cd05660ab424b81050e9e042c24d849106120ec43e487e9003602dc4004129821617342e5849b092e00440078309026a1a443e440358b9a172c3888129000e01a403380350f1504a62e685cb02521f2424d82b1056600cc05487210002042c2e685cb0e220acc24b849109120ab4153810502661d3c3a980b10226006c1d583df0fee20343f4836f0fdd04a6019849709360c2400880dd0b96173415882b301521c84388849109120ab4153829f020a2004413883302661d3c00c81b70ea61dec41c814f10562dcc3ba80c702de1eca06ec10b0b9a172c38882b3092e124415682a7020a04cc3a7800701622da40f787e901721e7a03ac10b0b9a172c15682a70ed202dc05a87e90f3e0b1c0fa816300e9) (ReplayFast.packedGroup 6 0xedc1b9463b82fe002c2fe816b006a188e0b9828304360092309c181044205ca2f2c1c3010a029a2eec4730ba30a1c1a6449f88ce127a2e7c455013117360b6822302d1172e005817f0a6d15260d781748a8f113c0cc453782d2097c0b5451d830205ca28cc41506ed145e1ac834289bf11cc1a744dd844e039a013c0f3004d13160c58170893f0ff404e449b88920c9224bc28508ea0bbc1a1814f06b603941724491838e09640cb4489830212e2209c4130ccd11f60af815d001605fc01c4437876e2ce220ec23f022d0eae06a82dd074f10dc327410d81420024086806f04ca2dc21c4c5410bcd0c5e2608b6c85ab02bc1ea850d070d0b1e23882870a920d3215ac40d04560412158c1d101550ab62068100854f1314252429f87b60b9a03fc07f01e909be19085dc84a313f4123828b09e1091e27e84f4848b0624120c20102e50096012861283f300942a3412d804a04b20f9c025083907c60128536813b009404e4077804a01da0f6c02508f906f60128b6e8333009424f4197804a0ad20a1c245052e091a09dc1f3054207c2094c75101921c92088c0b108520462087c0a100750436004831681c716c40de409b84aa017602e8622806b002c01a405b82060eea01ac17f02d100962e885cd05620a9c087802509a2133c190810d0349009604d810d05aa043c02d84bd021a026c012826f065200d443640258b9e172c25085d1021e12d401282b100b60a7c25e816f0a9a038c086849b09120cf40d8809b09660c0c09485cf0b96153424d849709120f941ee80af027e14bc12040e3821a12fc04d88bb095221ca04dc10f0ba2173c25984b501c6026c0b1879a821f043428b84ab10ca0154435410b897a129204dc5cf0b9a026c163852a81c717442e684d7058e2d52070c195032500be1058172804b00bc25f810f004a025615c84a4805f00bc28c88a1021a12ac439402f8caa00bc0704075805202aa030c61f072d00ce08b805f011100be2b48519021e009432a82ad054e0a7c11f803300ea07e40308175111604340f6802e80eb0a7c15382ad056200cc5a688810ad208fc08780250b9e17342e58491091201d43e8854b085622140fb83b3082a025459483770cce11140e981d901c6065c28e40e389ba0eaa019c519021a015458f402f8ad20ae424d849709221224156829f041605c40198b7b015e0f4c172837b005e050c2174033806615a4153829f047e173c2e5849b092e124424483a708560e240858111068606dc07182510f8101862e7810f0b9a148c01282ad053e05d4030820b0332125c24884df027606d41d4451d8a4a2252087c10f004a016c28bc87b00aa22721c4c51707121e4a28bc5170a3a1e3a28cc05b00490eae2b68794871314643c641f9911e16c4446410f857a17342e884a1099e126c248832509a206840fc810f05ab22c443541f9857a17442e684a109a2133c24d8491064a06840ccc2ad054e18ea0cbc5cf0b9600cc3fa85190a2e2cbc0e94025804a1954070c8af00aa222201ac4a9116d00962e885cf0966173415882a7004a038401a8303021a069426b838916aa043e02a88650952222a01ac5cf0ba212d4259849b092e0c240c8803481c3174424d865509120cf42e682b10f2e043416a83210022133c5b184a101c202a400882b702ea2c8c24b849109120ab4153829f00de2dc405680b104160f7c0fc40e18642004424b849109120a7c09f8175011e03843cd814b013618541d54025854e19b4158810f034a22042e785d1096a05dc25982e909361954244833d0b9a1e5c16a880b0642133c25f88b3004a01344144025811a05d4048802511261794119862b0331043e336886b1102174424d865509120cf42e684d7021e065c410832105a9043e2e885cb021d19b644085cf0ba212d425985cd0936125c0c883090cde135c190866c8cdf0684336c047104119ae0bf81708cd312fc5b640358ba2173424d849105620a9c01a410f8cd2043c3c04669821617442e5878509ba1e1a32ac5d10b962e1a2d6c447085d0536144814c806f00dc2d646518a1e10a4058837e8a5b14b40474647838602aa31fc29103a518f60c085fd02e605ac10d86398506082a31bc1f702e518ce26084a48c5f10a405885d48c4307ec0eb461585762de2309c25f037e0ad2308c901072a252a0d6c4c1035a2d2a290c5070a421642307c3dd01d1183620381008c13039c20083dc8c070ed416d45ff86ba0b8a2fec18102e1174e2e9867c8beb0024003459d860616722f9c3310b4517b62c8858b050e035a2f4c009007d179e11083568bc70cc417c82e28bbf0e845b144238bae0dfa20ec41d0846127a2eec01105a1176e1d083870baf00045b145d58a1e0dea2e4c18902e116ee0c481ff02e5050e05685bb03fe0414074814102860d0a2e1cb151621170617482ce8b7f130415945bd830a05c2096c11902b604b424f45bb82e603ac2d6c1890209168e17882e28b430bd4171459d801a0b4a2cdc2f505c916661ff83568b2f0dcc174838d05a5164e050803c8b1f07dc2c6c17702e5151e29b85468adf0b445b182e9071a15ae16d8567966e0dca2acc17502e205142abc21d041514de11c85368a8f141c26085930b2216dc2d182b483cf079c0be816a8173074c05c83728a6f08ec15a445788ae09a404c453382f605c218fc31f16c5)))) (q (q (ReplayFast.packedGroup 6 0x1e4e25587928e4f0e3c393481983be0e443924817894e28da40aca3b00aa289a408c4a7140120362538a049017129c4f1480780aa1e9a3c9c8070f26041c0594807815a00da3c9c0010f261ebc42284de8f271ffc000811b0f26201c4058233101a199c345841509be272a406c44503ae07dc02a851d1395202e00084df1389201e00084df13a91e4e00084df0f25046e14e8493054a056c0ac848b107e08fc215811a9003078c39247ff800a01f2293c55b0a4e149422883a88ffb01543db47fb955e141c55547f986ee15c429d47c58f8a152a3fbca15015a274a3fac9dd015a28723b3c1d90e4911f61dc87670c4100d623e80348fe7281c05689c48fe3141429347ef944202b44f045278ab6149a3f6c2e9004d1fae2ad854a82ff064417e817f007d1fa644184de8f87216426f466b9156137a087c74505fa043a2e5c2fd0bd105fe11584b8806b172c335817f006a05cc0b581bf050619dc0cb462382d613d629b81ee89bf17f40c0816b0c4605a223ac54f0a961f0c17344018b120a7e140836e81c305b40d380e0829b0ce40d784f50a91043e200810e806f00dc29a84df053e11d40a647ad846208d452744ef8aaa149226fc29f006e021c29a43af851613bc26f40ed8f5a274201bc20907b60ebc0b9803701d91f9e0f181d28ef30c6c3bc47e5872a267a3f1c05300a22a023f0c05300a22aaa3efc3d105cd1f7619b833303311f6e1eb871f866e0b9a200c4010e3d1f6609580728faf011c48947d1808e24d23e4c0a100dd1f1e332868e8f8b153c3e1c28709bd1efe0fd85d885f70bec3dec3c505c91eee4f580ad14551ee64f480ad14511ede4eb80ad142d1ece000893511ce164c4b747af8f5e02c405789bc8f5f283c05689cc8f5b02b450947ab938e02b450447a9939602b450647a792f602b44c147a5831614523d1ca6f016228323d0c985015a25fa3cfc77d166e193a312c5ef0c491e6e1c8879a8f3b0e441c7890483c307840ef89a28f370e3c4d143ab877a07ec1d54797843607aa3caca99146208c4568479392f202b44c04791962a180a3c7c9cf015a28423c6c2ed05b11e2e0fd8b168f13062c31b478783c603023c2c4450d4d1c7e0508001021e1c7c01e47838906123c19e4101820200e23c0c3b705b91dfe1db8b3d0c9d052e144814a8efb0edc16d410181fa0404205803c8ef70fec1d44779864606623bac4690b591dce02a805312b11dc61e982e4807f000417e803e8ed30fec1d84767964e0dca06bc0d70b1500be14d82a9030a00ba3b2c28b0a991d8e13d81968ec30bb416d455782ea155c0b8475d831605ca3abc23d16921d5226ec1ff09ba05ca3aac27d02e91d4624784950761099610f810080e301bc13280708e9f03fc39c469d877e0bec172427985160d3a081c27902061a723a6c1a3033a065a3a5c18b007d1d2617d83c705c91d1617e82e48e6b0c2c1ba43af87b60b921d6c3af091a0eb2399c3b70e5308d420c8b288e4f0784392c23508322cc20dcc15703711c8613d820a84ef083413b46018a12180204fc259013d128e10e84a28d5713045ab410f8012043a13ac45d04e91a5e26086968d470c043514247897a091a128c4bd04a1024e221809288c311cc230463b851a1aaa1c4c47d0c750ac61ff8388855b0dac158422b84560ab201bc40b006d019e22980668e3f089c080471d89fa12d238dc1e902cd18061d083870867000416944318866120c2184587877a0b6a29ac20902e90fbe00781a102d109de13b83ef019614d407b81fd171218021ddc46b069d027e2c3823e8037006c1aa809f0775185e2218478852b12f417b41b98372006410a82950c2e05e22bcc4bf09fa129438c8579099d1c6625e84fd09e517662d8853a8acf05640ad811b0d0d048e2ad84b481f3159c16e409f8bb21e4407c8123013d17a60c58173007e12e410f82ac89d31124274415582aa05441db80d0874b0d3418b836e8153029c2f480a88393072405543a387460e940cc470f84121522377c2e506b60b9a35ac25f03d51ace13381bf03491ac625f85070b3e1642305c2bb0c151ab60008b7c8d5711dc1a6431f80220c7a351c39905a51a2e1c883748aeb0dd435285748d03103c249848b0d020db4216867f02b6057c3458011064201ba34fc2f5096d1a660c084b68d17057c0ac815b0d1601b4000800f022e08b434f8055112221a444d869910691a7e43c886310ea1a64416468b83421a2a34dc00100dd0dc616e8b3706e11a660ef839116611a5e2da84f08d2b05640ae80ad0412039a348c15f02b2022a345c68b00aa1a42340c15902b60a9414e86870d02015420e88828d0305640ad82a5053a22ac20ec0b10222107233fc6810cfd1a4644d868d895621a2345c8790956218a343c68710fe014442a468780a601544274685854a0a7411f46838ab61492340c055008e207a33fc81d009221fa13cc46504f204f233ec05510c519ee2ad84b88cf3087c0b945e586be179233bc223043605ca33ac4a104be098c26a4673801e06840b64671822e113404c44eb85fa0b8a251c21b02d5118615c84eb06ba0cf21f3c4a30a46149c1318223032d0f8e1f3848507c509d623184610dba0a3438640dd80f609d406e466f88060fec172466d8906123c1a144f7833e066c0cb44f585ce13d427b84c1058d195610281748c9f) (ReplayFast.packedGroup 6 0x286c05689da80b703841c884350ae2016c026804700aa1e7c17482ed095629543d9819111cd016e07083910ae2193c32f8b15076e10d402d8b111501016e21a805b097a2a122b8c4350f8629fc3e1856d80aa2b4a21ac05b01c20e4400081e70c9e19843338619088a12ac2b6823300aa11f40eb81d503ee07640f1843502da06540c981a702e910d653a8a73097a156c21a456d8722193c32f8b15076e15b4197c32f000221fc26f456d8722193c32f8b15076e11e6522832f962212f43fe41e789560cbc0f3438b840e06ac0ba432f8f860cbc02a80011146137a197c7c3045f015453241e78f860004521887d09bd055654d813d8092249202dc0c501c20e4402d84ab02aa079c02a84a70f3e0ba41768a55027a18f20f3c15501c20e44255805b018a0014253879f150e0ba417682f70c7a00042f488cc82ab12ac02d80c50f86294c31e87c3000a129c17b8ad4827b001400082f70bd223a202dc0e10722076c25584a703ce0edc32781fd0efe1e7c32f865d0c5a1a3c1a582e9057e0bac1768b6102aa016c05ac0c5065e11e202dc1fb08fa14ec0e980d301aa08bc2e285b30ae215b405a8081027a0e2c02d4479800218f423c432f800a0bdc000832e83cf129c25580c501c20e443e18005000215d4119847d03ce18f453541e785ee079a2bac0c5000a2a8417b863d148511e62f488d2865f0cbc01a880e865f17a446841e794d2229426f40e183b60cbc07080550f41038625384ab03ce00140708989135a11e414a89ab06e226a223cc0c50c7903860f381fd0c5a186c06284a709560cbc00082330c42075c0ea81f703b209cc07084bd02ea10d40d38193032a05b42ad899081c3001400082f702ea03844c84435894209e60ba854d0a9e11c413c432f83ce076c3d3832f097a26844ce8371882a0ca421b432f8956129c0628005130e268c160c2f70c7909ce31e899283fb1874332877d0582193a0f3c1e70f8601544d941e78f86266a0edc05103b607760298aae83b71f8c0288843095608d43b3841906da0af4393851303ce0e4434587250aea197c330865d0cce07640ed81dd162a19342f78445009601142bb81d70b5e09cc0fe83b50b621d842d9805306e20b6c1a582eb065e196432d861f0c0a11e407b8443017d07f60fb85950a2607f440486350a0a187c2a9852908f210d43bd41e78e4e12ac000898703ce06042fe81690a6e05cc141819b105d038e1da80e28d0714143414809949a19cc49747278e4e129c52589a307221c9402288088e4f206439389a29087041c1b688428ecf1f0c3b3884a909b14142ad85228ecf1f0c02283910956014453f8a430ece2492425c05113351f0e1b687c2908f167c26748458b6215ca421c0c50165147e28f84d6900b012448847fd900a29223e1c7c30ff9210623883468f87043c02a87c3000a265c1c884ab094e28fc543803f0cd2235c54580f3082a1a2c32e85ef018201240ec8673124111d6282855b08e91ff608784ab0ff91fa62d787188f87043c3e18a8100a21fa23fec0011122137c52a47e9821e1eec3e1c10f00a61ff23c2c7850aed172e4948049154d043e25587c3018a02cc08385cb021e18f43d1ca4700aa1e8a3e1c7c30b9620d400087e8906b014452347c38b96043c00087af0f8602b431e47e980a21fa2410c9fd015a28e23abc28d06dd172e3ab810f104220d41c884ab0b9629340fd83b909f60dcc525865f10621a2452785d91492053441dc95b009e29122e5c4ab07220314000883b03f60ee41b9865f0cce2d842228621046621042e5817f11a9210625581fb077213ec418883f80aa29ca41ec005062d20ee255805514e920e62538a4a906f29dc4188a72906b20843ab810f095620d20a6c4fd029920d64c9898703f60ee441b898f106a20c44ca82330bb222b43104837877207ec00284bd094a26343e589950a0e20d6253899090431d5c410483380aa1ea2418c0050cd1208641084ab105b0144415c0531489208625587a900aa1fca200c59f08021ac240fc59f0a512016000888709bd1e4e20a85d90f8e0dda0bfc0f301a5036e02a8a24807f05fc3a2819101b600fa3abc10f0c7a02b400084df0e9f124c152848b085a1d5c2b3463d800218f2335c42d0acd104e0c08168821f1e4c06280b3020e043c209866b09561e8a335c413021e015441045278a0a149a209c10f0826000433545f98bf2074a209c10f000201543f4410f821e20143ff881f07221e4c06282bd000212ac3a782fb0b9603fc46780f308260eb409d8a7303c61ce23a7c005052a150e2538a72821f12ac3c980c50ffe20142a18055009e01243a7895b1236043c465474f85f6207c1c88793057a03cc20983ad02761d3c0f18a4a8a87201400284bd0216015402785430956256a3a7c0c5002e03cc3a74829897a150a413c4a71555209602388fa901307640f186731259104e17d881f07220af4282855b0a4e11d40ec83b30182104c1b94805903e1e4c0008035104a201440484de900b000401a8055100a137a412c391000203cc2f581d9018217c41fc85ef07da18b432e81d306e607dc1d9817305ca05dc3f6480f901e137a411c625018120862558a468ecf1d9c339454386720cb427e854309e1207e255881f131a01544c3481f8002207c41684de903f000402a883509bd20764dd8055134d)) (q (ReplayFast.packedGroup 6 0x127a249c06d0a8d0f1e03683c687f701b41fd449180da1d8a245c06d0fe502d603680b4883b01b43bc43e780da1f721d1c06d0e990df603683a2859701b41f342af80da13da10fc06d09210096036802483f301b40fc41f380da07ca0f8c06d03e10276036809c80ef01b403b41ed80da2dd20ccc06d03d9065e036819882f301b40cb40d98eba1d2c06c821f0c19006610680cb003203d43038178839301940e442ab828e14b2152c1410376057e074815b843e04120acc3270f0101b60ac815b0d0e1a0408c800102be056c036867e82230004088429d80020df45b14243871a1e7a096c3a701a9006e1fb801a80df165c301406d80de01b208ac50b0a9d0446166837e813f12fc17b406f813e04b404f848b093a0cfc088806f054a13f434b4111855e0a74245849d013e0cf434881b10925027e037809f0ae20a9204fc50d0a161072037c15902b601bc04f82430229027e03780958a1e0aec5a7406f80de0aac14e82cb054a05640ad829d02221d3c08b8119013e0252249c5fd00dd0b2e105851c854b0454165841c822b122c1528493053a045220ec48b054a124c14e823f0856159a165c15902b6090e152829d08390456121842f0acd044624582a509260a7405682ca80df0a9415781a502220454037415d860609ba08ac15f02b61a6a037c2af054a0694088815f02b601bc15782a5034a000c08a8681169e0572088c111054a0abc0d283211136015443c42cb847a19aa088c2bd093a124c19281a102210576342856682230444346412d8916057c0ac849d0112022c0d7833c822b122c0ac815b054a124c14e8115025a143c11f82ca825b122c0ac815b092610b42158585022d045624c848b02b20a9424e829d0ace04b411e4111893a124c15e8325034212ac33e40958b0a1264245815902b60a9414e815d012a08f408a81110d2a183a1f0c46f07c11fce0e081750512065a3f7c3a705b517962f280408fcb10242f341c182e607040ba47d3897e17b23e1c183035205c23ddc1cd01551ece0b1852886d713f425b40a786d6029a3d0c3b906e5033e5b080ce8f2f0e7c32c476384361d8a3c7c39303c6208c3f34533835214ca3c4c59f097e1ac42c5846b088e10b23b9c39310011d9e10481728e4f1c9c3b3841708322bc23b3caf508362ba2393ca31145e105451645318a620edc5354725802605aa349c449085d196e5a380d483a30f8c1f083fd05c5029e0e880a68cb314241bf445183a6189c58a8586878f0a0c0e28196818303cc0604345878e0414073426789a6133c1338451068918d628483a1070d0fee22383fb08ce0662318cb5d096d127e24f82d28c3b07dc3e94573882a15ca30dc2570f2d149610d82210a4917fe12b81ea893f2d8c24f837e8a8f0b4c16883fb0a8d17ae17c85ff09650e3e1c787e480d301a42e74033800200ca2f4c04f0ee5176e28485da8b2700242c9401b82ae006a2d9c40f023d16562838571897e025226fc259047911ee2cf8588862f0bf425c40b380a602ca16cc4a70fc109260c083ee83cf0d9c1fe830881db13ac3a282fd031611bc25c83ff07c102d600184de8167014454d4035894e12ac16c81e7016602d401a8001049211ec1c88571076a0dcc32f8b150ec22c44076863d09be0e24056880281db001407683170f1d15c64188a3d015a280a23dc249016602d4403424989560b6405980b5006a001400087a9097e092223cc59f103510d602389188493092431e43f589fa12ca1f9c05313b90cbe0298a8085d712a454341fd895628fa059c035097e07f41b68107016600d40028001049109ce0298aac8493137c0c085bb054a05ac5b681ee8427167c26841fd806a12ac253856900a620da0f2c3b51499076e283881e816b00d425f8035016a0b6425584a7018a076a081c055135102d60f383b71086031416c84a703ca0e443bf879f0c9e0ba417582ed0cbe199c2558b1516c21a242228103086a015419780b4820707ec29d853903a603541098081020611ea0f2c1e7076e129c16c80c5095607f4139862d0d1e07ec310853903a6084c12481e50c621a4c23d83f507e61e7a21ac63d14e90cbe197847885b31ffc01a42c1831612e20edc00516da18f452b405b8a52148c0ec855503a622b429c403583b6016c01a82c1015a2052160c9e701c301544ff80ad147500d607082c107221e7c17682e9018a016c00084ab00690b0602d881c806b00d42f488d4806b00d440984de81c3016c3e18001115212ac26f8a6c80b7076c02d80e1057f1edc02a87ba81c3016c0ed800101c212ac419811b8302137c1f7867e81c310d408d805b01c2076c3fa84150d16197c3308b150ca60b0419482be858312f43f742bf85b20afc187411b80b603841c881db023608cc21a82c1015a12ac25385b30ae10b0621a811b0466016c070839103b6129c16085948b67001400085b305ee186c1da83730cce11140ea81d90bd5186e42f84de8b67217426f45718b660ed41b9865f0cce2c5422287610ae2075a2d9c00501da0bdc50a42c1800a0004160884909bd165625384ab000a03b417b87f7076a0dcc32f8667162a11143b081d70f12231221ac11b00b6076c3e18055086915d650580ad1391046e02d81db000212ac3f9811b015a213c26f411b83b600041b6811b09bd15c63c488c6886b27d40568a328323) (q (ReplayFast.packedGroup 6 0x19603d8065049a1bfa041c27508be1b6a03dc0650dc206e4365406582ae0fac1aa401f88721b74380870b0e0e1c1436286fd0dee1b540a8846302120fc404d401d82d200ec266859f00d6076c12f85070a4612bc1f78131087208940e58179095a140427e8565109a0aec00285130ad20a0413f835104fa11ec03d842d08b2119c23480ef019610f4054801d08b61aa43578b330c0a007c36e86e50dd61b1403286cc80f70aec00282b9044a120c3c183dd087a03bc053822b003a116c35486af1666181400f86dd0dca1bac362870d0d9a1194032c0c701b9007e00f86fb0da61ba436583e901e9007e1f580c90252020c03d801f042a03da00ec6ff0e221b9c37186ed0e161b3c00e82768077141c2cf81db0a4608940b482b7097e133c01d87b3055e0fbc25b8361064a1124274828108f500ee2cf84bf099e141c2918565109a01ac15b816903b608940b18199007612dc182806507460c94241844908010196283859f0a4612fc26782bb0572076c11281690aca066401d84b7060a1174002800304be0a6c0d2832300ca107401c834b0b72162c1a880ca807705a42cf84bf099e141c29185650576001415c800303b6089425881c716ba0c8c18d8065083a117401d834b0db2032a0ccc4bf099e067425b819916ba107413d85b90b15067615b82b906c20c220b1c59f097e133c0b183a3033a107412884690695058e2cf84bf099e097c0d28b5d053606fc25b84f3048e0d6c0f684df09d101ae0ed816904be141c2cf8523044a12fc24084cf093214f4035828d0d6901ae12f819902c601aa012c28b00490a3600282af07de173c140828d022d01ae002829b05020a340d2806b022d14f615b84bf0b3e141c2c5847b047611241d183248933167c25f85070a46076c112816904be12042678361063618c2240c4bf0b3e141c0e581f102f216442c585b908421404348445d87fe117423d853d017511762248467032d10f6047808b03861a020b4c479097e167c26883630a0e148c0b4884d09fa15942008449032d05a63348003097e167c26885070a46076c11284af0a0605a41a5846b0bfe162a1a5c47b0d6216e424c408389021c5c38980830e2904a64ab805512a9032e206822b01de11b40cb40c981920334065872d0e561c8c22e872e819304a436f845f019210f439d873d0e8217141a580608dbf1db43b5876f08bb11741a585c700c11b6625f859f0a0e1b64213846b0b16095c5a446d98d620d442818185096d18861bf8425032d165e103820102f1124e3c28620888714341bd44418572043c003414b85ea124a046c08b0296023221fc2bb0a1a042a21ec743019a1cc21cbc485091a10aa1aac355072d10ee5168055143110e621c843f087610f43ad443f88721d6422187cc887310e421f84410ebd09ee13d8754803b007400f86b680f71b6435e807b0dbd0aa61548166871f0e3c2cb8ab281eb02dc07a406984c201a21efc487092a0f7a2c0c5810f611c7e000820901d511ee28384bf08f519661d0865886ff0dec1bf86ef87960e740cb46b386b60da4045449385ca124c17143e185ca0f84171411187421424167811105a50cd634381b70133096c04c42b58026046a075c0eb056a153a198c33506611ab622781968d3714145a0463f876a0dca28dc00b16490b762f085f684db0ed413682dd01f2146c31f46558356195234bc4a711810f2607383c9020918ce28782bb0c6518ee105829703dd189602a80510fad167600083d109230dec107c38705ce1bbc23484470cde065a07ac20f019603d21a8c257092101761a8805c8137171c1a4809a8b3311a41ac8196881310241ab44e185ea0f4417244d3816a1292181c00103a60a44313838d07da0c0a1afc3b701a50c0e3f682d28523074c31280c081b30adc181800d0b3a0364003428f851e0a44310434d823e046412d85ce867f02241af808e85131954102828901cd053e08c814f023908c609c8118839f0a3c1de864b04a61efa03fc97b12fa08c403f4125839e08740bc407f816e10f403f812484ab16d426084f2824f110c12a812685bf0e74167859909c20b7c18f8b6308460034250850f0a1a1e0c19f84ed099e1acc269433f891e0b7c2418783067e18ec15680ab09e60a6c1a6463b811218ec38c46958952251230bca530baf12a456a45998bae0e12114cb2b0d3e08a42cc859a843f0ff40cb415384f6087a049c2550c2d01860a9844300c2024a348c565032d1a3638f8308829f09fc0a746878d5a1d4a342c361032d07261b281c8879b14341e6837a8d03095c13e81788cff13f45c6435f86be1eea33ec78b0c4119ae204835b032d180e3018a568c1f0de4294460d89562932303c4a9157d0cc619881968c07129c52845f1895629f21c7c38f15220e4c4cc45978f362a522c2c9b903be2b6a12cc259047a0a6c0d245679496129c52044078956248a154c2a3055207ba0adc46905cd03a607480ef080e056a2a8c14101d1033e06080f3019e17c21edc11904b608fa1d7c20907b6061e17382e502ea05cc2588115075e154205cc6270cbe02e2037c3b50002189c3168b150cca01ba0c1c183030e05e2249c46f05a20d642494547870e1dd41bd406d8a120e84036403d85fa00f2296ca4709ef12ac548449f85da1e7a036c06d070d127600184a48933095c0bc406d80da) (ReplayFast.packedGroup 6 0x110c100855285630ac41c481e685630ac415a81e6856328e451688c902a228cc1768a2b05a2270c0fd82b085a328d41688509102d0b4651a80af00420aec1c3837b01d211b45a785ac85630ef42c3864b0bf60f7a13bc3bd0b0e0e9c0bf420188d616b42c184a483cf283451a81e70042080400083e9145a1a8c1f3809d85ba18042ed816508d60272100ca35141a00842558a2d0c6a0f9a0f3ca0d145628e41f48a2d07ce00840a88a33146a18d43008985015e0ba40ef89c3017b07ec228402183ce02f4010815103020e2413b851d0562016400984f50e49079e51a80bd02a20f04010838903020ad40ed40bd804202f415a8a2c817b00841c482bd004205445198a3907da0ecc46487610c96094c29c855500b3060425a81e70911008650683ed076628d4010805907aa08044e18a2b095628b406c88c9130a077c0bf85f716c217bc31380c10fce0e341f58a3680b328341f38151146628e451583ed076628d415d8509094a12ac51683a1130a077c02d81d30c4e2c5426385c105b500861f3875d119228ac1f683b3146a12ac51683a102e626140bb81df05a2270c07982ab02fe0ba42fb82d30bc217bc0088021017a016448943ed87da0fc60fb851c87db28341f381f714560fa45168a35074205cc0c482d1138607ec51c83eb81ee07ac3f842d1879e0f0c16883c487d312ac506420f8a1202bc10781b486930d2417143e7895228da0f1c1e3072905460a88a0d07b728740c083ef0c49054651a83db077e05421efc17f1309054625484ab146e28b406583a10cb20bd42d08151059d0f6e25483da872b0e5414843db946a28dc2558a2d019618d2170c50905760bdc0b281db091a1214170826a878b189450e43bb84121d721cec3f50cfe155426d435386b21ab2093c3790ef5024e0938353012501e62338078872f12ac566421f88ce087a1b3c48502090d961ed811e86c3011c4874355847e0d2e338811e86930efc1f3434788e60d1a1a2c1df13050cae4ac832b14390c7e2558ac6821b0c84086429388e60a4a179c3d3015e03ba03bc3a10bb601dc16742e18b0610ba02ec39d0dde0174310854705c1057e1cc82f3059d03be0af80ee8637065c1ff840509750bc62d8849285bb0e842848382829f11540a742d180220e842ef82c70d0a0b4a163c39d063d0aae0bf82dd004d0a96347841102fd0a7e17882cf06b2168a041c3d70105031e17a811080cf019c06341c38a12042a03ac753026a022c0e1807485370ddc59a817e852715142e8428f8f2a0a3c11b823314510a3e5af8a18851b0ac4110840905c9087624a8487043901a6034811c85170ecc0dd4287858e1774173428188ae047213fc32b062903c607880e6806300c4073402980520da405542778402147213ac3b50ad509ae1cd83c10705098e116828e81a71efc3478689082202e605c80d2849b0bcc1df82e481fb089c07e424b85e61ef2113c2270cf108ae20b841915bd08960fb829081eb0c9c07a421d883a135a10ac421032d08361c68019071d07d62ad81650a9e0a1c1dd41f3868a03ba0c7c0d1031b063c0c6817883db082407741db8ab6048c25c83670611071e243868c837f1e2400c41b9843618ea0d9c0ad0549067624382aa833303142984109897e04220b4c39702a1059628287ea82c702b42a8415988d21a4a0a9c21d02a5055e286859c82a311242cc412988ee1d5a084c507080103de2ad85050a46098c3f840d183d216ac34140cb8002052a040c3df07f501e61ff8196802f01e432f8b61076e005c09c80d101e603540fb8b150196020458888ff008e2672065c65f076e005c5b0813901a203cc06540818a92054203cc65f16c20edc00b813901a203cc06a81f7162a00d403c80f712a215244d88b11135d01e632f83b7162a0b6c174826e802f0edc32f8b1503ea02040ab8079002e09bc040401780020b4400b80cb011e022c1b28646819704a408440798cbe0edc32e85ef16c20fb400080f301a603440fb816505d20b4c137838d017e03040b981770042024403c805901160ad406541578cbe2c540ac41519342011c4814129809a01544a94109929e013c4ce40818cbe2c540ac865f162a0edc5b083ed021203cc06980d102520544040878082a300d4098c95f00aa25c2094c1f7011602442c68020821300d44cc8055135d03de01a804d133103d60d7808e81bb014454740cd8002046a065c8f503be23e2064c46f08e213c203dc1e300f5031e22b84d4817712a455040b789522bea054ca65014f0154521409b94e201545244083878a065a03fc5a70b1501ee0ef8a7a80d70d9c25a4065871a0062030ca1b076a287a02ec1f30ba900ee27e8254804b11c414f4019803219a200fc59108d6162a00ec05511ed006e2468495064900660ed81690a0e167c29182250d6a076c0b4825f0a0e167c29182250076072c0bc826b095a12bc27e84cd0aca213403582bb000a0ae425f85130ad205841f78131003a16442c585ed08d6118401280bb0eae023c07780a70456007c04180190d921be437a86f10da21bcc1fb85c70692018200cc0190d8e1b0c35f86b70d761af436086b9049a0fc410680cd016e01fa00cc4390036171c149847f0e121b8c37686d70d9e02dc00c401b82ae019430f845b0dfe1b9c37186ed0dae1c0c36783eb03660834125801b00b9))))) (q (q (q (ReplayFast.packedGroup 6 0x129c20d84910a122aaa0fec4ed00a2108c12681fd09561eb452782f11489108e3068a96880b129c2558a4a810b0214020424d820e0a3c54c8a7d05e22a3a103c5b10cf905ae317842908ad053e0268aaa818f05ac29b856303dd00fe2538ada805f00bc01f40778ce6081c1f7403f80ee108c01f895d080a025406340778846138412682f500ee1dc40a7804b809600da211c53d084600fc4ae44238a7a00fc211453d8a7a00fc281453d807e013420b453189562bc228dc4090969083e4f7820f0689145e4ae8503809a2912276c50f0ae10a7e1e98744818f031c14f426789f2099a24bc2b900f9112e2538ab8818f14240634331894e2afa063c0c7049a0cc21dfc3bf0956112a1dfc9d1094e271a1cbc3970c050e662548ae4803b0124027801c86ff013c02a895e866317cc19843798a06298a111c00f0c29081e111867503dd00fe103802f807e060428e811b02ae00bc0b8869d0b762dec10782f306ae125c27684b4805f14740c08171050600bc10582210e3a06c201fc03f0a3501661c48058838f12140e3429385261eba135c39b04d50d0e1cc86ee82b7119c0ad409d80a60272093c447024d070e15d81c281030de4040433181620dfa17cc509068612441df82f8840f015434e820709c201dc2cd82f50b42178c19886ef05a90bc620d82f08a0712a457b44f581b6159a1e5c4a7150d081e1038229809e256a103c04f040d0176063805d04510dfe310841f06fd0d761ab85e7031205ca1a1c0b1083e1e5a14fc59b0b420e841e5829f068501de2cd85a1079619b428b834306ba01dc114414f8be602c417a859b0b420f2c3778331059e107c0a744338cca1df4219864e89931f1c26443338666168a05cc64b162a17ec05c40f183ee03c219ac429066a194203ac07503a113ce024892889d302c4236443385d210ca26fc051006d136e2cf852485f30f2c17c44af89561266023893a88a705dc0ed4407882e012420343358d0e114c19a4487895204fc1f68481808e251223fc05515ad11ee54084778092248203ac14100e911ce3348a9488e3109c0a38118889f113c1d4446d80a600da059c0b3006d11ae01b805300a22a9a231c0471281096602980dc8427014423140258b1200942c840db8956036a0dfc507037e096410944658022052a231c045124d05760ae88ee88c301544b9445f80aa108a118c40f046111760278a8e88b704e42d94459895626621cbc4a9072d003615b800c88af1ac4012847a88670e342194455895212ac576445181d20e1a225c4a913e5112625589ee887b12ac4d7443b89562ba221cc4ab15dd10b62548aaa814b12a4580403d801213ac3a2803d08de02941a14423895625c220bc4ab151d10462558ae6880b12a44bb43ed897e0aca1d3c4a915b50db628381be868b12a4576432b808e247a180c4a714bd0bfe2558a8c852700d43d5427f808e24ca13cc4a715c1081e255895e840312a4496415f89522aca06dc4a9152902f622281d2813b012402a891080c31414030400d801a001a030c55b04f1016e15b8294806f008402a8021040e0a4c01b805b074e26fc51384051436285c0308301076e1464027866712b211142a481f70179018650f809d07d900de010805500b608041d38021140e287c1f48a27082a018401b8a1b04122ce425483b30d36288a030c0371436008419583290e1e288202dc02101b6081c02d8061004201545038a27142e26fc1dc81fb0a32199c22280bd868a074a030c3df040e016c1d38a07143e285c4df8061143612a4511811105d202f44c14061940e031c1f6405b8042036c010815f040e1044010805b00aa0db40308a1b144e09fc1ed8175144214640fb865f0d121fa429d405b840e0e9c1ef805a843f12b435a84d680b7287c50b8509015e18d41d081110cb20ecc17f821f0896016c5ac8636882300841d38055080b0bd41378804880313f4268427f9436289c13f83db12b206bc5104207874e008415b866902bf057c10340bd83be02f21fbc38d01ed0fd60d485bc84030f54100439d864e0ba41ce431783160c5a17cc19705f20d221f8c3d108e90c0618089be84d71434135855d0b010c065138a1b06e2288204ec50d168a0e84088884d06020bfc263809d0846112c10f43ed8952288a1f4c50b16a50f9e0ef81d287bf0154010415f8952015451141118742044430082cf08ce1a4a02ecb4501960bd4261850102be017416740c785ea0e8406385a102b20b3a1edc32906290f5e15b810a874f0e9c21d43c5848e177438c43a7804212ac103420f87a6083a1a4c34905c90a4e010820780aa281a0f1c7190526091a010c3db0041034628e8245040e03420a8c3b90549008650683e703c605440c28a330ab6141415b8021052a027c50e82790412270c31282d3876e0b820c2c55b0a0a166c16e85eb048a0f5c0c282d306fa03da0f1c1e31466054451c8021076a0f14170c011064215ba152c2a50bb1078e0f1815085bb16842cd846f05ea1a7c25c835d0d220df416ac31d059d0b4e2cb81790eca05d2168c18b05fa0daa158c3b50ec1079e1b587e50e39078e0a580110789063e0ef83910fa90346068818f02f2140c091415187d228b2010c1e70712079c15a88c9145a28d401082b10402270c51581e702a206041708a3707e2078c4c242018a1a0aec05782d50412) (ReplayFast.packedGroup 6 0x91433d812305d20f1c1fb879e85831d7426282831396295453a820b01e229dc28384da83831d7411082c081f70a940e0828b041e0b6407d8053140d080e5208329094e03e459c8a4b071a105400c8a4e81f72904194898707220a2407c8a4d07661014282855b009e153c4ad820302c60fac07d83a90a4e111c30d81b685130ed414442d980aa0702144c3730b86197a0e0ca4505860bcc145402b841214d43b382d9038200ac144814103610bce17983bb14e90bce1da804d008e257448e82f305d2062c2c942d984121d9c01580e68587083c52e428b85860a2c52442c3841e0a2c52088cb148e0b6417683290f1a191432084a71496192c33186490ca60b0c5278019071a1cd416242c3882a2ddc161830e85b32914145c05506c2083c52e8a6f119e01344ae828b13960b6424f428b841e2974537828b119e0bb4179428b82820a2a179c2db0c96198c1b982d987222632145c3b3076a07b453a40f18466081a048c1410c1206ea019c1f70515008e0a0808900660244116802301e2075a107c20f01350b4602a8a5484870f5422140eb8a1a08241ea80ea841f090c522820f09d2090c5228049027e246a121c055041e090c30a8360854b0a3c523429f827e0372107c2b7041e291c14f8a4f00fa29341da8a4500920b8448d429f948a0dc41ed89c5149a08245228371138a10541948b39076608a40dd846c841f083c147c05514dd083e02a820f056e090c3a983488487004406e421f809a2572107c9cb076e0b8406e41eb83f60a920e8c20900c106e6079835e836b0ba41214157836a077c0428157029600442cd85a1064e0ecc06582f500c600f40178053006e06e420a85190cc2199c3298445061e074c18881f7059e05cc337818907c204140738141003906e6042814b0022012402a8930836b02140a58011028d05460fd815082af0214254804900aa032c09f85951259051e024805511f902162558085029a0dfa042c1b90796018c0a3826702ae015401e8a99009e257c0da89d903f60ee404241b58e9216ec056814101de07cc1d981f70f25055e017828f02861c9c21880550f8216c454c414789520ae402a8472822706dc19840ff8856113408b40ed867e05c2031c02f00c6015401780ed08ca13ca076c02f09ed020e17d8245005e141423a855b0a4e15342f581eb04c2186c04180f7088e047206fc5f501bb011c48e40c78092246a062c3b3022500f601e87450eba150418b405d805e0d04173808b028e074201ec05d0079018e02a8a4680bb1d1417e84eb00c61d7201ec02f0e8a0bf427582d101da1d740c584c501be00f42f2402f805e055c0628020805f031c02e83d3005e058c172840b0365031602e80af0572031406e8013000d03760ab80c7036a0372062c0ff018e06d40ab80c502b3129c2558a72818b055c02e80c5041e29720abc157018e05620dac09500ba02bc1e9802f0a1206d41c3815b0b5a0504074415980ba0f4c01782e70e9217f404382f282af031c02e8749005e01741e981b308d9031e14f805d805e01741e8850d0fbe055c19682e507061f140ac83f1018d0566017805d07a214343ed832d0fbe0e0c3e282e502ae1854335815909c2087c01080dd85b203721c1c05d0a1a15c2063c4b1018d087e017805d07a20b9419681570fbe143404a87c507e2158c258862300ba055c30a846c82b314342af839f0b520e0c2948159043d0f7e25684d68797015454b43bf84e60e565568055070b01244974381928a011c555435d809224b21a3c09d042600821a1c2f11276011c54742f180aa0bc2097c12f0239021654c89991526276415288d880c7062c262806301090b7e2a18a5c81ff03fc017426790820d1c173422380aa01ee3f18020804b143c31784290ca212fc3b485a50049017601780ff005e053402e807b150a015456c407b80ba01ec4fc805513c101ee34e805d05be0d7418b826703fa112c03d81fb068501ee02a88f1160e011c4a189b7044601ec1ca426786c2099a1a1c05516110b7e02e82df06860d8602a834980a200821a1c2df04cf2aa40298a2083fb2bac0dcc05515250176017805d01ff0ccc17a859b06920d0c16a405d80ba03fc0dc89e913820b7c25389ec837303fc04a869d00ba07f416f835d04ce0efc0c0851d0bfa088c25a81a7037213e40b3819507020d8440685b1046613942e981928703011c48443318416051408f4267901627620fec3df137d03fe0fe80ff05be099c198822306f301543e8433183fa03fc16f8396861701545634267879629f207fc09503fa00bc34e82df06ba0c5c07f82670446060428e85fd096a0a1c0dc81ab02ce067c266823f06620de413984a7070216c4119804709261ed41858944870325340248b0c86f31474143824d06a616c4119804709261ed4185893a86a70154578433185f20cc42538ac1155624b447189a30b620c4c079874685f32a3c178c0491245099e27a8267094e12ac41f4267805e02c412681fb06f216c41198657040e124c31383b3081e04cc17382e50922071c1c2832706a6128413384e285bf02c417c802e84e701540238946849b015457741fd80ba00dc010811b001e027202ec05d00a20fca02ec10703fa025401782f50b36168402e834907020c7416f41fd80a209cc0fe84ed049a1f8c31e81dd046a16c410384930766)) (q (ReplayFast.packedGroup 6 0x4660738371009224ac255813f1525039e2558a99009204fc49840a1807202840738ab51562267c55b8a8311be05ac4ef40e781260edc06980e7082a0dc447089a115762a140fd829a81cf2af45618a8b065204da069caa9155a2abc4ce80d31501024e4ee89e513ce0f6c4f04039807206bc2628039026a060c38781190a2a05dc2a481af0b92024c09f80550a620fd407340938a9207dc0494183851600e207fc1af0b921524050855701fe08a201cc039026a046602a8101808e250409f843a81ab050410c81b680e3015421d4031871605040b282090ece00ac0f6818300620f64045833d0f060d642158071013102860a0820f036606dc04c81190256084201cc039048a04d406a800d03160eec0048055095d002605080090201035601c813500aa059406a81f7037214c421e831f038308cc22481df03aa18b4332864f071a031c22a41b9827e0184089c0470d2903560b283f5071609140bc8093027e04ac165831f0cae112431383b716c22e0411880d481cf07dc07389eb1352239c56383b705da0aaa073c1f70cae189c5b08449076e03545c08139081e06f2049c29f00aa1f4432b862716c2011c45f88ff0372242a01cc093035604d407383e3022600340c5875d03ee082c11381c105d200e412682cb0582105418f40398142002401c4113858609cc08982db05fb015418f42db80aa10e40fd844884e703f409f837905b609cc179c05505bd09ce0fd827285bf011c48542db80aa09cc02383b5117e242c47f80f30e7d0b0e0d581f702de082c11082c302270b2c2558113082a2bac56382d9935e27bc577815111d50b2e2558352858704fc25c82e906f20a7c160c6570c4e1e44139429f80aa0a3e023894881cf0fd40a085bb01ce00343ae81f7037a103c126c4ab02270d4c0898ac7159e0f6c565411397020ed412640e782820a3c048836701cd024e1fa81750b92131414782290e421e0c0498112851f050410781b3037904d61528023051e293c5228415130e15240fb81af098a232c14d89c50e1e04d214dc3b7053504d65268315064e04d4114428f851e008a07fc72106760a1407f428f8a2a15240d783f5098a0a2c1c58719097a13f412381e30a7e12cc1ad8b45094a0c24201805505960b7a145c1af078a152213dc81113e109963f7817e84c7146c25b402b8056059212dc505024e07d2121c38d018d028e26281ab0eba062c18381c1097215841054041892a0c140518265008105160a280870aad08a62ac808e843f0edc32d42198232096c108c27b047d06f608f81bd023106ce07d842b090a06ca04cc141036e026408c420f890612341ee80ee820b136400a40dd80aa0372016c40b005a0412012c07d004903ae05780ea840f0b4451f4015818a0054103820f14821654202420f8b2a015416f4207818a081c10880c500aa081a0adc15b148505960a0820903da13741e4415b804608ba00ac015021f00bc062c0230151005600a882d006d029e1c680c0812711a421540158046043c00a803d014d00560878015012502fe02a8a4e812701541144015821e08641078165021e041c0318055130e293c4658a410066105422083910d160054330865d00ae19342f7805f138a03cc05f87870126292c2b988450b5e020c526405f8572050402f85bb0e92103c0ad842b089a07cc0d9811703ee031210cc055147d083e0b2810f041e084602484651235083e02a810e81ff03fc0894187889a10aa0b2c10f0046029a087c517041e008c5328a4514de29544c68a7714ba00f4119810f0722233c10889cb08fa03cc53a87db07160d3c10c83730766061c0fb878f02ca29ca10cc98d14aa008c532865d0bde1e1c0418a72842329dc52a8a45046600f415c8a5d075e017c53a840f04221a94345420f80462994103ca4501960a7a0f5c235004d05ae1de81ea826f098c09b40d383f6034a09bc43708b60eaa091c329039d038e20c823501c503ee233842b091a0f72011c023026e083c011803301f6083c0118123006504de058813702b320ac503413780a202c401b40fb806a0a3a063c24507d500ce5208035148d009e1de8206804b05ac0124023813603ec04a80fb041e00cc0118a4f147e271415d8a450652073c5268245018e2904522832905ae232c176878d0c8a10142f0898707d6009c1cd8452804700cc41d8033041e290407d80230a1a0f5412181f50809008e52282bb149a014c01b80c70ea628fc5278a410046232a063c5f5018d008e19482ed0f1a012432286490c96246c2f082190c5604dc0d3802280670154019405f8ea6017c00a40df857606dc343825b047e08143aa403381f60b0c01989cb043e037c1b082bb02b2027e04f816a81bf295415d828b01be233a145c36114ee0a2c1d983bd14ea14341c58443084a0d3c2a5855b02b10a2e17682db0c8a192c2f0862b131a195c2c7802681e30ef40784033806603ec15d80de84fb0aec19a4033843e0b0c46780fb05760374075800714ea129c539803302d60d82019ca55057629dc11985b106c2017c20785770d421a9c58a84450ec200cc0eb405f828206dc343825b00be08fc13e8088840714341ea871e81f703ec524805514e203ee07d82a48247015452e40fb81f6083c09189c5076e080c522412380aa0a2c07d820f14ba272c1db84a714e61d740c584c50582) (q (ReplayFast.packedGroup 6 0xf401a823300aa26bc4f788eb03be075431683f901820e341c980c715d902165788055153100e601e803500720214049c30b14f9021604282d903f900e6578808515a1005600a8a608067005c065802a8043096401b4017805600d400b803300422a3402a8ae6804300ac01a8021151e29f454c846d006a02b44cc89d9076e0dc428c8a930cce152422281f707cd0086028802b006a00840d78549006e02b4185805515e226bc0e083c4804300ac01a8021158e2b2c56883710f7100860158055006a00845788aeb015a08cc4d789ef0952077c1db802715da0754577862d0cca04d41b94033802e00ac01a8a5d14a200cc52d8a63004615240fb80530f960edc1494017802e15240d781e307ad005e0158039002e024c54d8a9f00a62a6c01b899b03220124492811914fe0544551838b00020c841fa824502f20e8c3ec409380a2005c01c80a9005615b401b80ad00aa08cc00089b313ea077c02381d5127a18b419083f916c60e3406080c311da04843e44017807202a405c8017065e035402980e2802f02e401c80a9005600dc05680d3002e024c4eb4017876e0dc428c801701b22382049c7a7012612a44f1803100c20e340fb8b77164e0f9a069c7f5076e05ac06940b980a200e4054802b01720afc06ec0550002011c49a832104de06d45b140b9805602e41198055017f0edc00080bf0ade0c8404c40bf83be0754313862d162a10ca05cc02b017202b401b40b980aa08cc000897f03be011c0ea890b0c5a0c841fc866516c60e34061863f02422084039838b048a0e8a01cc0b900722a9205cc02b017207745578001006e02b44f383b70ade01241908930817300ac028829f05a60382054c0a9005603142a481f7017e03740288a3f0172079439440dd8a9207dc01b80ad01ba29144e28415043e04e407a843681bb000416886570c5a199406e832116c60e345bb864f0f5102fe05f8a76826f077c037c1fb00de074a09ac38d0061046606c88da8207014c10940e395362aa40718aac8203008c53340fb84fe29f2076c1af00c7018c0a080ec81ef0e2c1fa868302f20974134811c813712a4255845500aa2a52031c1750aae0a14076403187160fd412280f702f100ae018802b0136018c553409b80aa00ac018814d15fe00ac0808104810712ac578813f051d00ae04d80310056020c01b84ab06c204640298a8e810700ac21880310136050c01b814d01060cbc115826700a62b6456e8adf0b6208dc3e04083829a099c0a1803702ae0d845548aad049e2aba015c02b0136020c4ce8147027e1162041c02b0136020c02a843c810704fc02fc055013100ae04d810301f6040c018803d164a053402f802b01fa0e2c3ed834f013612ac0ef811913b22364079808302760eb41c78738823304fc08c8185023f01241004119830a10b2081c03100be026c08182fd00aa12a40c28ada820700c40a68b2500be00ac1c587db069e026c255810300aa077c01e88eb13de2bc411981d50c5a0fe4060839301062bb2081c7db0666092c0cb810303be08cc0ea862d0cca0bd417283b306e60e3416a4103827e0a7a02fc09b0062017c081899d02ae265a081c05f020600c402f809b02ae10f409f8099808e23fa02fc031007a026c02f809901f72a04073c4ab14fa04fc23b4099829a12ac0ab8a8f15522ab455788dd027e054425489dd1556050407684dd05ba05bc0f9405f8136017c17e803105ea04fc01882e3066e02641f0848d0cde10ac16781450699026617182e5066604fc01e81410caa0d5426e82a303e606f40b483fb059d017e018814d007a026c255815701322bbc4758af115d6054402f89ee8133026c0ef803102ae04fc147823303aa18b433282f5027e0b9417183b306ee0dcc207838d059e0c741a680990289026e018814d020a026a047ca9d00aa2be2018c08f00622a6c52184ab151a04fc09e408f806208bc02a805b89562b9c09f8047127900e602a8afc806300c401b808f0062016c01b8039017203560ee805308322674540823503be1dcc5988243155502e60118a4f147e152438781f70e662712050c449027e242a02dc03100b600dc047c03900a62a9a02dc0310072016c01b808f00a612ac06c8a8e811f00c401c803700a62ab4557802111ba0ed4138865f04262c5409f82b1151d016e01c803102b100e61b08031826a00e4018800d09ee00c43d28119007200c400681350f4a023c02d8aa7156a2ac455b8a830246277a02dc093076e034c073841506e2028402d81fb1575023e00680d5081e03ec0dd81f709ee016e047805b1342269c1ed89a480b7016c05083e70c5a199428c868b076a2a5a050ca8507b62a2202dcac31516016c54c408f955a26745408a8f00b70ed40c74031807204d401881af0a9207dc050870f00b6267c54188df13be077c14884a9071a031c559405b80b60edc07f80b9132e269c20a821f165204e4116808f023e045c19d818681730edc05c84150a320a6c33388d7088a0f9a05cc3b71516239405c829b061a1e0207fc99d11ba2a040bf81df0bf1016e25484ab13c6016c4ec40a181fe00c601c8135014200c409b899f1506237c4ef81df09522acc0638061071a089209bc0a1023300c401c8135026e0edc08c816b933a2a040ef84a91556031c030838d03ee1f5209bc9dd009212ac483813f13b1) (ReplayFast.packedGroup 6 0x52010c005005e00542548005003e04fc1c0401f805e142432c83a10c6a119c00f83e507fa0ffc1678523098e2d1200fc3a100da14241fa85bb0caa05e42d585290a46097c12b8261002e044416483de802f050408b401580462992004c10f000b00242558015000a0ae403e801700120054002859502ae0bac02a8017801200540028595085a0014004801f0196005a00fc005002a16541a24017802a00140048595027e044a004c009000a05340828a4880130154002814d0011003621081f1025d00260828a70800b002400a8005107a0034152815f0012009c002c00d00120404002801500fa005c0af88310029005e00b84a900aa2c0200bc051002a00e401b400d80120054006883d003e185c2a481f7000a1aac41e81af006a00ac00b8021107a0e9a00bc0050d5606bc00b8036805715240fb81af14aa296452887190af213142d7832100e5007e0048015001a00ac2a481f7000a1aac41e8041003e00dc02980b68083299453480530aea262c0cc84fa8057005400286ab107a15240fb81af004e00ac00f80370952018c555402b949629341da84fb130d009e00a8361003f001435581af002f02b42ab84fd035900360048015002e009c0068a7f150a2a0419480530f6e12a43bf8065150d003600b80270012005400684a910622b52006c017004e002401a830b002a001403e84a9001a007c015883115c500ae25f82b300fd007e4188ada801b12a406e800c802f002400a8017003e00ac2548831154100ae01a8005002a00ac5498a8f065201f454b8217143202b4106877f13b100ae00a84bf0ad212a4015805300771fec5a2402b8952001403e803700560edc1708395026e00ce0a3899c805702b4002807d0072278a00fc0231485005e0048015018a005c02884a9000a00dc03e805500722bea00bc009018a005400b8361000a01f402a803908a9005e00080150952014400683b70ade0c6402a800500fa02fc1168017161616140374017897e141c00c859f003e0df2006c03700aa02b4002807d007227ea004c00d0012005c52384f7148e00542df815e802f005c00680090956015400a8ae90b7e029200bc00d0012005c53c8301027e0caa006c00d00120404019802b09ed00ce02a8009020210ec006802b87d20052006c0090202003427b8009001a040402d815e801b002408080550876029400a804109bd002600a800900e2020400b803b0bae005c1cb800d006e15240fb81af074e00862548ae50e3216bc019400d827e00340764017835e172428a8549002a008401580170112073403381f881030024103407381da00cc01b4071801201c40138073072e0024038813f00aa11da03fc329042e0e62039c05b00aa17c2038c009004e0e9c18f805b87da0052013c02314a50026013803700a60024532805b1535009e00a802700e200ae0d785c90a2a152425f850b071609542da802a804f002400a802702b601cc2858b5300aa0bfa039c0150012056c0398039017501ce00a800900aa009e53280270a162d4c208402794ca10445328041016d0026004802708d900ee0d7803a80c71c642d780330c0d00ae27f812503e201fa013c01500c60024013850b16a60e2c25f83f5048a00ac0f881790b4e16440b2805501b6103c00c855b0d060e3404081d906ea187408a4063802a018c038c1af0a92145400b85c9011207340de8067897e1c6427e84c50af613440e484ce80c700240138063002a00e406d813f023d018e02a80088083167c00c8507097e0adc09f8007059a019c23c884708e2072c0d28109052e08e406b40398b3e141c25f83f5007205d40b981ab031207c406b86b08073167c283852503e21f4a010c4bf06da167c0a984008013009c00a80210a162d4c20b83610042009c004803880571f0c1c5850b097e09140c5875d077607c40bc80a30b4e01042c8801f04290026122818b077600240154039802a142c5a984550a162d4c25f80190b3e0e341c584ab11d60fd4122855b0d0607c40bc81d904c2148408b8127087a059409c811513de07dc0674021804e008400a84bf0ad2105c5a284a90ff500861b08027002a12ac243845515de141c00c859f07ea0ed41c6863f0cbe199c3448445007207dc0fd89ef0042109c048403983a614e40ec84ee80670ed4264853a8043050401081b6805700342574017835e005a013c0230a9207dc0d785c9002a13041fa8719048e13f426285b50b6e0c9c0bc85a709a2068c03181bf004e0154526826d1495009e53a826d14e5008626e81f0802f05042ac4015804200542968021002a01c400b8027006d008601580cb002a00842354027802a20d2010c015004e008428a81770a9207dc0158015015a005c019899f13be077c18180d911bd00ce0568055136a27dc23181df06060572010c0150042009e23f8a82804300ac00a80170042009c0568033133e277c0ef84a91566018406380d903ee0e3414888de806702b402a8233136a27dc0ef81d5008e18b4254894107f22c0412283eb014e0572013c08f015a009c5588aa713be048c55a4027815a08cc02a8aff13ee009c5814021956e015458240178056041c3d18015805600cc00a8035004100560198017029a00ac01a8015012600d4056814d007202141c587db01522a3c1fa82fb048a0bc40bc812b000210741d180728153)))) (q (q (ReplayFast.packedGroup 6 0x6c04184d50b4e021200dc02f000a0ae45a7859500ee125c03e84bf032a066c0cf801b0c7a0604039851d002217f408d81f7051a069c24484b5005213e402e8327010e0d2c116802103ae189c31481330c32064c25384e7157100860eb862d0c52199430c819315220e3c0108a96803702b40178005033e00f4038817302fa022200cc07d003202bc01540198032028c0d0809a803300d402b807d097e006c0028019004a008c285849d02da17340f785a701321642011c01b000a01f400c8025097e008c00d80050826006c002807d097e00040528099012e027c26a4025847208ec0c6816705520d4428e401b80fa0aec31980248033006c00c403580fa00d449c80a1064602a403e86510c5e013c3b4403580fa029c01a8323015e01a400280090ca218bc1e083b0815f12fc027850709a60012054c00500d3003c2094035814e01f425f8095000a24fc01a841309a6060428e80a50a0e059c1548351013201a2053c4bf0142135404a8005127e00d4052c4d30afe15f414040a18142028e04a8004814311e425f800f0ce613542e685a703dd01f615b82b500fa002204fc1290699026e02a813c8133135426883630935024e30984b481230ad41d080c70011023e2f384b4810b060428e85fd078e098a008c011030202140b94089891607ca042c01102e20a0c0d8819b0551020e0be867702cd0206008818107de007203fc391051101ee1de81fb04c9019e193806680e307fc038407389a6142c0114071840a0aba011c4d30302141c38e8613004501be4ee824905bd00ee3ce8610804f00ec0134063876a18fc13a80f900c6197a036c4a7126d010e0288047008501165128045125d019e20a8b7716860c3a032c065094e0be2032c4a7006d018625387e11445006e00d847880b7011c0248a8e80a7011c029401b8036113a029c055127901360ec8166804f1424013837a8097011c02889148073241c02489dc806f015424c403180aa1202011c36b08121c7200ec023003900ae57384a715f5007600e802b12c50036150800c804f14140fa4017815a005a011c04d0071005600a8010801300240084005800a004200fc50d005e0aec085815a8023007c0088022803f00dc008c4ab002204c42558011009a1172008c0d9002212ac1bf801100a6012c00f80b1004e007200fc011003e014c018805b00aa0182031c6890739018615b8061052a25ac4b283b505c20072030c96512da259c1ed837112d607444aa405b87da014a027c2bb0386027a008c01f00a6012c00880b1095625c401388fb008e258a008c01f009600c402784ab12e20adc4ba803900220b843a983b712ad013e4b1801f809e0134029801f009612ac54780b1004e00aa00fc04d009e2a9c2558a8f0062014c15b801f052a016c556401f80a6144c00f803100b62ab40e8806113ba07dc1db80fe80b700ac55383b505c2105a029c053095225dc02a896880a7013c254814e8097012c1b085e912c5010e2538916806300c4020c0370047008c4ad4037809e140a018c031006e11844b0403b8782076a01bc031009e013454d4031806200dc01c846508bd00e602a8824806f0134018c0310956257c4b1814b00220072018c4ab08ba052c008804f0057010c4934027802201b2011c05512b900863d089d8803f15a425f803a802b001400a80b108da008c00280150162007c1114015803e009c00a85f10041009e00a801f027e11dc00a8023803e2a02010c01f147d005602a801f0042295418f8005002a0022010c01f0042008a00fc0050012007c15d807c803f009c00f802b00620014058803700a6105a018c005004e02c401b8031046a00ac0578001003e050c1f98103058e0c84086829d0bbe03f409d81e10e6e1e6420d88dd01e62672018c005004e02c401b81dd0057001401380b106c1009e0028009087e009c00f80d90056001415d85f5080d00ae00282bb008e17d425580551275009e0158009004e007c1c58039013600c41fa824500a6096c0bc803701ee04ac12b811c807312ac178402b804e007c02a8005001204fc02484a9005624b2013c01f00120014013841709522aac015c3a10061009e00f8009004e0e2c00284ab0136126401883f5048a0e6c1cf825b02f20e8c1e685ab032e140410e40278012007c0138083046604fc04c81df03aa011c31688bf07f20304254838d018e2512013c01f0012001401380eb13b9009e00280eb008e028200fc009004610fc00240158a1a0f5a004c005012a005400284e900120014017802714a600bc25484ab15aa007c56240278516008c004801500aa039a004c015000a13a41458009000a00ac013802f095212ac550801f151900ae01380150012001425484ab007200ac23640399572007c549402b801212ac25483f5002a0014194803901b62a6454b81cf13b216ec32a81790b5600ac1784039827e007c1ae402780aa0052004c28b001100560028095000a0054058807b000a00540588037051602bc058802f06c22a6c5578aad155207ac4ee4015802a2954540802189562b1c09f87d0802b0a2c0108005005e005420b8021000a00bc00a8455004200140178015004e12ac5788aef15ce2bac07889ee804f0fd42dd865502f216ac01383610057001415d85f50a12050406f812b002e114412b860e804f0084002802f095e) (ReplayFast.packedGroup 5 0x11402884348003000401780150b76046c2fe83890406020402e801f000e14741e783c301ca006c0cb4007802a000408d8081000e00bc1c482030b7617f402e801f056a004c0a480950039007e0c083890a3a0ad42dd848d091e0c24244835700e21c6a00ec02b085e00a42848751076200e42018488802700f401a848d090a00aa003c0010a3a081408d800f07120ad42dd814104fa00fc20f800702c600f4016840d0911001e0178059003601e2000c009002a09240128013008e0124004801505760074003800b11ba0bb400f8095057a002400a802f030214540008826803f002400a82bb000e002c46e899d003e01ec1df40258012005415a83428027004c0048015003e00bc1c48181117a0094048860b124600c447e82ed00f624bc0ed826b000100960048015125a129c15a892280270aec0038009002a004c01b8009002a004c0058055003e00bc28e81f7004a22fc176894911fe0d8413b862f128e150402c4025801200542fe851d03ee069c0c08013001608cc32b86290c32064c0ca80830c720094018c515003900962b4802f0002129c01840098012015c01782bb004a00cc0294025805e0aec019892480130094004405d835206ac0bc405780ae00bc0238154804b058402e802f0049017602a805c804b12a402f8aa0803f009400f806f0029009601789f5003f009415d8033003d009600a802f0049017e2558091151901760178a65095212ac57d809115cd009e0ff820502f100060008026809f00041a5403f80020d9201ec00101dd00e6000831a806b0004074403380021dda015c001097500a6000837a800f0004003402182fa024a00cc05f0065000600c80290002046c0178021018900a600c8161002a02c401780b2803f0bcc01c4009803e0022012c05513b50086004843f000900660668004801b0064006807d097e028c1248389016a01cc5b68b5700ca00841df8381004623cc03f88c280470bb413a8391028d008601b8472801b003403e84bf0146092405a8b6d01f601b4024803e803301f425f80a30032003426980950a0e09e45644019814601f425f80b509a602540398b570492141c00c818105ae17f4010851d00461254280808e80470e2405580230a3a07dc14181b10a5e022c10581390c261224174827b0b0e0ef40964023961e129c579402187120bbc043851d00360cf4242846f038e179c244401b8a021acc34c4019833605ec1544011805e0ae402e819d05c60b9c1b48074801b00640178005003603340178005092e165415c807d097e1ddc0c080730a3a00441468533096a17ac19284cd001a020c042401b805e001424b8595097e)) (q (ReplayFast.packedGroup 4 0x198c12989a7132e1fe40eb402391ba006e00d80491179006e014802700460e1200cc00f0052009c00d83910031006e007801908f6007400a801b155a007400a800f003624bc28e85fd050607dc0058027062600ac016401b803a14742fe82830302003c0058029004e00c41888033038a13f4017801b062622f4498892b02a2241a019c181004212d4157851f02cd00be0c08029038a13f40174031803a005428e85fd050607dc0c0800f001600a4013802d038a13f4015802f803623745578aa902a22772016c1810d32008417482af058a059c32181d9017900ae01481c509fa06c404e80490022019c498401d800214740c0800f0052009c15e879b075a007400984a713462b044968a870056144455f81e7050e0a342698ab9096a130c55585b106261f3a015c00b11c614742fe828303ee06041d7824513c60abc0268290803b00a4013879b0302002c25388e305da09d400e8767157d00a6000801f148e092400085ca804f0094000800500b60924491402580020ad4002401f80020584002401d80022acc3cf89e28027000400280130492014a00ac00101a20012004c38909120c240c0806b091100060008008802706041f781548003000400a801303020fbc1bc401b80e21c6c0134013802628fc0c083ef08f5004e0b08014800f) (q (ReplayFast.packedGroup 3 0xa641c485fd00060d1c0068011047e021c0274003801600040be82410a3a086c0b384a3000600841108489054e132c1c482ad03fe1454150829900260f8c00481c708060dbc2958511001a08f40468097064e103c0038b3b0095003e002800b0236003c01b4015808e002e002800b0235001600080048017000c013801f001601040828a49021613f425e80150026129c19683391052292c06484f104a20e9200ac00b003e041452484bd000600a44c380270722018c52682f71071002e0058003004e19a400680608017007400a851d03ee003c00580190026006c0118aad004e0bb401482b1076a09d432583910c56) (ReplayFast.packedGroup 2 0x128081000a003c28e800703b207dc1248003071217f41fa805d0d0209840f480090016005403680010076074c31684a707f2243406089048017002c00b80428013002c0238696800f000c0c085fd02ce06ac157400382fa0fbc0be82410542))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19962 : (runProg 6 (evenMask 217) (s19962,get4 s19962 0) p19962).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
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
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h67 h74 h83 h85 h89 h101 h115 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s19962 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5964 u74 74),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u83 Z1395 83),Z7380,(R u83 Z1395 83),(R u83 Z1395 83)⟩,(R u112 Z2275 112),Z3432⟩,⟨⟨(R u5 Z315 5),(R (R Z6464 u85 85) u101 101),(R u5 Z315 5),(R u5 Z315 5)⟩,⟨(R u96 Z1602 96),(R (R (R Z7635 u85 85) u89 89) u101 101),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u48 Z2471 48),Z3828⟩,⟨⟨(R Z614 u74 74),(R Z6910 u74 74),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u116 Z1858 116),(R Z7800 u101 101),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u118 (R u116 Z2878 116) 118),Z4600⟩,⟨⟨(R u116 (R u83 Z1019 83) 116),(R Z7188 u74 74),(R u116 (R u83 Z1019 83) 116),(R u116 (R u83 Z1019 83) 116)⟩,Z2121,Z3139,Z5430⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),(R Z6072 u101 101),(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1446 96),(R Z7430 u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2331,Z3531⟩,⟨⟨Z380,Z6568,Z380,Z380⟩,⟨(R u96 Z1648 96),(R Z7657 u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2515 113),Z3867⟩,⟨⟨Z671,(R (R Z6971 u85 85) u89 89),Z671,Z671⟩,(R u118 Z1969 118),Z2991,Z4903⟩,⟨⟨(R u118 Z1140 118),(R (R Z7234 u74 74) u85 85),(R u118 Z1140 118),(R u118 Z1140 118)⟩,Z2170,Z3190,Z5662⟩⟩,⟨⟨⟨(R Z192 u67 67),Z6236,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R Z1515 u89 89),(R Z7502 u85 85),(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u48 Z2363 48),Z3632⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z6728,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u50 Z1726 50),(R Z7686 u85 85),(R u50 Z1726 50),(R u50 Z1726 50)⟩,(R u113 Z2718 113),Z4012⟩,⟨⟨Z761,(R Z7009 u101 101),Z761,Z761⟩,(R Z2026 u101 101),Z3035,Z5000⟩,⟨⟨(R u96 Z1232 96),(R Z7296 u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2218,Z3262,Z5746⟩⟩,⟨⟨⟨Z287,Z6348,Z287,Z287⟩,⟨(R u96 Z1557 96),Z7527,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u48 Z2409 48),Z3701⟩,⟨⟨Z550,(R Z6825 u85 85),Z550,Z550⟩,⟨(R Z1812 u115 115),(R Z7715 u89 89),(R Z1812 u115 115),(R Z1812 u115 115)⟩,Z2807,Z4276⟩,⟨⟨Z883,(R Z7109 u85 85),Z883,Z883⟩,(R u112 Z2067 112),(R u116 Z3086 116),Z5182⟩,⟨⟨Z1316,(R Z7339 u85 85),Z1316,Z1316⟩,Z2238,Z3351,Z5836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z5998 u101 101),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u83 Z1406 83),Z7401,(R u83 Z1406 83),(R u83 Z1406 83)⟩,(R u112 Z2285 112),Z3437⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R Z6480 u85 85),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1606 96),(R (R Z7641 u85 85) u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2475 112),Z3852⟩,⟨⟨Z621,Z6922,Z621,Z621⟩,⟨Z1866,(R Z7813 u101 101),Z1866,Z1866⟩,(R u113 Z2927 113),Z4668⟩,⟨⟨(R u116 (R u83 Z1024 83) 116),(R (R Z7204 u74 74) u89 89),(R u116 (R u83 Z1024 83) 116),(R u116 (R u83 Z1024 83) 116)⟩,Z2134,Z3152,Z5505⟩⟩,⟨⟨⟨Z180,(R Z6140 u101 101),Z180,Z180⟩,⟨(R u96 Z1457 96),(R Z7434 u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2340,Z3557⟩,⟨⟨Z404,Z6598,Z404,Z404⟩,⟨(R u96 Z1652 96),(R (R Z7663 u85 85) u101 101),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u50 (R u49 Z2531 49) 50),Z3873⟩,⟨⟨Z697,(R Z6975 u85 85),Z697,Z697⟩,Z1989,(R Z2997 u114 114),Z4923⟩,⟨⟨(R u83 Z1180 83),(R (R (R Z7240 u74 74) u89 89) u101 101),(R u83 Z1180 83),(R u83 Z1180 83)⟩,(R Z2184 u74 74),(R u118 Z3201 118),Z5684⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z6282,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨(R u32 Z1520 32),(R Z7508 u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2376 112),Z3645⟩,⟨⟨Z519,(R Z6785 u101 101),Z519,Z519⟩,⟨Z1751,(R Z7690 u89 89),Z1751,Z1751⟩,(R u118 Z2770 118),Z4080⟩,⟨⟨Z768,(R Z7015 u101 101),Z768,Z768⟩,(R u48 Z2032 48),Z3044,Z5046⟩,⟨⟨(R u96 Z1241 96),Z7311,(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2225,(R u48 (R u32 Z3283 32) 48),Z5788⟩⟩,⟨⟨⟨Z291,(R Z6370 u101 101),Z291,Z291⟩,⟨(R u96 Z1561 96),Z7536,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2429 112),Z3710⟩,⟨⟨(R Z560 u67 67),(R Z6836 u89 89),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1818,(R Z7741 u101 101),Z1818,Z1818⟩,(R (R Z2813 u51 51) u53 53),Z4476⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R Z7115 u85 85),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,(R u112 Z2074 112),Z3105,Z5192⟩,⟨⟨Z1351,(R Z7343 u89 89),Z1351,Z1351⟩,(R u48 Z2243 48),Z3394,Z5852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z6020,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u32 Z1420 32),Z7407,(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2306,Z3460⟩,⟨⟨Z353,(R (R Z6502 u89 89) u101 101),Z353,Z353⟩,⟨(R u32 Z1636 32),(R Z7645 u85 85),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u112 Z2479 112),Z3858⟩,⟨⟨Z650,(R Z6934 u85 85),Z650,Z650⟩,Z1924,(R Z2942 u89 89),Z4732⟩,⟨⟨(R u116 Z1031 116),(R Z7212 u74 74),(R u116 Z1031 116),(R u116 Z1031 116)⟩,Z2145,Z3156,Z5558⟩⟩,⟨⟨⟨Z184,(R (R Z6192 u74 74) u89 89),Z184,Z184⟩,⟨Z1483,Z7452,Z1483,Z1483⟩,(R Z2346 u101 101),Z3564⟩,⟨⟨(R u65 Z450 65),(R Z6620 u101 101),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1656 96),(R Z7669 u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u116 Z2674 116),Z3877⟩,⟨⟨(R Z718 u74 74),(R Z6981 u85 85),(R Z718 u74 74),(R Z718 u74 74)⟩,Z2009,Z3006,Z4936⟩,⟨⟨(R Z1198 u85 85),(R Z7253 u74 74),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R Z2188 u74 74),Z3222,Z5706⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),(R Z6304 u85 85),(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,⟨(R u32 Z1533 32),(R Z7512 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2386 112),Z3660⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z6803,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R Z1761 u114 114),(R Z7696 u89 89),(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u118 (R Z2782 u114 114) 118),Z4148⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7043 u74 74),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u48 Z2045 48),(R Z3050 u115 115),Z5061⟩,⟨⟨(R u96 Z1247 96),Z7317,(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2229,(R u112 (R u96 Z3310 96) 112),Z5810⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6396,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u32 Z1578 32),(R Z7542 u101 101),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2433 112),Z3760⟩,⟨⟨Z565,(R Z6859 u101 101),Z565,Z565⟩,⟨Z1845,(R Z7747 u101 101),Z1845,Z1845⟩,(R Z2834 u115 115),Z4516⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R Z7129 u101 101),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,(R (R Z2105 u9 9) u33 33),Z3121,Z5267⟩,⟨⟨(R (R Z1357 u74 74) u89 89),Z7355,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,(R u48 Z2253 48),Z3413,Z5864⟩⟩⟩,⟨⟨⟨⟨Z158,Z6046,Z158,Z158⟩,⟨(R u32 Z1432 32),(R Z7424 u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2314,Z3521⟩,⟨⟨Z366,(R Z6532 u89 89),Z366,Z366⟩,⟨(R u96 Z1644 96),(R Z7651 u85 85),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2483 112),Z3862⟩,⟨⟨(R Z666 u69 69),Z6944,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u118 Z1962 118),Z2959,Z4750⟩,⟨⟨(R Z1121 u54 54),(R (R Z7228 u74 74) u85 85),(R Z1121 u54 54),(R Z1121 u54 54)⟩,Z2164,Z3181,Z5603⟩⟩,⟨⟨⟨(R Z188 u67 67),(R Z6220 u74 74),(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1502,(R Z7466 u101 101),Z1502,Z1502⟩,(R u48 Z2359 48),Z3615⟩,⟨⟨Z475,Z6704,Z475,Z475⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7682 u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z3980⟩,⟨⟨Z724,Z6992,Z724,Z724⟩,Z2022,(R (R Z3023 u51 51) u57 57),Z4984⟩,⟨⟨(R u32 Z1218 32),(R (R Z7269 u74 74) u101 101),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2205,Z3253,Z5730⟩⟩,⟨⟨⟨(R u5 Z249 5),Z6322,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨(R u96 Z1547 96),(R Z7520 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2401,Z3682⟩,⟨⟨Z541,(R Z6819 u85 85),Z541,Z541⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7708 u89 89) u101 101),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2787,Z4192⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7070 u85 85),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u112 Z2058 112),(R Z3078 u52 52),Z5158⟩,⟨⟨Z1307,(R Z7333 u85 85),Z1307,Z1307⟩,Z2234,Z3335,Z5825⟩⟩,⟨⟨⟨(R u5 Z302 5),(R Z6454 u85 85),(R u5 Z302 5),(R u5 Z302 5)⟩,⟨(R u32 Z1582 32),Z7549,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u48 Z2457 48),Z3821⟩,⟨⟨Z591,(R Z6890 u89 89),Z591,Z591⟩,⟨(R u116 Z1850 116),(R Z7769 u101 101),(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z2840,Z4548⟩,⟨⟨(R Z1015 u52 52),(R Z7174 u74 74),(R Z1015 u52 52),(R Z1015 u52 52)⟩,Z2110,Z3132,Z5414⟩,⟨⟨Z1373,(R Z7373 u101 101),Z1373,Z1373⟩,(R u48 Z2261 48),Z3424,Z5870⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5970,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1396,Z7395,Z1396,Z1396⟩,(R u112 Z2279 112),Z3433⟩,⟨⟨Z320,(R Z6466 u85 85),Z320,Z320⟩,⟨(R u96 Z1603 96),(R (R Z7636 u85 85) u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2472 112),Z3829⟩,⟨⟨Z616,(R Z6913 u74 74),Z616,Z616⟩,⟨(R u116 Z1860 116),(R Z7801 u101 101),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u118 (R u116 Z2879 116) 118),Z4616⟩,⟨⟨(R u83 Z1021 83),(R (R Z7190 u74 74) u85 85),(R u83 Z1021 83),(R u83 Z1021 83)⟩,Z2130,Z3145,Z5453⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z6076,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1450 96),(R Z7431 u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2333,Z3533⟩,⟨⟨Z386,(R Z6570 u101 101),Z386,Z386⟩,⟨(R u96 Z1649 96),(R Z7658 u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2518 113),Z3868⟩,⟨⟨Z676,(R Z6972 u85 85),Z676,Z676⟩,(R u118 Z1970 118),(R Z2993 u114 114),Z4904⟩,⟨⟨(R u118 Z1141 118),(R (R Z7235 u74 74) u85 85),(R u118 Z1141 118),(R u118 Z1141 118)⟩,Z2176,Z3191,Z5671⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),(R Z6252 u89 89),(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨(R Z1516 u85 85),(R Z7503 u85 85),(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u48 Z2364 48),Z3641⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z6761 u74 74),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u50 Z1729 50),(R Z7687 u85 85),(R u50 Z1729 50),(R u50 Z1729 50)⟩,(R u118 Z2763 118),Z4024⟩,⟨⟨Z763,(R Z7012 u101 101),Z763,Z763⟩,(R Z2027 u101 101),Z3037,Z5001⟩,⟨⟨(R u96 Z1235 96),(R Z7299 u101 101),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2219,Z3264,Z5749⟩⟩,⟨⟨⟨Z288,(R Z6354 u85 85),Z288,Z288⟩,⟨(R u96 Z1558 96),Z7530,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u48 Z2410 48),Z3703⟩,⟨⟨Z551,(R Z6826 u85 85),Z551,Z551⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7727 u89 89),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,(R (R Z2808 u51 51) u53 53),Z4308⟩,⟨⟨Z920,(R (R Z7110 u85 85) u101 101),Z920,Z920⟩,(R u112 Z2070 112),(R u116 Z3087 116),Z5186⟩,⟨⟨Z1317,(R Z7340 u85 85),Z1317,Z1317⟩,Z2239,Z3352,Z5837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z6000 u101 101),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1409 u89 89),Z7402,(R Z1409 u89 89),(R Z1409 u89 89)⟩,(R u112 Z2286 112),Z3439⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R Z6484 u85 85),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1607 96),(R (R Z7642 u85 85) u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2476 112),Z3854⟩,⟨⟨Z622,(R Z6924 u101 101),Z622,Z622⟩,⟨(R u5 Z1880 5),(R Z7815 u101 101),(R u5 Z1880 5),(R u5 Z1880 5)⟩,(R u113 Z2930 113),Z4688⟩,⟨⟨(R u116 (R u83 Z1025 83) 116),(R Z7206 u74 74),(R u116 (R u83 Z1025 83) 116),(R u116 (R u83 Z1025 83) 116)⟩,Z2135,Z3153,Z5508⟩⟩,⟨⟨⟨Z181,(R Z6172 u74 74),Z181,Z181⟩,⟨(R u96 Z1458 96),(R (R Z7436 u89 89) u101 101),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R Z2342 u101 101),Z3559⟩,⟨⟨Z405,(R Z6602 u101 101),Z405,Z405⟩,⟨(R u96 Z1653 96),(R (R Z7664 u85 85) u101 101),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u50 (R u49 Z2532 49) 50),Z3874⟩,⟨⟨Z705,(R Z6978 u85 85),Z705,Z705⟩,Z1990,(R Z2998 u114 114),Z4927⟩,⟨⟨(R u83 Z1191 83),(R (R Z7244 u74 74) u89 89),(R u83 Z1191 83),(R u83 Z1191 83)⟩,(R Z2185 u74 74),(R u118 Z3202 118),Z5692⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z6284,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨(R u32 Z1522 32),(R Z7509 u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2377 112),Z3647⟩,⟨⟨Z522,(R Z6794 u85 85),Z522,Z522⟩,⟨Z1753,(R Z7693 u89 89),Z1753,Z1753⟩,(R u118 Z2775 118),Z4084⟩,⟨⟨Z773,Z7019,Z773,Z773⟩,(R u48 Z2035 48),(R Z3046 u115 115),Z5053⟩,⟨⟨(R u96 Z1242 96),(R Z7312 u101 101),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2226,(R u112 (R u96 Z3300 96) 112),Z5795⟩⟩,⟨⟨⟨Z293,(R Z6372 u101 101),Z293,Z293⟩,⟨Z1572,Z7537,Z1572,Z1572⟩,(R u112 Z2430 112),Z3742⟩,⟨⟨(R Z562 u67 67),(R Z6840 u101 101),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1820,(R Z7744 u101 101),Z1820,Z1820⟩,Z2821,Z4492⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R Z7116 u85 85),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,(R u112 Z2076 112),Z3108,Z5248⟩,⟨⟨(R (R Z1354 u74 74) u89 89),(R (R Z7345 u89 89) u101 101),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,(R u48 Z2247 48),Z3397,Z5859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z6026,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u32 Z1426 32),Z7408,(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2310,Z3462⟩,⟨⟨Z354,(R (R Z6504 u89 89) u101 101),Z354,Z354⟩,⟨(R u32 Z1640 32),(R Z7648 u85 85),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u112 Z2480 112),Z3859⟩,⟨⟨Z651,(R Z6938 u101 101),Z651,Z651⟩,Z1931,Z2946,Z4734⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R Z7213 u74 74),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,Z2146,Z3157,Z5569⟩⟩,⟨⟨⟨Z185,(R Z6200 u74 74),Z185,Z185⟩,⟨Z1484,(R Z7453 u101 101),Z1484,Z1484⟩,(R Z2347 u101 101),Z3572⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R Z6628 u101 101),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1657 96),(R Z7670 u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z3878⟩,⟨⟨(R Z720 u74 74),(R Z6982 u89 89),(R Z720 u74 74),(R Z720 u74 74)⟩,Z2010,Z3009,Z4965⟩,⟨⟨(R u32 Z1209 32),(R (R Z7257 u74 74) u101 101),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2189,Z3223,Z5707⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),(R Z6308 u89 89),(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨(R u32 Z1534 32),(R Z7513 u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2387 112),Z3665⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z6804,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R Z1762 u114 114),(R (R Z7697 u89 89) u101 101),(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R u118 (R Z2783 u114 114) 118),Z4152⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7045 u74 74) u101 101),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u48 Z2047 48),(R Z3051 u115 115),Z5126⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z7318,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,Z2230,Z3328,Z5813⟩⟩,⟨⟨⟨(R Z298 u69 69),Z6400,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1579 32),(R Z7543 u101 101),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2435 112),Z3763⟩,⟨⟨Z567,Z6878,Z567,Z567⟩,⟨Z1846,Z7752,Z1846,Z1846⟩,(R Z2835 u115 115),Z4520⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R Z7137 u101 101),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z3126 u53 53) u57 57),Z5309⟩,⟨⟨(R (R Z1358 u74 74) u89 89),Z7359,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,(R u48 Z2254 48),Z3418,Z5865⟩⟩⟩,⟨⟨⟨⟨Z159,Z6048,Z159,Z159⟩,⟨(R u96 Z1440 96),(R Z7425 u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2315,Z3524⟩,⟨⟨Z377,(R Z6538 u101 101),Z377,Z377⟩,⟨(R u96 Z1645 96),(R (R Z7652 u85 85) u101 101),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2484 112),Z3863⟩,⟨⟨(R Z668 u69 69),(R Z6947 u85 85),(R Z668 u69 69),(R Z668 u69 69)⟩,(R u118 Z1966 118),Z2962,Z4848⟩,⟨⟨(R u118 Z1134 118),(R (R Z7229 u74 74) u85 85),(R u118 Z1134 118),(R u118 Z1134 118)⟩,Z2165,(R Z3182 u54 54),Z5624⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z6224 u74 74),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1508,(R Z7467 u101 101),Z1508,Z1508⟩,(R u48 Z2360 48),Z3616⟩,⟨⟨Z478,Z6708,Z478,Z478⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7683 u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u116 (R Z2680 u114 114) 116),Z3984⟩,⟨⟨Z747,(R Z6993 u101 101),Z747,Z747⟩,Z2023,(R (R Z3025 u51 51) u57 57),Z4992⟩,⟨⟨(R u32 Z1219 32),(R (R Z7271 u74 74) u101 101),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2208,Z3258,Z5731⟩⟩,⟨⟨⟨Z261,Z6324,Z261,Z261⟩,⟨(R u96 Z1548 96),Z7522,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u48 Z2405 48),Z3683⟩,⟨⟨Z542,(R Z6820 u85 85),Z542,Z542⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7709 u89 89) u101 101),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2795,Z4224⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7083 u85 85),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u112 Z2061 112),(R u116 Z3080 116),Z5163⟩,⟨⟨Z1310,(R Z7334 u85 85),Z1310,Z1310⟩,Z2235,Z3337,Z5827⟩⟩,⟨⟨⟨Z308,(R Z6456 u85 85),Z308,Z308⟩,⟨(R u96 Z1599 96),Z7561,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u48 Z2462 48),Z3823⟩,⟨⟨Z600,(R Z6893 u101 101),Z600,Z600⟩,⟨(R u116 Z1852 116),(R Z7773 u101 101),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R (R Z2866 u52 52) u54 54),Z4564⟩,⟨⟨(R u83 Z1016 83),(R (R Z7176 u74 74) u85 85),(R u83 Z1016 83),(R u83 Z1016 83)⟩,Z2113,Z3134,Z5417⟩,⟨⟨Z1376,(R Z7374 u101 101),Z1376,Z1376⟩,(R u112 Z2269 112),Z3427,Z5871⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R Z5982 u85 85),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u83 Z1403 83),Z7396,(R u83 Z1403 83),(R u83 Z1403 83)⟩,(R u112 Z2280 112),Z3434⟩,⟨⟨Z336,(R Z6468 u85 85),Z336,Z336⟩,⟨(R u96 Z1604 96),(R (R Z7639 u85 85) u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2473 112),Z3830⟩,⟨⟨(R Z617 u74 74),(R Z6914 u74 74),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u116 Z1863 116),(R Z7802 u101 101),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u113 Z2921 113),Z4628⟩,⟨⟨(R u116 (R u83 Z1022 83) 116),(R (R Z7194 u74 74) u101 101),(R u116 (R u83 Z1022 83) 116),(R u116 (R u83 Z1022 83) 116)⟩,Z2131,Z3150,Z5484⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z6092,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1452 96),(R Z7432 u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2334,Z3553⟩,⟨⟨Z392,Z6590,Z392,Z392⟩,⟨(R u96 Z1650 96),(R Z7659 u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z3869⟩,⟨⟨Z694,(R Z6973 u85 85),Z694,Z694⟩,(R Z1972 u101 101),(R Z2994 u114 114),Z4909⟩,⟨⟨(R Z1142 u85 85),(R (R Z7236 u74 74) u85 85),(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2179,(R u118 Z3192 118),Z5679⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z6266,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z7504 u85 85) u101 101),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,Z2373,Z3642⟩,⟨⟨Z512,Z6765,Z512,Z512⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z7688 u89 89),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,(R u118 Z2764 118),Z4028⟩,⟨⟨Z764,(R Z7013 u101 101),Z764,Z764⟩,Z2028,Z3038,Z5011⟩,⟨⟨(R u96 Z1236 96),(R Z7308 u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2223,(R u48 (R u32 Z3274 32) 48),Z5752⟩⟩,⟨⟨⟨Z289,(R Z6356 u85 85),Z289,Z289⟩,⟨(R u96 Z1559 96),(R Z7531 u101 101),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u48 Z2411 48),Z3704⟩,⟨⟨Z557,(R Z6828 u85 85),Z557,Z557⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z7730 u89 89),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,(R (R Z2809 u51 51) u53 53),Z4400⟩,⟨⟨Z926,(R Z7111 u85 85),Z926,Z926⟩,(R u112 Z2071 112),(R u116 Z3092 116),Z5189⟩,⟨⟨Z1333,(R Z7341 u85 85),Z1333,Z1333⟩,Z2240,Z3355,Z5849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z6004,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 Z1418 32),(R Z7403 u101 101),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u112 Z2287 112),Z3452⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R Z6488 u85 85),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1608 96),(R Z7643 u85 85),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2477 112),Z3855⟩,⟨⟨Z628,Z6929,Z628,Z628⟩,⟨(R u5 Z1886 5),(R Z7816 u101 101),(R u5 Z1886 5),(R u5 Z1886 5)⟩,(R u113 Z2933 113),Z4692⟩,⟨⟨(R u116 Z1028 116),(R (R Z7207 u74 74) u101 101),(R u116 Z1028 116),(R u116 Z1028 116)⟩,Z2136,Z3154,Z5514⟩⟩,⟨⟨⟨Z182,(R (R Z6186 u74 74) u85 85),Z182,Z182⟩,⟨Z1466,(R Z7445 u101 101),Z1466,Z1466⟩,(R Z2343 u101 101),Z3560⟩,⟨⟨(R u65 Z443 65),(R Z6604 u101 101),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1654 96),(R (R Z7665 u85 85) u101 101),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u116 Z2671 116),Z3875⟩,⟨⟨Z706,(R Z6979 u85 85),Z706,Z706⟩,Z1996,Z2999,Z4929⟩,⟨⟨(R u83 Z1192 83),(R (R Z7245 u74 74) u89 89),(R u83 Z1192 83),(R u83 Z1192 83)⟩,(R Z2186 u74 74),Z3207,Z5697⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z6288,(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨(R u32 Z1523 32),(R Z7510 u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2378 112),Z3649⟩,⟨⟨Z531,(R Z6795 u89 89),Z531,Z531⟩,⟨Z1756,(R Z7694 u89 89),Z1756,Z1756⟩,(R u118 Z2776 118),Z4100⟩,⟨⟨Z774,Z7035,Z774,Z774⟩,(R u48 Z2038 48),(R Z3047 u115 115),Z5055⟩,⟨⟨(R u96 Z1244 96),Z7313,(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2227,(R u112 (R u96 Z3306 96) 112),Z5800⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6388,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1573 32),Z7538,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2431 112),Z3756⟩,⟨⟨(R Z563 u67 67),(R Z6848 u101 101),(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1822,(R Z7745 u101 101),Z1822,Z1822⟩,Z2823,Z4508⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R Z7117 u85 85),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,Z2083,Z3109,Z5250⟩,⟨⟨(R Z1355 u89 89),(R Z7350 u89 89),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u48 Z2248 48),Z3399,Z5861⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),(R Z6036 u74 74),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u32 Z1430 32),Z7409,(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2312,Z3467⟩,⟨⟨Z356,(R Z6524 u89 89),Z356,Z356⟩,⟨(R u32 Z1642 32),(R Z7649 u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2481 112),Z3860⟩,⟨⟨Z663,Z6939,Z663,Z663⟩,Z1946,(R u50 Z2957 50),Z4737⟩,⟨⟨Z1095,(R Z7214 u74 74),Z1095,Z1095⟩,Z2156,Z3158,Z5579⟩⟩,⟨⟨⟨Z186,(R (R Z6202 u74 74) u101 101),Z186,Z186⟩,⟨Z1485,(R Z7461 u101 101),Z1485,Z1485⟩,Z2348,Z3574⟩,⟨⟨Z471,Z6652,Z471,Z471⟩,⟨(R u96 Z1658 96),(R Z7671 u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z3881⟩,⟨⟨Z721,(R (R Z6984 u89 89) u101 101),Z721,Z721⟩,Z2020,Z3018,Z4971⟩,⟨⟨(R u32 Z1215 32),(R (R Z7265 u74 74) u101 101),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2203,Z3248,Z5724⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),(R Z6318 u101 101),(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨(R u32 Z1535 32),(R (R Z7514 u89 89) u101 101),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2389 112),Z3672⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z6805,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1763 u114 114),(R Z7702 u89 89),(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u118 (R Z2785 u114 114) 118),Z4168⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7056 u85 85),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u48 Z2048 48),Z3052,Z5137⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z7319,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,Z2231,Z3331,Z5815⟩⟩,⟨⟨⟨Z299,(R (R Z6450 u85 85) u89 89),Z299,Z299⟩,⟨(R u32 Z1580 32),(R Z7544 u101 101),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2436 112),Z3764⟩,⟨⟨Z588,Z6887,Z588,Z588⟩,⟨(R u116 Z1847 116),Z7753,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R Z2836 u115 115),Z4524⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R Z7145 u101 101),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z3130 u53 53) u57 57),Z5312⟩,⟨⟨(R Z1359 u74 74),(R Z7362 u101 101),(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u48 Z2259 48),Z3420,Z5867⟩⟩⟩,⟨⟨⟨⟨Z160,(R Z6054 u85 85),Z160,Z160⟩,⟨(R u96 Z1444 96),(R (R Z7426 u85 85) u101 101),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2327,Z3525⟩,⟨⟨Z378,(R Z6540 u101 101),Z378,Z378⟩,⟨(R u96 Z1646 96),(R Z7653 u85 85),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u112 Z2485 112),Z3864⟩,⟨⟨(R Z669 u69 69),(R Z6951 u101 101),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u118 Z1967 118),Z2965,Z4875⟩,⟨⟨(R u118 Z1137 118),(R (R (R Z7230 u74 74) u85 85) u101 101),(R u118 Z1137 118),(R u118 Z1137 118)⟩,Z2167,(R Z3184 u54 54),Z5649⟩⟩,⟨⟨⟨(R Z190 u67 67),(R Z6228 u74 74),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R (R Z1513 u85 85) u89 89),Z7486,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u48 Z2361 48),Z3617⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R Z6719 u85 85),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1712,(R Z7684 u85 85),Z1712,Z1712⟩,(R u118 (R u113 Z2708 113) 118),Z3988⟩,⟨⟨Z748,(R Z7001 u101 101),Z748,Z748⟩,(R Z2024 u101 101),Z3031,Z4994⟩,⟨⟨(R u32 Z1221 32),Z7293,(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2209,Z3260,Z5742⟩⟩,⟨⟨⟨Z262,Z6338,Z262,Z262⟩,⟨(R u96 Z1549 96),(R Z7523 u101 101),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u48 Z2406 48),Z3697⟩,⟨⟨Z545,(R (R Z6821 u85 85) u101 101),Z545,Z545⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7710 u89 89) u101 101),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2796,Z4232⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7087 u101 101),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u112 Z2064 112),Z3081,Z5164⟩,⟨⟨Z1313,(R (R Z7335 u85 85) u101 101),Z1313,Z1313⟩,Z2236,Z3339,Z5830⟩⟩,⟨⟨⟨Z309,(R Z6458 u85 85),Z309,Z309⟩,⟨(R u96 Z1600 96),(R (R Z7633 u85 85) u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u48 Z2465 48),Z3825⟩,⟨⟨(R Z612 u74 74),(R (R Z6905 u74 74) u85 85),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u116 Z1854 116),(R Z7775 u101 101),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u118 (R u116 Z2867 116) 118),Z4568⟩,⟨⟨(R u83 Z1017 83),(R (R Z7177 u74 74) u89 89),(R u83 Z1017 83),(R u83 Z1017 83)⟩,Z2116,Z3137,Z5423⟩,⟨⟨(R Z1385 u19 19),(R Z7375 u101 101),(R Z1385 u19 19),(R Z1385 u19 19)⟩,(R u112 Z2273 112),Z3428,Z5872⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R Z5988 u89 89),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨(R u83 Z1404 83),(R Z7399 u85 85),(R u83 Z1404 83),(R u83 Z1404 83)⟩,(R u112 Z2281 112),Z3436⟩,⟨⟨Z346,(R Z6478 u85 85),Z346,Z346⟩,⟨(R u96 Z1605 96),(R (R Z7640 u85 85) u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2474 112),Z3831⟩,⟨⟨Z618,(R Z6920 u85 85),Z618,Z618⟩,⟨(R u116 Z1864 116),(R Z7812 u101 101),(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u113 Z2924 113),Z4652⟩,⟨⟨(R u83 Z1023 83),(R (R Z7203 u74 74) u85 85),(R u83 Z1023 83),(R u83 Z1023 83)⟩,Z2133,Z3151,Z5487⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z6104 u74 74),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1456 96),(R Z7433 u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2337,Z3555⟩,⟨⟨Z403,Z6592,Z403,Z403⟩,⟨(R u96 Z1651 96),(R (R Z7660 u85 85) u101 101),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u50 (R u49 Z2530 49) 50),Z3872⟩,⟨⟨Z695,(R (R Z6974 u85 85) u101 101),Z695,Z695⟩,Z1977,(R Z2996 u114 114),Z4920⟩,⟨⟨Z1148,(R (R Z7237 u74 74) u85 85),Z1148,Z1148⟩,Z2183,(R u118 Z3193 118),Z5681⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z6268,(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z7505 u85 85),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R u112 Z2375 112),Z3644⟩,⟨⟨Z518,Z6779,Z518,Z518⟩,⟨Z1749,(R (R Z7689 u89 89) u101 101),Z1749,Z1749⟩,(R u118 Z2768 118),Z4044⟩,⟨⟨Z765,(R Z7014 u101 101),Z765,Z765⟩,(R Z2029 u101 101),Z3041,Z5028⟩,⟨⟨(R u96 Z1238 96),Z7310,(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2224,(R u48 (R u32 Z3280 32) 48),Z5785⟩⟩,⟨⟨⟨Z290,Z6368,Z290,Z290⟩,⟨(R u96 Z1560 96),Z7532,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2428 112),Z3706⟩,⟨⟨(R Z559 u67 67),(R (R Z6831 u89 89) u101 101),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z7733 u101 101),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R (R Z2810 u51 51) u53 53),Z4416⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z7114 u85 85),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,(R u112 Z2073 112),Z3101,Z5191⟩,⟨⟨Z1348,(R Z7342 u85 85),Z1348,Z1348⟩,Z2241,Z3392,Z5851⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z6018,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u32 Z1419 32),Z7404,(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2295,Z3456⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R Z6492 u85 85),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1629 32),(R (R Z7644 u85 85) u101 101),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2478 112),Z3856⟩,⟨⟨Z645,Z6930,Z645,Z645⟩,⟨(R (R Z1892 u33 33) u53 53),Z7830,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,(R u113 Z2936 113),Z4720⟩,⟨⟨(R u116 Z1030 116),(R Z7211 u74 74),(R u116 Z1030 116),(R u116 Z1030 116)⟩,Z2144,Z3155,Z5518⟩⟩,⟨⟨⟨Z183,(R (R Z6188 u74 74) u85 85),Z183,Z183⟩,⟨Z1479,Z7446,Z1479,Z1479⟩,(R Z2345 u101 101),Z3561⟩,⟨⟨(R u65 Z447 65),(R Z6616 u101 101),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1655 96),(R (R Z7666 u85 85) u101 101),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u116 Z2672 116),Z3876⟩,⟨⟨Z707,(R Z6980 u85 85),Z707,Z707⟩,Z2001,Z3005,Z4935⟩,⟨⟨(R u83 Z1193 83),(R (R Z7249 u74 74) u101 101),(R u83 Z1193 83),(R u83 Z1193 83)⟩,(R Z2187 u74 74),Z3211,Z5704⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),(R Z6302 u85 85),(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u32 Z1532 32),(R Z7511 u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2385 112),Z3651⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z6798 u101 101),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R Z1759 u114 114),(R Z7695 u89 89),(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R u118 (R Z2781 u114 114) 118),Z4116⟩,⟨⟨Z775,(R (R Z7041 u74 74) u85 85),Z775,Z775⟩,(R u48 Z2044 48),(R Z3049 u115 115),Z5056⟩,⟨⟨(R u96 Z1245 96),Z7316,(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2228,(R u112 (R u96 Z3309 96) 112),Z5801⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6392,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u32 Z1575 32),(R Z7539 u101 101),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2432 112),Z3759⟩,⟨⟨(R Z564 u67 67),(R Z6856 u101 101),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R Z1844 u52 52),(R Z7746 u101 101),(R Z1844 u52 52),(R Z1844 u52 52)⟩,Z2833,Z4512⟩,⟨⟨(R u83 Z967 83),(R (R Z7120 u89 89) u101 101),(R u83 Z967 83),(R u83 Z967 83)⟩,Z2084,Z3115,Z5256⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R Z7354 u101 101),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R u48 Z2249 48),Z3412,Z5862⟩⟩⟩,⟨⟨⟨⟨Z141,Z6040,Z141,Z141⟩,⟨(R u32 Z1431 32),(R (R Z7423 u85 85) u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2313,Z3512⟩,⟨⟨Z359,(R Z6528 u89 89),Z359,Z359⟩,⟨(R u96 Z1643 96),(R Z7650 u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2482 112),Z3861⟩,⟨⟨(R Z665 u69 69),Z6943,(R Z665 u69 69),(R Z665 u69 69)⟩,(R Z1950 u54 54),Z2958,Z4743⟩,⟨⟨Z1101,(R (R (R Z7227 u74 74) u85 85) u89 89),Z1101,Z1101⟩,Z2159,(R Z3179 u54 54),Z5597⟩⟩,⟨⟨⟨Z187,(R Z6208 u74 74),Z187,Z187⟩,⟨Z1486,(R Z7465 u101 101),Z1486,Z1486⟩,(R u48 Z2351 48),Z3613⟩,⟨⟨Z472,Z6692,Z472,Z472⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7672 u85 85),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z3976⟩,⟨⟨(R Z723 u74 74),(R Z6989 u89 89),(R Z723 u74 74),(R Z723 u74 74)⟩,Z2021,(R (R Z3020 u51 51) u57 57),Z4980⟩,⟨⟨(R u32 Z1216 32),(R (R Z7268 u74 74) u101 101),(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2204,Z3252,Z5727⟩⟩,⟨⟨⟨Z247,(R Z6320 u101 101),Z247,Z247⟩,⟨(R u96 Z1546 96),(R Z7519 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2390 112),Z3677⟩,⟨⟨Z539,(R (R Z6818 u85 85) u89 89),Z539,Z539⟩,⟨Z1765,(R (R Z7705 u89 89) u101 101),Z1765,Z1765⟩,(R u118 (R Z2786 u114 114) 118),Z4184⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7060 u101 101),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u48 Z2050 48),Z3075,Z5147⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z7332 u85 85) u89 89),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,Z2232,Z3333,Z5816⟩⟩,⟨⟨⟨Z300,(R (R Z6452 u85 85) u89 89),Z300,Z300⟩,⟨(R u32 Z1581 32),(R Z7545 u101 101),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2437 112),Z3820⟩,⟨⟨Z590,(R Z6889 u85 85),Z590,Z590⟩,⟨Z1848,Z7767,Z1848,Z1848⟩,(R Z2838 u115 115),Z4532⟩,⟨⟨Z989,(R Z7149 u101 101),Z989,Z989⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z3131 u53 53) u57 57),Z5362⟩,⟨⟨Z1360,(R Z7370 u101 101),Z1360,Z1360⟩,(R u48 Z2260 48),Z3422,Z5868⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z6070 u101 101),Z161,Z161⟩,⟨(R u96 Z1445 96),(R Z7427 u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2328,Z3528⟩,⟨⟨Z379,Z6560,Z379,Z379⟩,⟨(R u96 Z1647 96),(R Z7656 u85 85),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u112 Z2487 112),Z3866⟩,⟨⟨(R Z670 u69 69),Z6952,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1968,Z2985,Z4900⟩,⟨⟨(R u118 Z1139 118),(R (R Z7231 u74 74) u85 85),(R u118 Z1139 118),(R u118 Z1139 118)⟩,Z2168,(R u118 Z3189 118),Z5652⟩⟩,⟨⟨⟨(R Z191 u67 67),Z6234,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z7501 u85 85) u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u48 Z2362 48),Z3620⟩,⟨⟨(R (R Z481 u2 2) u9 9),(R Z6723 u101 101),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u50 Z1724 50),(R Z7685 u85 85),(R u50 Z1724 50),(R u50 Z1724 50)⟩,(R u118 (R u113 Z2712 113) 118),Z4004⟩,⟨⟨Z749,Z7002,Z749,Z749⟩,(R Z2025 u101 101),Z3032,Z4996⟩,⟨⟨(R u96 Z1229 96),(R Z7295 u85 85),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2217,Z3261,Z5743⟩⟩,⟨⟨⟨Z284,Z6342,Z284,Z284⟩,⟨(R u96 Z1556 96),Z7524,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u48 Z2408 48),Z3699⟩,⟨⟨Z548,(R Z6822 u85 85),Z548,Z548⟩,⟨Z1796,(R (R Z7711 u89 89) u101 101),Z1796,Z1796⟩,Z2797,Z4260⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7108 u85 85),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u112 Z2065 112),Z3082,Z5176⟩,⟨⟨Z1315,(R Z7336 u85 85),Z1315,Z1315⟩,Z2237,Z3341,Z5831⟩⟩,⟨⟨⟨Z310,(R (R Z6462 u85 85) u101 101),Z310,Z310⟩,⟨(R u96 Z1601 96),(R (R Z7634 u85 85) u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u48 Z2466 48),Z3827⟩,⟨⟨(R Z613 u74 74),(R (R Z6909 u74 74) u101 101),(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u116 Z1856 116),(R Z7799 u101 101),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u118 Z2870 118),Z4584⟩,⟨⟨(R u83 Z1018 83),(R (R Z7180 u74 74) u101 101),(R u83 Z1018 83),(R u83 Z1018 83)⟩,Z2119,Z3138,Z5427⟩,⟨⟨(R u83 Z1394 83),(R Z7376 u101 101),(R u83 Z1394 83),(R u83 Z1394 83)⟩,(R u112 Z2274 112),Z3430,Z5956⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19962 ok19962)
